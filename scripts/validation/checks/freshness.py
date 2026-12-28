"""Generated-artifact freshness checks — ADR-009 Phase 2.

The checks that REGENERATE artifacts other checks read (`counts_fresh`,
`tables_fresh`, `claim_clusters_fresh`), plus the freshness comparisons that do
not regenerate (`bundle_source_freshness`, `module_census_fresh`,
`notebook_stored_outputs_current`).

⚠️ **THIS MODULE IS WHY EXECUTION ORDER IS DATA.** `counts_fresh` shells out to
`update_counts.py`, which can rewrite `docs/counts.json` *and* `lean/lean_deps.json`
mid-run; `tables_fresh` rewrites `papers/*/tables/*.tex`; `claim_clusters_fresh`
rewrites `papers/claim_clusters.json`. Later checks read all three. Their position
relative to their consumers is SEMANTIC, and it is declared in
`validate._CANONICAL_ORDER` — never inferred from where this module sits in an
import list (ADR-009 H3). Moving a check out of this module does not change when it
runs; changing `_CANONICAL_ORDER` does.

Three of these are QUARANTINED from the characterization harness for exactly that
reason: they mutate the tree, so run N+1 legitimately differs from run N.

MOVED VERBATIM from `scripts/validate.py`, extracted by script from AST-verified
ranges. The only edits are the import rewrites: paths are reached as `_H.<NAME>` at
each use rather than through module-level aliases (a local alias is an import-time
copy that defeats any test monkeypatching the owner — see `checks/physics.py`), and
`COUNTS_JSON_PATH` / `COUNTS_TEX_PATH` now come from `validate_helpers`, which
already owned them, instead of being re-derived here.

`_counts_is_stale` and `_tables_is_stale` are in the frozen external surface and
are consumed by **`scripts/sync_manifest.py` — a production script, not a test** —
so `validate` re-exports them (ADR-009 D2 item 8).

`bundle_source_freshness` reads `_cfg.STRICT_MODE` by ATTRIBUTE; importing the flag
by value would freeze it at import time and silently make `--strict` a no-op (H5).
"""
from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path
from typing import Dict, List

import validate_helpers as _H
import lean_dep_store as store
from validation import _config as _cfg
from validation._registry import CheckResult, Detail, register_check


# ═══════════════════════════════════════════════════════════════════════
# CHECK 15b: Counts freshness (Phase 5v Wave 1b)
# ═══════════════════════════════════════════════════════════════════════

_COUNTS_SOURCES = [
    _H.LEAN_DEPS_PATH,
    _H.SRC_DIR / "core" / "constants.py",
    _H.SRC_DIR / "core" / "visualizations.py",
]


#: Which artifacts each regenerator owns. Used ONLY by `_verify_regeneration`'s
#: mtime-ordering repair — never to decide staleness.
_GENERATOR_ARTIFACTS = {
    "update_counts.py": ("docs/counts.json", "docs/counts.tex"),
    "render_paper_tables.py": (),      # many; ordering repair not applicable
    "cluster_detect.py": ("papers/claim_clusters.json",),
}


def _artifacts_of(generator: str):
    """Paths a generator writes, anchored through `_H` at each use (H1)."""
    return [_H.PROJECT_ROOT / rel for rel in _GENERATOR_ARTIFACTS.get(generator, ())]


def _verify_regeneration(is_stale, generator: str, details: list) -> bool:
    """RE-TEST staleness after a regenerator claimed success. Returns False if the
    artifact is still stale, appending the failing Detail.

    ⚠️ ADDED 2026-08-05 (PR-review R4-I7). All three regenerators measured staleness
    ONCE — before shelling out — and then never asked again. Their only `passed=False`
    paths were subprocess failures (non-zero rc, `FileNotFoundError`, timeout). So the
    one outcome they could not report is the one worth reporting: **a generator that
    exits 0 having written nothing, or having written something still stale.**

    Live proof from the review's own run, unchanged at HEAD before this fix:

        counts_fresh  detail 1: "stale: constants.py newer than counts.json"
                      detail 2: "update_counts.py succeeded"
                      verdict : PASS

    These were self-healing scripts wearing the interface of gates. Re-testing costs
    one mtime comparison and changes nothing on the happy path — a generator that did
    its job leaves the artifact fresh.

    Deliberately ONE helper for all three: the same defect in three copies is what
    this audit keeps finding, and a fourth regenerator should inherit the fix rather
    than re-earn it.
    """
    still_stale, why = is_stale()

    # ⚠️ WEDGE REPAIR 2026-08-05 (PR-review R4-MAJ7). The re-test above is
    # MTIME-based, and the generators skip byte-identical writes — so an artifact
    # that is CORRECT but merely older than its source could never satisfy it, and
    # this leg pinned the check permanently red. Measured live on 2026-08-05:
    # `counts.json` content byte-identical after regeneration, `constants.py` mtime
    # 1785947998.849 > `counts.json` 1785947429.469 → "STILL STALE" forever. No
    # content change could heal it; a `git checkout`, a merge, or a test that writes
    # and restores a source file all trigger it. (The trigger that day was
    # `tests/test_validation_memo.py` restoring content but not mtimes.)
    #
    # So: if the generator exited 0 and staleness persists, TOUCH the artifact and
    # re-test ONCE. The generators are deterministic and idempotent, so "exited 0
    # and declined to rewrite" means the content is already what it would have
    # written — mtime ordering is then a checkout artifact, not evidence.
    #
    # ⚠️ RESIDUAL RISK, stated rather than hidden: this cannot distinguish a
    # generator that correctly wrote nothing from one that is broken and writes
    # nothing when it should. The R4-I7 guarantee survives only for the case where
    # staleness OUTLIVES a touch. Closing that properly needs a content-derived
    # staleness predicate (as `module_census_fresh` already uses — it content-compares
    # `render(collect())` against the artifact); filed,
    # not done here.
    if still_stale:
        touched = False
        for art in _artifacts_of(generator):
            if art.exists():
                art.touch()
                touched = True
        if touched:
            still_stale, why = is_stale()
            if not still_stale:
                details.append(Detail(
                    "post_regenerate", True,
                    f"{generator} exited 0 and declined to rewrite (content already "
                    f"current); artifact mtime restored. Ordering was a checkout "
                    f"artifact, not staleness.", warning=True))
                return True

    if still_stale:
        details.append(Detail(
            "post_regenerate", False,
            f"{generator} exited 0 but the artifact is STILL STALE ({why}). A "
            f"generator reporting success while writing nothing usable is the failure "
            f"this leg exists for — the pre-regeneration staleness measurement cannot "
            f"see it."))
        return False
    details.append(Detail("post_regenerate", True,
                          f"{generator} output verified fresh"))
    return True


def _effective_input(path: Path) -> Path:
    """Resolve the logical graph to the file replaced on snapshot publication."""
    return store.storage_path(path) if path.name == "lean_deps.json" else path


def _counts_is_stale() -> tuple[bool, str]:
    """Return (stale, reason). Stale if counts.json is missing or older
    than any of _COUNTS_SOURCES, or if counts.tex is missing."""
    if not _H.COUNTS_JSON_PATH.exists():
        return True, "counts.json missing"
    if not _H.COUNTS_TEX_PATH.exists():
        return True, "counts.tex missing"
    counts_mtime = _H.COUNTS_JSON_PATH.stat().st_mtime
    for path in _COUNTS_SOURCES:
        src = _effective_input(path)
        if src.exists() and src.stat().st_mtime > counts_mtime:
            return True, f"{src.name} newer than counts.json"
    # Also regenerate if any .lean file in SKEFTHawking is newer (catches
    # cases where lean_deps.json isn't regenerated but sources changed).
    # rglob (recursive) — a *.lean in a subdirectory (FKLW/, SymTFT/,
    # QuantumNetwork/, …) must also mark counts stale, else a native_decide
    # added in a subdir kept the decl-closure metric stale (ADR-004 W7
    # adversarial finding M2, 2026-06-13).
    lean_src = _H.LEAN_DIR.rglob("*.lean")
    newest_lean = max((f.stat().st_mtime for f in lean_src), default=0)
    if newest_lean > counts_mtime:
        return True, "SKEFTHawking/**/*.lean newer than counts.json"

    # ⚠️ THE OTHER COUNT-BEARING TREES. `counts.json` publishes `pytest_cases`,
    # `test_files`, `notebooks` and `papers`, and NONE of those directories was a
    # staleness input — only lean_deps, constants.py and visualizations.py were. So
    # `\totaltests`, `\testfiles`, `\notebookcount` and `\papercount` could drift
    # silently while this check reported `fresh`. Measured 2026-08-10: two commits
    # added 8 tests after the last regeneration and `counts.json` still said 6,163
    # against a live 6,171, with the check green — a violation of the repo's
    # "update before you ship, in the same commit" rule BY the mechanism meant to
    # enforce it.
    #
    # Same rglob-newest shape as the Lean leg above, deliberately: one staleness
    # mechanism, applied to every tree whose contents this artifact publishes.
    for label, root, pat in (
            ("src/**/*.py", _H.SRC_DIR, "*.py"),      # publishes python_modules
            ("tests/**/*.py", _H.TESTS_DIR, "*.py"),
            ("notebooks/**/*.ipynb", _H.NOTEBOOKS_DIR, "*.ipynb"),
            ("papers/**/paper_draft.tex", _H.PAPERS_DIR, "paper_draft.tex")):
        if not root.exists():
            continue
        newest = max((f.stat().st_mtime for f in root.rglob(pat)), default=0)
        if newest > counts_mtime:
            return True, f"{label} newer than counts.json"

    # ⚠️ EVERY LEG ABOVE IS AN MTIME PROXY, AND AN MTIME-MAX CANNOT SEE A
    # DELETION. Removing a file leaves every surviving file's mtime untouched,
    # so the maximum does not move and this function reports `fresh` while
    # counts.json publishes a count one too high. Measured 2026-08-13:
    # `tests/test_inventory_index_autogen.py` was deleted in `bee7608c` and
    # counts.json shipped `test_files: 194` against a live 193 for three
    # commits, with this check green the whole time. The 2026-08-10 fix above
    # widened the *trees*; it could not widen the *direction*.
    #
    # So for the legs that are cheap to derive exactly, assert the DECIDER —
    # does the published number equal the live one — instead of a proxy for it.
    # `pytest_cases` stays on the proxy because it costs a pytest collection,
    # and it does not need the count leg: a deleted file moves `test_files`
    # (caught here) and an edited file moves its own mtime (caught above).
    #
    # The derivation is IMPORTED, never re-implemented — a second count here
    # would be a parallel mechanism free to disagree with the writer's.
    try:
        import update_counts as _uc
        published = json.loads(
            _H.COUNTS_JSON_PATH.read_text(encoding="utf-8")).get("python", {})
        # Anchored on `_H`, not on `update_counts`'s own module constants, so a
        # test that retargets the trees retargets this leg with them.
        live = _uc.count_python_cheap(
            src_dir=_H.SRC_DIR, tests_dir=_H.TESTS_DIR,
            notebooks_dir=_H.NOTEBOOKS_DIR, papers_dir=_H.PAPERS_DIR,
            viz_file=_H.SRC_DIR / "core" / "visualizations.py")
    except Exception as exc:  # fail-stale (safe), same contract as the siblings
        return True, f"python counts could not be recomputed: {type(exc).__name__}"
    for leg, value in live.items():
        if published.get(leg) != value:
            return True, (f"python.{leg}: counts.json publishes "
                          f"{published.get(leg)!r}, live is {value!r}")
    return False, "fresh"


@register_check("counts_fresh",
                "counts.json / counts.tex are up-to-date vs. sources")
def check_counts_fresh() -> CheckResult:
    """CHECK 15b: Regenerate counts.json + counts.tex if stale.

    Papers reference counts via \\input{counts.tex} macros; this check
    ensures the macro values reflect the current codebase. Regeneration
    is automatic when sources are newer; check passes as long as both
    artifacts exist after the regeneration attempt.
    """
    stale, reason = _counts_is_stale()
    details = []

    if stale:
        details.append(Detail("staleness", True, f"stale: {reason}",
                              warning=True))
        # Run update_counts.py
        try:
            # Timeout 1800s = 30 min (Phase 7a sub-wave 7a.0.4 bump from 600s).
            # update_counts.py invokes ExtractDeps.lean which walks ~5000+ decls
            # and runs collectAxioms on each — exceeds 600s on current project size.
            result = subprocess.run(
                ["uv", "run", "python",
                 str(_H.SCRIPT_DIR / "update_counts.py")],
                cwd=str(_H.PROJECT_ROOT),
                capture_output=True, text=True, timeout=1800,
            )
            if result.returncode != 0:
                details.append(Detail(
                    "regenerate", False,
                    f"update_counts.py failed (rc={result.returncode}): "
                    f"{result.stderr[-200:].strip()}",
                ))
                return CheckResult(passed=False, details=details)
            details.append(Detail("regenerate", True,
                                  "update_counts.py succeeded"))
            if not _verify_regeneration(_counts_is_stale, "update_counts.py", details):
                return CheckResult(passed=False, details=details)
        except (FileNotFoundError, subprocess.TimeoutExpired) as exc:
            details.append(Detail("regenerate", False,
                                  f"update_counts.py not runnable: {exc}"))
            return CheckResult(passed=False, details=details)
    else:
        details.append(Detail("staleness", True, "fresh"))

    # Both artifacts must now exist
    passed = _H.COUNTS_JSON_PATH.exists() and _H.COUNTS_TEX_PATH.exists()
    if passed:
        # Summary of current counts
        try:
            counts = json.loads(_H.COUNTS_JSON_PATH.read_text())
            lean = counts.get("lean", {})
            python = counts.get("python", {})
            aristotle = counts.get("aristotle", {})
            summary = (
                f"theorems={lean.get('theorems_total','?')} "
                f"(substantive={lean.get('theorems_substantive','?')}, "
                f"placeholder={lean.get('theorems_placeholder','?')}) | "
                f"modules={lean.get('modules','?')} | "
                f"sorry={lean.get('sorry_declarations','?')} | "
                f"papers={python.get('papers','?')} | "
                f"aristotle_proved={aristotle.get('aristotle_proved','?')}"
            )
            details.append(Detail("summary", True, summary))
        except (json.JSONDecodeError, OSError) as exc:
            details.append(Detail("summary", False,
                                  f"counts.json unreadable: {exc}"))
            passed = False

    # ── PAPER_DRAFT_MAPPING row agreement (D11 Stage-13 finding 1530:4.1) ──
    # `docs/PAPER_DRAFT_MAPPING.md` restates a bundle's module/line/theorem/def
    # figures in prose. That row is the LAST hand-typed copy of numbers `counts.tex`
    # already emits, and it has drifted and been repaired three times under three
    # separate finding ids (1530:4.1, 1801:4.1, 2220:4.6) — each repair retyped a
    # literal instead of removing the copy. Markdown cannot `\input` a macro, so the
    # copy cannot be eliminated; it is PINNED instead.
    mrow = _mapping_row_drift()
    details.extend(mrow)
    passed = passed and all(d.passed for d in mrow)

    return CheckResult(passed=passed, details=details)


#: Bundle rows in `docs/PAPER_DRAFT_MAPPING.md` that quote count figures, mapped to the
#: `counts.tex` macro prefix that owns them. Extend when another bundle's row starts
#: quoting figures; the seam guard below fails if a listed row stops being found, so a
#: row that is renamed or deleted is loud rather than silently unchecked.
_MAPPING_COUNT_ROWS: dict[str, str] = {"D11": "dxi"}


def _mapping_row_drift() -> list[Detail]:
    """Compare each `PAPER_DRAFT_MAPPING.md` bundle row's quoted figures against the
    `counts.tex` macros that own them."""
    out: list[Detail] = []
    mapping = _H.PROJECT_ROOT / "docs" / "PAPER_DRAFT_MAPPING.md"
    if not mapping.is_file() or not _H.COUNTS_TEX_PATH.is_file():
        return [Detail("mapping_row_population", False,
                       "PAPER_DRAFT_MAPPING.md or counts.tex is missing, so the "
                       "hand-typed count row could not be compared — unverified, "
                       "not clean")]
    tex = _H.COUNTS_TEX_PATH.read_text(encoding="utf-8")
    text = mapping.read_text(encoding="utf-8")

    def _macro(name: str) -> str | None:
        m = re.search(r"\\newcommand\{\\" + name + r"\}\{([^}]*)\}", tex)
        return m.group(1) if m else None

    compared = 0
    for bundle, prefix in sorted(_MAPPING_COUNT_ROWS.items()):
        # The row is the one line naming `<bundle>_initial_draft`.
        row = next((ln for ln in text.splitlines()
                    if f"`{bundle}_initial_draft`" in ln), None)
        if row is None:
            out.append(Detail(
                f"mapping_row_missing:{bundle}", False,
                f"no `{bundle}_initial_draft` row found in PAPER_DRAFT_MAPPING.md. "
                f"The row this leg pins has been renamed or removed, so the figures "
                f"it quotes are now unchecked."))
            continue
        m = re.search(
            r"(\d[\d,]*)\s+lines?,\s*(\d[\d,]*)\s+theorems?/lemmas?,\s*"
            r"(\d[\d,]*)\s+defs?/structures?", row)
        if m is None:
            out.append(Detail(
                f"mapping_row_unparsed:{bundle}", False,
                f"the `{bundle}_initial_draft` row no longer states "
                f"'<N> lines, <M> theorems/lemmas, <K> defs/structures'. The prose "
                f"shape changed, so this leg silently stopped comparing — that is the "
                f"failure mode, not a pass."))
            continue
        for label, got, macro in (
                ("lines", m.group(1), f"{prefix}Lines"),
                ("theorems", m.group(2), f"{prefix}Theorems"),
                ("defs", m.group(3), f"{prefix}Defs")):
            want = _macro(macro)
            if want is None:
                out.append(Detail(
                    f"mapping_row_macro_absent:{bundle}:{label}", False,
                    f"counts.tex emits no \\{macro}, so the mapping row's {label} "
                    f"figure has no owner to be checked against"))
                continue
            compared += 1
            if got.replace(",", "") != want.replace(",", ""):
                out.append(Detail(
                    f"mapping_row_stale:{bundle}:{label}", False,
                    f"PAPER_DRAFT_MAPPING.md's {bundle} row says {label}={got} but "
                    f"counts.tex emits \\{macro}={want}. The mapping doc is quoted "
                    f"as the bundle-assignment source of truth; it must not disagree "
                    f"with the bundle's own generated figures. Re-derive the row from "
                    f"docs/counts.tex."))
    if compared == 0:
        out.append(Detail(
            "mapping_row_population", False,
            "ZERO mapping-row figures were compared against counts.tex — the leg "
            "matched nothing, which is unverified rather than clean"))
    elif not out:
        out.append(Detail(
            "mapping_row_agreement", True,
            f"{compared} PAPER_DRAFT_MAPPING.md count figure(s) agree with counts.tex"))
    return out


# ═══════════════════════════════════════════════════════════════════════
# CHECK 15c: Paper tables freshness (Phase 5v)
# ═══════════════════════════════════════════════════════════════════════

_TABLES_SOURCES = [
    _H.SRC_DIR / "core" / "formulas.py",
    _H.SRC_DIR / "core" / "constants.py",
    _H.SRC_DIR / "core" / "transonic_background.py",
    _H.SRC_DIR / "core" / "provenance.py",
    _H.LEAN_DEPS_PATH,
    _H.PROJECT_ROOT / "docs" / "WAVE_EXECUTION_PIPELINE.md",
    _H.PROJECT_ROOT / "scripts" / "paper_tables" / "__init__.py",
    _H.PROJECT_ROOT / "scripts" / "paper_tables" / "sources.py",
    _H.PROJECT_ROOT / "scripts" / "render_paper_tables.py",
]


def _tables_specs() -> list[Path]:
    """Every papers/<key>/tables.py that exists.

    ⚠️ REUSE THE GENERATOR'S OWN POPULATION — never re-implement the discovery
    predicate here. The private `paper*_*` glob this replaced could not see a
    bundle spec (`papers/D12/tables.py`, `papers/I1/tables.py`), while
    `render_paper_tables.py` could: the renderer wrote those outputs and this
    check reported "fresh" without ever having them in scope. Importing the
    renderer's `iter_spec_paths` keeps the population definable in one place.
    """
    if not _H.PAPERS_DIR.exists():
        return []
    from render_paper_tables import iter_spec_paths
    return list(iter_spec_paths(_H.PAPERS_DIR))       # H1: anchor at each use


def _tables_outputs() -> list[Path]:
    """Every papers/<key>/tables/*.tex a live spec is responsible for.

    Derived from the spec population above, so a directory shape the renderer
    can write is a directory shape this check reads. Orphans (a `.tex` whose
    spec entry no longer exists) are deliberately excluded — see
    `render_paper_tables.spec_output_paths`.
    """
    if not _H.PAPERS_DIR.exists():
        return []
    from render_paper_tables import spec_output_paths
    return [p for spec in _tables_specs()
            for p in spec_output_paths(spec) if p.exists()]


def _tables_is_stale() -> tuple[bool, str]:
    """Stale if any source / spec mtime is newer than the newest output,
    or if a spec exists but has no output file."""
    specs = _tables_specs()
    outputs = _tables_outputs()
    if not specs:
        return False, "no tables.py specs"
    if not outputs:
        return True, f"{len(specs)} spec(s) but no output .tex files"
    output_mtime = min(p.stat().st_mtime for p in outputs)
    for path in _TABLES_SOURCES + specs:
        src = _effective_input(path)
        if src.exists() and src.stat().st_mtime > output_mtime:
            return True, f"{src.name} newer than oldest output"
    return False, f"fresh ({len(outputs)} output files across {len(specs)} papers)"


@register_check("tables_fresh",
                "Paper tables (tables/*.tex) are up-to-date vs. pipeline sources")
def check_tables_fresh() -> CheckResult:
    """CHECK 15c: Regenerate papers/*/tables/*.tex if stale.

    Papers `\\input{}` their numerical tables from this autogenerated
    directory; this check keeps the cells fresh when any pipeline source
    changes (formulas, constants, transonic background, the paper's
    spec). Mirror of CHECK 15b counts_fresh for numerical tables.
    """
    stale, reason = _tables_is_stale()
    details = []
    if stale:
        details.append(Detail("staleness", True, f"stale: {reason}", warning=True))
        try:
            result = subprocess.run(
                ["uv", "run", "python",
                 str(_H.SCRIPT_DIR / "render_paper_tables.py")],
                cwd=str(_H.PROJECT_ROOT),
                capture_output=True, text=True, timeout=300,
            )
            if result.returncode != 0:
                details.append(Detail(
                    "regenerate", False,
                    f"render_paper_tables.py failed (rc={result.returncode}): "
                    f"{result.stderr[-200:].strip()}",
                ))
                return CheckResult(passed=False, details=details)
            tables_written = result.stdout.strip().splitlines()[-1] if result.stdout.strip() else '0 tables'
            details.append(Detail("regenerate", True,
                                  f"render_paper_tables.py succeeded: {tables_written}"))
            if not _verify_regeneration(_tables_is_stale, "render_paper_tables.py", details):
                return CheckResult(passed=False, details=details)
        except (FileNotFoundError, subprocess.TimeoutExpired) as exc:
            details.append(Detail("regenerate", False,
                                  f"render_paper_tables.py not runnable: {exc}"))
            return CheckResult(passed=False, details=details)
    else:
        details.append(Detail("staleness", True, reason))
    return CheckResult(passed=True, details=details)


# ═══════════════════════════════════════════════════════════════════════
# CHECK 15d: Cross-paper ClaimCluster freshness (Phase 5v Wave 10f)
# ═══════════════════════════════════════════════════════════════════════

def claim_clusters_path():
    # ⚠️ H1: resolved AT EACH USE, not bound at import. A module-level
    # `X = _H.ANCHOR / "..."` is an import-time COPY: a test monkeypatching the
    # anchor does not reach it, so the check silently reads the PRODUCTION tree
    # while the test believes it is reading a fixture. Converted 2026-08-05
    # (PR-review pass 2, R3-I5 / R1).
    return _H.PAPERS_DIR / "claim_clusters.json"


def _claim_clusters_is_stale() -> tuple[bool, str]:
    """Stale if any v2 ``claims_review.json`` mtime is newer than
    ``claim_clusters.json``, or if any v2 file exists but no cluster
    file does.

    A v2 ``claims_review.json`` carries a top-level ``sentences`` list;
    files without that key are v1 and don't participate in cross-paper
    clustering.
    """
    if not _H.PAPERS_DIR.exists():
        return False, "no papers/ dir"
    # ⚠️ REUSE THE GENERATOR'S OWN POPULATION — never re-implement the predicate here.
    # A freshness guard that computes its own population can share a blind spot with the
    # generator it watches, and then reports "fresh" over the very files both are missing.
    # Importing the iterator keeps the population definable in exactly one place.
    from cluster_detect import iter_v2_paper_dirs
    v2_files: list[Path] = [
        d / 'claims_review.json'
        for _pid, d in iter_v2_paper_dirs(_H.PAPERS_DIR)   # H1: anchor at each use
    ]
    if not v2_files:
        return False, "no v2 claims_review.json files"
    if not claim_clusters_path().exists():
        return True, f"{len(v2_files)} v2 paper(s), no claim_clusters.json"
    cluster_mtime = claim_clusters_path().stat().st_mtime
    for f in v2_files:
        if f.stat().st_mtime > cluster_mtime:
            return True, f"{f.parent.name}/claims_review.json newer than claim_clusters.json"
    return False, f"fresh ({len(v2_files)} v2 paper(s) tracked)"


@register_check("claim_clusters_fresh",
                "papers/claim_clusters.json is up-to-date vs. v2 claims_review.json files")
def check_claim_clusters_fresh() -> CheckResult:
    """CHECK 15d: Regenerate ``papers/claim_clusters.json`` if any v2
    ``claims_review.json`` is newer.

    Wave 10f. The cross-paper ClaimCluster + MEMBER_OF graph extractors
    consume this file; out-of-date data means the dashboard misses
    propagation prompts and ``graph_integrity.claim_cluster_inconsistency``
    runs against stale member sets. Auto-regenerates via ``cluster_detect.py``.
    Idempotent + safe on machines with zero v2 papers.
    """
    stale, reason = _claim_clusters_is_stale()
    details = []
    if stale:
        details.append(Detail("staleness", True, f"stale: {reason}", warning=True))
        try:
            result = subprocess.run(
                ["uv", "run", "python",
                 str(_H.SCRIPT_DIR / "cluster_detect.py")],
                cwd=str(_H.PROJECT_ROOT),
                capture_output=True, text=True, timeout=120,
            )
            if result.returncode != 0:
                details.append(Detail(
                    "regenerate", False,
                    f"cluster_detect.py failed (rc={result.returncode}): "
                    f"{result.stderr[-200:].strip()}",
                ))
                return CheckResult(passed=False, details=details)
            # cluster_detect prints summary on stderr (one-line)
            tail = (result.stderr or '').strip().splitlines()
            details.append(Detail("regenerate", True,
                                  tail[-1] if tail else "cluster_detect.py succeeded"))
            if not _verify_regeneration(_claim_clusters_is_stale,
                                        "cluster_detect.py", details):
                return CheckResult(passed=False, details=details)
        except (FileNotFoundError, subprocess.TimeoutExpired) as exc:
            details.append(Detail("regenerate", False,
                                  f"cluster_detect.py not runnable: {exc}"))
            return CheckResult(passed=False, details=details)
    else:
        details.append(Detail("staleness", True, reason))

    # Summarize current cluster state when present
    if claim_clusters_path().exists():
        try:
            data = json.loads(claim_clusters_path().read_text())
            n_clusters = data.get('cluster_count', 0)
            n_papers = len(data.get('paper_coverage') or [])
            details.append(Detail(
                "summary", True,
                f"{n_clusters} cluster(s) across {n_papers} paper(s)",
            ))
        except (json.JSONDecodeError, OSError) as exc:
            details.append(Detail("summary", False,
                                  f"claim_clusters.json unreadable: {exc}"))
            return CheckResult(passed=False, details=details)
    return CheckResult(passed=True, details=details)


#: The ONLY output MIME keys `notebook_stored_outputs_current` drops. Everything else —
#: every `text/*`, every `application/*`, `image/svg+xml` — is compared. This is a
#: DENY-list on purpose: three consecutive rounds of the allow-list it replaced were
#: defeated by hiding a claim in whichever MIME key the list had not yet named
#: (D11 Stage-13 round-10 finding 5.2). Raster pixels are the one surface where
#: byte-level churn is genuinely not a claim.
_NB_OPAQUE_MIME = frozenset({
    "image/png", "image/jpeg", "image/jpg", "image/gif", "image/bmp", "image/tiff",
    "image/webp",
})

#: Bundle notebooks are shipped artifacts, so a claim the project RETRACTED must not
#: survive in one. Each entry is (regex, why-it-is-retracted). These are the D11
#: retractions the Stage-13 rounds established, and they are matched against MARKDOWN
#: CELL SOURCE — the one notebook surface a re-execution gate is structurally incapable
#: of seeing, because a markdown cell has no code to compare against
#: (D11 Stage-13 round-10 finding 5.2(b), MUT-N2).
NOTEBOOK_RETRACTED_CLAIMS: tuple[tuple[str, str], ...] = (
    (r"necessary\s+but\s+not\s+sufficient",
     "Necessity of mass inversion for a nonzero lattice Chern number is NOT proved "
     "anywhere in this development — it is sampled at m = 6. "
     "`haldane_massInversion_not_sufficient_at_N4` is the INSUFFICIENCY theorem; "
     "asserting necessity is half the claim the project retracted."),
    (r"haldane_chern_iff_mass_inversion",
     "Retracted and deleted 2026-07-29: false at fixed N and contentless."),
    (r"exactly\s+where\s+the\s+masses?\s+invert",
     "The standing rule (HaldaneWitness.lean, paper Sec. Novelty) forbids claiming the "
     "invariant is nonzero exactly where the masses invert at fixed grid size."),
    (r"Voigt[-–—]Reuss[-–—]Hill",
     "`effectiveModuli_enclosure` is an ordering of two AVERAGES plus constituent "
     "bounds; no physical effective modulus appears in the statement, so the "
     "Voigt-Reuss-Hill theorem is NOT formalized here."),
    (r"bounds?\s+on\s+the\s+effective\s+modulus",
     "Same retraction: the bracket on a physical M_eff is not formalized."),
    (r"(?:Wiener|Hashin[-–—]Shtrikman)\s+(?:bound|enclosure)\s+is\s+formalized",
     "Neither the Wiener nor the Hashin-Shtrikman bound is formalized in this "
     "development (EffectiveMediumBounds.lean module header)."),
)

#: A paragraph that NAMES a retraction may quote the retracted words — that is how a
#: retraction is written, and the D11 draft does exactly this (`bundle_reader_facing_voice`
#: draws the same line for correction history). A hit in such a paragraph is REPORTED AS A
#: WARNING rather than dropped, so the exemption is visible and countable instead of
#: silent, and the count is ratcheted below.
_RETRACTION_CONTEXT = re.compile(
    r"retract|\bdeleted\b|\bwas\s+deleted\b|\bno\s+longer\b|\bNOT\s+proved\b"
    r"|\bnot\s+formalized\b|\bdo\s+not\s+cite\b|\bforbid|\bsuperseded\b"
    r"|\bis\s+\*?not\*?\s+(?:a\s+)?claim",
    re.IGNORECASE)

#: Down-only ceiling on retraction-context exemptions across the bundle notebooks.
#: 1 as of 2026-08-14 (D11 cell 10 narrates the deletion of
#: `haldane_chern_iff_mass_inversion` and quotes the retracted phrase while doing so).
#: Raising it means a new quoted retraction was added and reviewed; it may not rise
#: silently, because "quoted inside a retraction" is exactly the shape a real assertion
#: would try to hide behind.
NOTEBOOK_RETRACTION_QUOTE_CEILING = 1


@register_check("notebook_markdown_retracted_claims",
                "Bundle companion notebooks' MARKDOWN cells carry no retracted claim")
def check_notebook_markdown_retracted_claims() -> CheckResult:
    """CHECK: a claim the project retracted must not survive in a shipped notebook's
    markdown prose.

    ⚠️ **This is not a duplicate of `notebook_stored_outputs_current`.** That check
    re-executes the notebook and compares stored output to fresh output. A markdown cell
    has no code, so it is byte-identical before and after every re-execution — the
    comparison is vacuous for it by construction, not by oversight. A D11 reviewer
    demonstrated it end-to-end (round-10 MUT-N2): rewriting markdown cell 13 to read
    "`effectiveModuli_enclosure` gives the **Voigt-Reuss bounds on the effective modulus
    M_eff**" — verbatim the naming that Sec. 5 and the module header retract, and the
    subject of a past BLOCKER — left `notebook_stored_outputs_current`, `notebook_exec`,
    `notebooks` and `viz_consistency` all green.

    A markdown cell needs a PHRASE gate, not a re-execution gate. `_texts` records the
    same boundary at its own site so neither half can be mistaken for covering the other.

    Scope is the bundle companion notebooks — the ones the inventory lists as shipping
    with a bundle. `docs/architecture/CHECK_AUTHORING_GUIDE.md` §2.5: the population is
    asserted non-empty and the number of markdown cells actually read is reported, so a
    glob that stops matching fails rather than passes.
    """
    import json as _json

    targets = sorted(_H.NOTEBOOKS_DIR.glob("D1[12]_*.ipynb"))
    if not targets:
        return CheckResult(passed=False, measured=False, details=[
            Detail("scope", False,
                   "NO bundle companion notebook matches D1[12]_*.ipynb — unverified, "
                   "not passing.")])

    patterns = [(re.compile(rx, re.IGNORECASE), why)
                for rx, why in NOTEBOOK_RETRACTED_CLAIMS]
    details: list[Detail] = []
    hits = 0
    quoted = 0
    n_md_cells = 0
    for nb_path in targets:
        try:
            nb = _json.loads(nb_path.read_text(encoding="utf-8"))
        except (OSError, _json.JSONDecodeError) as exc:
            hits += 1
            details.append(Detail(nb_path.name, False, f"unreadable: {exc}"))
            continue
        for idx, cell in enumerate(nb.get("cells") or []):
            if cell.get("cell_type") != "markdown":
                continue
            n_md_cells += 1
            src = cell.get("source")
            text = "".join(src) if isinstance(src, list) else str(src or "")
            # Paragraph-scoped context, not whole-cell: a cell that retracts one claim
            # must not thereby license asserting a DIFFERENT one three paragraphs down.
            paras = re.split(r"\n\s*\n", text)
            for rx, why in patterns:
                for para in paras:
                    m = rx.search(para)
                    if not m:
                        continue
                    if _RETRACTION_CONTEXT.search(para):
                        quoted += 1
                        details.append(Detail(
                            f"{nb_path.name}:md-cell-{idx}:quoted", True,
                            f"markdown cell {idx} contains {m.group(0)!r} inside a "
                            f"paragraph that NAMES the retraction — reported, not "
                            f"failed. {why}", warning=True))
                        continue
                    hits += 1
                    details.append(Detail(
                        f"{nb_path.name}:md-cell-{idx}", False,
                        f"markdown cell {idx} asserts a RETRACTED claim "
                        f"({m.group(0)!r}). {why} This notebook ships as a bundle "
                        f"artifact, so the cell is what a reader sees; re-executing it "
                        f"changes nothing, which is why no re-execution gate can catch "
                        f"this."))

    if n_md_cells == 0:
        return CheckResult(passed=False, measured=False, details=[
            Detail("population", False,
                   f"{len(targets)} bundle notebook(s) found but ZERO markdown cells "
                   f"were read — the scan matched nothing, which is unverified rather "
                   f"than clean.")])

    if quoted > NOTEBOOK_RETRACTION_QUOTE_CEILING:
        hits += 1
        details.append(Detail(
            "quoted_ceiling", False,
            f"{quoted} retraction-context exemption(s) against the frozen ceiling of "
            f"{NOTEBOOK_RETRACTION_QUOTE_CEILING}. Each exemption is a paragraph that "
            f"quotes a retracted claim while naming the retraction; a NEW one is a "
            f"reviewable event, because 'quoted inside a retraction' is the shape a "
            f"real assertion would hide behind. Raise the ceiling deliberately."))

    details.insert(0, Detail(
        "summary", hits == 0,
        f"{n_md_cells} markdown cell(s) across {len(targets)} bundle notebook(s) "
        f"scanned against {len(patterns)} retracted-claim pattern(s) — {hits} hit(s), "
        f"{quoted} quoted-in-retraction exemption(s) "
        f"(ceiling {NOTEBOOK_RETRACTION_QUOTE_CEILING})"))
    return CheckResult(passed=hits == 0, details=details)


@register_check("notebook_stored_outputs_current",
                "Bundle companion notebooks' STORED outputs equal what their code produces")
def check_notebook_stored_outputs_current() -> CheckResult:
    """CHECK: stored notebook output must be what the notebook actually produces.

    Added 2026-07-31 (D11 Stage-13 round-7 BLOCKER 5.1). `notebook_exec` executes
    each notebook with `NotebookClient` into an in-memory `nb` and **never writes it
    back** (`scripts/validate.py`, no `nbformat.write` in that path). So it proves a
    notebook *runs*; it has no opinion about what is stored in it. Stored outputs can
    therefore drift arbitrarily from what the code produces, and the check stays green
    the whole time.

    That is exactly what happened: D11's companion notebook shipped as a bundle
    artifact with stored figure output rendering `Voigt-Reuss elastic bounds` and
    `effective modulus M` — the two namings the paper's Section 5 and the Lean module
    header explicitly retract — plus a 3.3177 annotation missing the
    `(numerical, not certified)` qualifier the paper claims the figure carries. A
    reader opening the shipped notebook saw the retracted claims.

    NOTE on the diagnosed cause: the round-7 reviewer attributed this to the skip-cache
    key being "the notebook's own state, not visualizations.py". That is not the
    mechanism — `_src_core_fingerprint()` hashes all of `src/core/*.py`, visualizations
    included, and does invalidate the cache. The real cause is narrower and worse: the
    check never compares or refreshes stored output at all, so no cache key could have
    saved it.

    Scoped to the bundle companion notebooks (the ones that ship as artifacts) because
    executing all ~91 costs ~10 minutes; the rest stay covered by `notebook_exec`'s
    runs-clean guarantee. The scope limit is stated in the summary line rather than
    left implicit.
    """
    try:
        import nbformat
        from nbclient import NotebookClient
    except ImportError as exc:
        # ⚠️ `measured=False`. This branch executes NO notebook, and it defaulted to
        # reporting a measurement — so with nbclient absent it counted toward the
        # `--ci` zero-headroom coverage floor as evidence, and `_memo` could cache
        # it. `notebooks.py:317` handles the IDENTICAL nbclient ImportError with
        # `measured=False`; this was the site that did not.
        #
        # ⚠️ An earlier version of this comment also cited "the sibling at :783 in
        # this same file". That line is a DOCSTRING, and the nearby return guards a
        # different import in a different check. Naming a line without opening it is
        # how this branch produced most of its wrong claims — including this one.
        return CheckResult(passed=True, measured=False, details=[
            Detail("import", True, f"nbclient/nbformat unavailable ({exc}); skipping",
                   warning=True, measured=False)])

    targets = sorted(_H.NOTEBOOKS_DIR.glob("D1[12]_*.ipynb"))
    if not targets:
        # FAIL, not pass (D11 round-12). The glob is the whole scope, so renaming a
        # notebook out of the pattern silently emptied it and the check reported success
        # having examined nothing — the same fail-open shape as the readiness guards.
        return CheckResult(passed=False, details=[
            Detail("scope", False,
                   "NO bundle companion notebook matches D1[12]_*.ipynb. The bundles ship "
                   "executed notebooks, so an empty scope means the glob no longer finds "
                   "them — unverified, not passing.")])

    # Arrays longer than this are summarised by a rounded-value digest rather than
    # compared element-by-element. Applies identically to base64 numpy arrays and lists.
    _BULK_ARRAY_MIN = 8
    # Significant figures kept in the digest. 1e-15 relative jitter (library/BLAS
    # version noise) rounds away; a curve computed from a different formula does not.
    _DIGEST_SIGFIGS = 9

    def _decode_bdata(obj) -> list:
        """Decode a Plotly `{"dtype": ..., "bdata": <base64>}` array to a Python list."""
        import base64 as _b64, struct as _st
        fmt = {"f8": "<d", "f4": "<f", "i8": "<q", "i4": "<i", "i2": "<h", "i1": "<b",
               "u8": "<Q", "u4": "<I", "u2": "<H", "u1": "<B"}.get(str(obj.get("dtype")))
        if fmt is None:
            return []
        try:
            raw = _b64.b64decode(obj["bdata"])
        except Exception:
            return []
        w = _st.calcsize(fmt)
        return [_st.unpack_from(fmt, raw, i * w)[0] for i in range(len(raw) // w)]

    def _array_digest(values: list) -> str:
        """Length + a digest of the VALUES rounded to `_DIGEST_SIGFIGS`.

        ⚠️ This replaced a length-only summary on 2026-07-31 (D11 Stage-13 round-9
        finding 5.1). Length-only meant the *values* of any array longer than
        `_BULK_ARRAY_MIN` were invisible: the round-9 reviewer demonstrated end-to-end
        that the shipped notebook could plot `ε = 1 + 3f` instead of Maxwell–Garnett,
        under an annotation reading "(certified)", and this check still reported
        "stored output matches a fresh run". A structural exclusion cannot distinguish
        a claim from noise; a rounded digest can, which is what the reviewer proposed.
        """
        import hashlib as _h
        h = _h.sha256()
        n = 0
        for v in values:
            if not isinstance(v, (int, float)) or v != v or v in (float("inf"), float("-inf")):
                h.update(repr(v).encode())
            else:
                h.update(f"{float(v):.{_DIGEST_SIGFIGS}g}".encode())
            h.update(b"\x00")
            n += 1
        return f"len={n},sha={h.hexdigest()[:16]}"

    def _strings_in(obj, _path: str = "") -> list[str]:
        """Every claim-bearing leaf of a JSON payload, in document order.

        String leaves are the reader-visible text surface — subplot titles, axis titles,
        legend names, annotation text. Numeric leaves matter too, but only in the places
        where a number IS a claim.

        ⚠️ The numeric half was added 2026-07-31 after a round-8 reviewer defeated the
        string-only version: moving the *certified* Maxwell–Garnett marker from
        `f = 1/2` to `f = 0.55`, while its label still read
        `f = 1/2 ⟹ ε_eff = 2 (certified)`, left this check green. Scalar coordinates
        serialize as JSON numbers, not string leaves, so a text-only comparison cannot
        see a certified point that has silently moved off the value it certifies.

        Bulk trace arrays are deliberately EXCLUDED: `x`/`y`/`z` lists are hundreds of
        floats whose low-order digits move with library versions, and comparing them
        would make the check fire on non-claims. Scalar positions do not have that
        problem — an annotation anchor, a vline abscissa, a single-point marker — and
        those are exactly where a figure asserts "this value is certified".
        """
        out: list[str] = []
        if isinstance(obj, str):
            out.append(obj)
        elif isinstance(obj, bool):
            out.append(f"{_path}={obj}")
        elif isinstance(obj, (int, float)):
            out.append(f"{_path}={obj!r}")
        elif isinstance(obj, dict):
            # Plotly serializes a numpy array as {"dtype": "f8", "bdata": "<base64>"}.
            # `bdata` is a STRING, so without this branch it took the string arm above and
            # was compared byte-for-byte — the exact opposite of the bulk-array rule below,
            # which only ever saw arrays that happened to be Python lists at the call site.
            # Measured 2026-07-31 (D11 round-8 finding 5.1): D11 has 24 base64 arrays and 0
            # plain lists reaching the rule; D12 has 32 and 2. So the discriminator was
            # "numpy or list at the call site", not "claim or not", and 56 bulk curves were
            # being compared to the last bit — a 1e-15 jitter would have failed the check.
            # Both encodings now route through the SAME length-only rule.
            if isinstance(obj.get("bdata"), str) and "dtype" in obj:
                out.append(f"{_path}[bdata:{obj['dtype']}]="
                           + _array_digest(_decode_bdata(obj)))
                return out
            for k in sorted(obj):
                out.extend(_strings_in(obj[k], f"{_path}.{k}" if _path else str(k)))
        elif isinstance(obj, list):
            # A long all-numeric list is plotted data, not a claim: keep only its length,
            # so a trace losing points still shows up while float jitter does not.
            nums = sum(1 for v in obj if isinstance(v, (int, float)))
            if nums > _BULK_ARRAY_MIN and nums == len(obj):
                out.append(f"{_path}[nums]=" + _array_digest(list(obj)))
                return out
            for i, v in enumerate(obj):
                out.extend(_strings_in(v, f"{_path}[{i}]"))
        return out

    def _texts(nb) -> list[str]:
        """Every claim-bearing output payload, in order.

        ⚠️ Figure output is the point (D11 round-7 BLOCKER 5.1 was a stale *figure*,
        not stale stdout). In this repo figures serialize as
        `application/vnd.plotly.v1+json`, so an implementation that collected only
        `text/plain` / `text/html` / `application/json` — as the first version of this
        function did — would ignore all four D11 figures and pass green on precisely the
        defect it exists to catch. Any `*json*` MIME key is descended into for its string
        leaves. Raster image payloads are still ignored: bit-level PNG churn is not a
        claim.
        """
        out = []
        for cell in nb.cells:
            if cell.cell_type != "code":
                continue
            for o in cell.get("outputs", []) or []:
                if "text" in o:
                    out.append("".join(o["text"]))
                d = (o.get("data") or {})
                for key in sorted(d):
                    # `text/markdown` added 2026-07-31 (D11 round-10 5.1). The digest
                    # closed the numeric hole, but the MIME allow-list one level up was
                    # still narrow: the reviewer injected a `text/markdown` output
                    # asserting C = +1 beside the name of the theorem certifying C = −1,
                    # and this check reported "stored output matches a fresh run". Any
                    # rendered text a reader sees is a claim surface.
                    # `image/svg+xml` added 2026-07-31 (D11 round-12). SVG was in neither
                    # the allow-list nor the `json` branch, so the reviewer appended an SVG
                    # cell, executed it, then edited ONLY the stored SVG to read "C = +1"
                    # and "3.3177 (certified)" — the exact two claims this guard exists to
                    # protect — and it reported "stored output matches a fresh run". SVG is
                    # the realistic attack because GitHub does not render Plotly JSON, so a
                    # static renderer is what an author reaches for.
                    #
                    # ⚠️ ALLOW-LIST INVERTED TO A DENY-LIST 2026-08-14 (D11 Stage-13
                    # round-10 finding 5.2(a)). Every widening above was a round of
                    # whack-a-mole: `text/markdown`, then `text/latex`, then
                    # `image/svg+xml`, each added after a reviewer hid a claim in the one
                    # MIME key the list did not name. Claim-bearing-ness is not a
                    # function of the MIME key, any more than it was a function of array
                    # length — so the discriminator is inverted. Everything is collected
                    # EXCEPT raster images, where bit-level churn is not a claim, and
                    # `application/vnd.jupyter.widget-state+json`-style state blobs still
                    # route through the `json` branch for their string leaves.
                    #
                    # NOT COVERED by this function, stated so the next round starts from
                    # the boundary instead of rediscovering it: (1) MARKDOWN CELL SOURCE
                    # — a markdown cell has no code to re-execute, so a re-execution gate
                    # is structurally incapable of seeing it; that surface is guarded by
                    # `notebook_markdown_retracted_claims` instead. (2) Raster pixels.
                    # (3) Anything a reader sees only after running the notebook
                    # themselves.
                    if key in _NB_OPAQUE_MIME:
                        continue
                    if "json" in key:
                        out.extend(_strings_in(d[key]))
                    else:
                        v = d[key]
                        out.append(v if isinstance(v, str)
                                   else "".join(v) if isinstance(v, list) else repr(v))
        return out

    details: list[Detail] = []
    all_pass = True
    for nb_path in targets:
        try:
            stored = nbformat.read(nb_path.open(), as_version=4)
            fresh = nbformat.read(nb_path.open(), as_version=4)
            client = NotebookClient(fresh, timeout=180, kernel_name="python3",
                                    resources={"metadata": {"path": str(nb_path.parent)}})
            client.execute(env=_H.notebook_kernel_env())
        except Exception as exc:
            all_pass = False
            details.append(Detail(nb_path.name, False,
                                  f"could not re-execute for comparison: "
                                  f"{type(exc).__name__}: {exc}"))
            continue

        a, b = _texts(stored), _texts(fresh)
        if a == b:
            details.append(Detail(nb_path.name, True,
                                  f"stored output matches a fresh run "
                                  f"({len(a)} text payloads)"))
            continue
        all_pass = False
        diff = next((f"stored={x[:160]!r} fresh={y[:160]!r}"
                     for x, y in zip(a, b) if x != y),
                    f"payload count differs: stored={len(a)} fresh={len(b)}")
        details.append(Detail(
            nb_path.name, False,
            f"STORED OUTPUT IS STALE — a fresh run produces different text. "
            f"This notebook ships as a bundle artifact, so the stored output is what a "
            f"reader sees. Re-execute in place: "
            f"`uv run jupyter nbconvert --to notebook --execute --inplace "
            f"notebooks/{nb_path.name}`. First divergence: {diff}"))

    details.insert(0, Detail(
        "summary", all_pass,
        f"{len(targets)} bundle companion notebook(s) compared against a fresh run; "
        f"non-bundle notebooks are NOT covered here (cost) and rely on notebook_exec"))
    return CheckResult(passed=all_pass, details=details)


# ═══════════════════════════════════════════════════════════════════════
# CHECK 22: bundle source freshness (Phase 7a sub-wave 7a.1.4)
# ═══════════════════════════════════════════════════════════════════════

@register_check(
    "bundle_source_freshness",
    "Bundle source-paper mtime ≤ bundle last_lift; flag stale bundles",
)
def check_bundle_source_freshness() -> CheckResult:
    """For each bundle (per `papers/<bundle>/bundle_metadata.json`),
    detect whether any of its source papers (per
    `docs/PAPER_DRAFT_MAPPING.md`) has been modified since the bundle's
    last lift. Stale bundles need Stage-13 re-invocation per
    `docs/LATE_PHASE6_ABSORPTION_PROTOCOL.md`.

    Default mode: advisory (every detail.warning=True passes the check).
    Strict mode (`validate.py --strict`): freshness-stale bundles fail.

    Phase 7a sub-wave 7a.1.4 deliverable. Schema reference:
    `docs/BUNDLE_DIRECTORY_SCHEMA.md`.
    """
    try:
        from check_bundle_source_freshness import check as _run_check
    except ImportError as exc:
        # An unimportable module is the strongest possible non-measurement.
        return CheckResult(
            passed=False,
            measured=False,
            error=f"check_bundle_source_freshness module unavailable: {exc}",
        )

    findings = _run_check()
    if not findings:
        # ⚠️ ZERO bundles measured, and this reported a MEASUREMENT for five rounds.
        # It is the ADR-009 H1 anchor-retarget scenario applied to the whole bundle
        # corpus: move `papers/` and CHECK 22 returns green over nothing.
        #
        # Both guards were blind to it, which is why five rounds missed it. The AST
        # scanner only sees `except` handlers and `if`s whose test calls a presence
        # function — the test here is `not findings`. The keyword scanner does not
        # match "no bundle directories initialized yet". Neither instrument could
        # see the site, so nothing contradicted `_registry.py`'s citing THIS check
        # as the example of a population-unreachable non-measurement.
        return CheckResult(
            passed=True,
            measured=False,
            details=[Detail(
                "scope",
                True,
                "no bundle directories initialized yet (pre-Phase-7-execution state)",
                measured=False,
            )],
        )

    details: List[Detail] = []
    n_warn = 0
    n_fail = 0
    for f in findings:
        bundle = f["bundle"]
        msg = f["message"]
        passed = f["passed"]
        warning = f.get("warning", False)
        # In strict mode, WARN bundles fail
        if _cfg.STRICT_MODE and warning:
            passed = False
        details.append(Detail(
            f"bundle:{bundle}",
            passed,
            msg,
            warning=warning,
            measured=f.get("measured", True),
        ))
        if not passed:
            n_fail += 1
        elif warning:
            n_warn += 1

    summary_msg = (
        f"{len(findings)} sub-findings: {n_fail} FAIL / {n_warn} WARN / "
        f"{len(findings) - n_fail - n_warn} PASS"
    )
    if _cfg.STRICT_MODE:
        summary_msg += " (strict mode: WARN promoted to FAIL)"

    # ⚠️ FAIL-CLOSED, and deliberately so. If ANY bundle's freshness could not be
    # established, this check did not measure its population — and the `--ci`
    # floor is exactly the instrument meant to see that. In a healthy tree no
    # detail is unmeasured and this is True; with `lean/.lake` absent all 21 go
    # dark and the floor catches it instead of counting a full measurement.
    # Count BEFORE inserting, so the summary is never in its own population.
    n_unmeasured = sum(1 for d in details if not d.measured)
    if n_unmeasured:
        summary_msg += f" — {n_unmeasured} UNMEASURED"
    details.insert(0, Detail("summary", n_fail == 0, summary_msg,
                             measured=(n_unmeasured == 0)))

    return CheckResult(
        passed=(n_fail == 0),
        measured=(n_unmeasured == 0),
        details=details,
    )



@register_check(
    "architecture_inventory_fresh",
    "docs/architecture/SURFACE_INVENTORY.md matches a fresh derivation from the code")
def check_architecture_inventory_fresh() -> CheckResult:
    """The end-to-end architecture map is split into a NARRATIVE and a CENSUS, and this
    gates the census.

    `docs/architecture/END_TO_END_MAP.md` explains how work moves from a roadmap to a
    signed-off publication; `SURFACE_INVENTORY.md` lists *what exists* — every check, gate,
    hook, agent, command, graph type, registry and bundle — derived by
    `scripts/architecture_inventory.py` from the artifact that owns each population.

    The split exists because narrative counts rot, provably and repeatedly here.
    `WAVE_EXECUTION_PIPELINE.md` once opened on a stage count shorter than its own live
    stage list, quoted a check total from an earlier era, and froze the roster at a bundle
    count predating the bundles authorized since. Each was true when written; all three
    have since been repaired, which is the point rather than a reason to relax the rule —
    they were repaired by hand, one at a time, after a reader had already been misled.
    A map nobody can trust is worse than no map, because it is quoted.

    So the census is regenerated, never hand-edited, and this check fails when the tracked
    file no longer matches a fresh run. Regenerate with:

        uv run python scripts/architecture_inventory.py --write

    ⚠️ Deliberately NOT auto-regenerating, unlike its neighbours in this module. A change in
    the inventory means the SYSTEM changed shape — a check appeared, a gate moved, an agent
    was added — and that should be seen and committed by a person, not silently absorbed
    into a passing run. `counts_fresh` auto-regenerates because a count moving is routine;
    the surface moving is not.
    """
    inv = _H.SCRIPT_DIR / "architecture_inventory.py"
    doc = _H.DOCS_DIR / "architecture" / "SURFACE_INVENTORY.md"
    if not inv.exists():
        return CheckResult(passed=True, measured=False, details=[Detail(
            "generator_present", True, f"{inv} absent — nothing to measure", warning=True)])
    if not doc.exists():
        return CheckResult(passed=False, details=[Detail(
            "doc_present", False,
            f"{doc} is missing — run `uv run python scripts/architecture_inventory.py "
            f"--write`. An absent census is not a fresh one.")])

    import importlib.util
    import sys as _sys
    spec = importlib.util.spec_from_file_location("_arch_inventory", inv)
    mod = importlib.util.module_from_spec(spec)
    _sys.modules[spec.name] = mod   # register BEFORE exec — dataclasses probe sys.modules
    try:
        spec.loader.exec_module(mod)
        fresh = mod.render(mod.collect())
    except Exception as exc:  # noqa: BLE001
        return CheckResult(passed=False, details=[Detail(
            "derivation_runs", False,
            f"architecture_inventory.py failed to derive the surface ({exc}) — the census "
            f"cannot be confirmed, which is a failure, not a skip")])

    details: List[Detail] = []
    all_pass = True

    # ── Leg 2: no narrative in docs/architecture/ may state a census count ──────
    #
    # Regenerating the census fixes the census. It does NOTHING about a count written
    # into a narrative, and that is where every contradiction this directory has
    # produced actually lived: one map said 61 checks, another 59, the registry had 65,
    # and one sentence in one file managed to say 61 and 59 at once.
    #
    # Re-syncing them by hand is the lowest-value work in the repository and it recurs
    # on every addition. The fix is not to chase them — it is to make a count OUTSIDE
    # the derived file a hard failure, so there is nothing to chase. A narrative that
    # needs a magnitude links to SURFACE_INVENTORY.md instead.
    #
    # The noun set is deliberately narrow: ONLY populations SURFACE_INVENTORY owns. A
    # doc may still write "the four hazards" or "two caches" — those are stable
    # structural facts nothing else derives, and banning them would make this gate fire
    # on correct work, which per VALIDATION_GATE_TOPOLOGY §3 is how a gate gets
    # switched off.
    arch_dir = doc.parent
    census_nouns = (r"checks?|gates?|hooks?|agents?|commands?|bundles?|"
                    r"node types?|edge types?|validation modules?|"
                    # theorems/declarations added 2026-08-11: a corpus count sat in
                    # VALIDATION_ARCHITECTURE for three rounds, outside every mechanical
                    # guard, while the same file declared such figures forbidden. It moves
                    # on every Lean wave, so prose restating it is a census nobody
                    # reconciles. The live values are derived in counts.json and gated by
                    # `theorem_census_agrees`.
                    r"theorems?|declarations?")
    # (?<![-#\w]) — a digit preceded by a hyphen or a hash is part of a NAME or an
    # ORDINAL, never a count. "Tier-2 checks" is the tier's name; "Invariant #4 gate"
    # is the invariant's number. Both were false positives on correct prose, and per
    # VALIDATION_GATE_TOPOLOGY §3 a gate that fires on correct work gets switched off.
    # `registries` is deliberately absent from the nouns: "rebinding creates two
    # registries" describes a bug mechanism, not the census's registry table.
    # ⚠️ THIS MATCHES ADJACENCY, NOT THE CLASS — a stated limit, not an oversight.
    # `22,669 machine-checked theorems` passes: one adjective separates the number from
    # the noun, and that is this project's own house phrasing (`papers/I1` writes exactly
    # it). Widening to a bounded adjective gap was tried and REVERTED: it caught no live
    # violation and produced three false positives on correct prose — a quoted historical
    # tally, "gate" used as a verb, and `checks` inside the identifier `run_checks`. Per
    # VALIDATION_GATE_TOPOLOGY §3 a gate that fires on correct work gets switched off, so
    # precision wins here and the residue is covered by review, not by this pattern.
    count_re = re.compile(
        r"(?<![-#\w])(?:\d[\d,]*|one|two|three|four|five|six|seven|eight|nine|ten|eleven|twelve)\b"
        r"[\s*_`]*(?:" + census_nouns + r")\b",
        re.IGNORECASE)
    offenders: list[str] = []
    scanned = 0
    for md in sorted(arch_dir.glob("*.md")):
        if md.name == doc.name:      # the census is where counts BELONG
            continue
        scanned += 1
        for i, line in enumerate(md.read_text().splitlines(), 1):
            if line.lstrip().startswith(">") and "SURFACE_INVENTORY" in line:
                continue             # a pointer AT the census may name what it holds
            m = count_re.search(line)
            if m:
                offenders.append(f"{md.name}:{i} {m.group(0).strip()!r}")

    # ── Leg 3: no narrative may enumerate a registry AS IF COMPLETE ────────────
    #
    # Leg 2 guards a count; it does not guard a LIST. Every doc defect the
    # post-ADR-011 reconciliation found was an enumerated roster in prose
    # (ledger V59): two maps naming three reviewers when there were four, and
    # `_VALID_BUNDLE_TARGETS`' members transcribed into schema prose.
    # `END_TO_END_MAP` §9 already states the rule — "an enumerated roster in prose
    # goes stale exactly as an enumerated roster in code does, but nothing fails
    # when it happens" — and that document's own diagram then went stale by it.
    #
    # ⚠️ THE OBVIOUS PREDICATE IS WRONG AND WAS MEASURED BEFORE BEING BUILT.
    # TODO-D30 proposed flagging any narrative line naming >=3 registry members.
    # Measured against the live corpus that fires on **7 lines, all of them
    # correct prose** — "D1, D2 and D3 all cite the same Stage-13 sweep",
    # "D6+D9 share zero declarations" — and on **0 defects**. A gate that fires
    # on correct work gets switched off (VALIDATION_GATE_TOPOLOGY §3).
    #
    # The distinguishing feature is not the enumeration, it is the TOTALISING
    # claim wrapped around it: "the three reviewers are ...", "the existing
    # bundles are ...". Discussing several members is not asserting the set.
    # Measured with the totalising requirement: 0 live offenders, and both
    # reconstructed historical defects fire.
    from bundle_registry import BUNDLE_CODES as _BC
    _agent_dir = _H.PROJECT_ROOT / ".claude/plugins/skeft-qa/agents"
    _registries = {
        "bundles": sorted(_BC),
        "reviewers": sorted(p.stem for p in _agent_dir.glob("*.md")),
    }
    _roster_link_re = re.compile(
        r"bundle_registry|SURFACE_INVENTORY|BUNDLE_CODES|plugins/skeft-qa|registry",
        re.IGNORECASE)
    _totalising_re = re.compile(
        r"\b(?:the|all|every|each|only|consists? of|comprises?|namely)\b"
        r"[^.]{0,60}\b(?:bundles?|targets?|reviewers?|agents?|codes?)\b",
        re.IGNORECASE)
    roster_offenders: list[str] = []
    for _rname, _members in _registries.items():
        if len(_members) < 3:
            continue
        _mem_re = re.compile(r"(?<![\w/-])("
                             + "|".join(map(re.escape, _members)) + r")(?![\w-])")
        for md in sorted(arch_dir.glob("*.md")):
            if md.name == doc.name:
                continue
            for i, line in enumerate(md.read_text().splitlines(), 1):
                if (len(set(_mem_re.findall(line))) >= 3
                        and _totalising_re.search(line)
                        and not _roster_link_re.search(line)):
                    roster_offenders.append(f"{md.name}:{i} [{_rname}]")
    details.append(Detail(
        "no_rosters_in_narratives", not roster_offenders,
        f"{scanned} narrative doc(s) enumerate no registry as if complete"
        if not roster_offenders else
        f"registry roster enumerated as complete in a narrative — name the "
        f"mechanism and link its registry instead of transcribing members: "
        f"{roster_offenders[:6]}"))
    if roster_offenders:
        all_pass = False

    # ── Leg 4: every owned document answers the question README assigns it ────
    #
    # TODO-D8. Assertion-granularity verification is a SOUNDNESS check: it asks
    # whether every sentence present is true. It cannot ask whether a REQUIRED
    # sentence is absent. `README.md:14` assigned "how does work get from a
    # roadmap to a signed-off publication?" to `END_TO_END_MAP.md`, which
    # contained no promotion path at all until 2026-08-07 — while both documents
    # were verified 100 % accurate at assertion granularity, and the suite, the
    # ledger and this very check were all green.
    #
    # The contract is a DECLARED BIDIRECTIONAL LINK, compared verbatim, not a
    # keyword proxy: README says document X answers question Q, and X must carry
    # `> **Answers:** Q`. A keyword heuristic would pass on a document that
    # merely mentions the topic, which is the failure mode being closed.
    #
    # ⚠️ This is a completeness FLOOR, not proof of adequacy. It catches an
    # assignment that drifted away from its answer; it cannot judge whether the
    # answer is good. Stated so nobody reads a green here as more than it is.
    import re as _re
    readme_path = arch_dir / "README.md"
    contract_bad: list[str] = []
    n_owned = 0
    try:
        readme_txt = readme_path.read_text(encoding="utf-8")
    except OSError:
        readme_txt = ""
    for q, dname in _re.findall(
            r"^\|\s*(.+?)\s*\|\s*\[`([^`]+)`\]\([^)]+\)\s*\|\s*$", readme_txt, _re.M):
        if q.lower() == "your question":
            continue
        n_owned += 1
        target = arch_dir / dname
        if not target.is_file():
            contract_bad.append(f"{dname} (assigned but absent)")
            continue
        body = target.read_text(encoding="utf-8", errors="ignore")
        if f"**Answers:** {q}" not in body:
            contract_bad.append(f"{dname} (no verbatim Answers line)")
    if n_owned == 0:
        all_pass = False
        details.append(Detail(
            "owned_questions", False,
            "README.md's ownership table parsed to zero rows — the completeness "
            "leg walked an empty population, which is not evidence that it holds"))
    else:
        details.append(Detail(
            "documents_answer_their_question", not contract_bad,
            f"{n_owned} owned document(s) each declare the question README assigns them"
            if not contract_bad else
            f"ownership assignment without a matching answer: {contract_bad}. Add "
            f"`> **Answers:** <question>` verbatim, or fix README's table."))
        if contract_bad:
            all_pass = False

    # A scan that matched nothing because it walked nothing passes vacuously (D5 §2.5).
    if scanned == 0:
        all_pass = False
        details.append(Detail(
            "narratives_scanned", False,
            f"no narrative .md found beside {doc.name} — the no-counts leg walked an "
            f"empty population, which is not evidence that it holds"))
    else:
        details.append(Detail(
            "no_counts_in_narratives", not offenders,
            f"{scanned} narrative doc(s) in {arch_dir.name}/ state no census count"
            if not offenders else
            f"census count(s) written into a narrative — name the MECHANISM instead "
            f"of the magnitude, and link to whichever artifact OWNS the number: "
            f"{doc.name} for surfaces (checks, gates, hooks, agents, commands, "
            f"bundles, node/edge types, validation modules); docs/counts.json for "
            f"theorem and declaration counts. A corpus count does NOT belong in "
            f"{doc.name} — that file is compared verbatim against a fresh render, so "
            f"a hand-written number there fails leg 1 instead: {offenders[:6]}"))
        if offenders:
            all_pass = False

    # ── Leg 3: every path-like reference in a narrative must RESOLVE ──────────
    #
    # The rot path for these documents is a rename or a deletion: the prose keeps
    # naming `scripts/foo.py` long after it became `scripts/bar.py`, and nothing
    # notices because prose is not compiled. This is the cheapest mechanical guard on
    # doc ACCURACY that exists — it cannot check whether a description is true, but it
    # can check that everything the description names is still there.
    #
    # Deliberate absences are real and must not be forced out of the prose: the maps
    # name `scripts/pre_commit_hook.sh` precisely to say it does NOT exist, and name
    # runtime artifacts that a clean tree has never created. Those live in an explicit
    # exception set with a reason each, ratcheted — the set may SHRINK (when the thing
    # gets built, or the reference is dropped) and a new entry is a deliberate decision.
    deliberately_absent = {
        # AI-Defense Tier 1 names these as its implementation; both are absent, and
        # saying so is the finding. See ARCHITECTURE_TODOs A2.
        "scripts/pre_commit_hook.sh",
        "scripts/install_pre_commit.sh",
        # ⚠️ REASON CORRECTED 2026-08-12. This read "never created", which was true of the
        # tree and false of the mechanism: the P9a browser test clicked Confirm once and
        # the change bus wrote its first event immediately. It is a RUNTIME artifact —
        # absent in a clean checkout, present after anyone confirms a parameter — and is
        # now gitignored alongside the harness's other per-run logs. The exemption stands
        # either way; the reason had to stop being wrong.
        "docs/verification_log.jsonl",
        # Declared as a Bundles-tab input by DASHBOARD.md and named there precisely to say
        # it does NOT exist (ADR-012 C10/D22). Not gitignored either, so its absence is a
        # gap rather than a local-artifact convention. Drop this entry when the submission
        # event log acquires a store.
        "docs/submission_state.json",
        # Runtime artifacts: written during a /goal loop, absent in a clean tree.
        "active_issues.json",
        "blocked_questions.jsonl",
    }
    pathish = re.compile(r"^[A-Za-z_][\w./-]*\.(?:py|sh|md|json|lean|tex|jsonl|toml|yml)$")
    # ⚠️ `docker` added 2026-08-12 (ADR-012 P8d). `docker/docker-compose.graph.yml` EXISTS
    # and was reported dangling the moment DASHBOARD.md moved under `docs/architecture/` —
    # the scanner simply never walked that directory. A root missing from this tuple makes
    # a live file indistinguishable from a deleted one, which is the opposite of what this
    # leg is for, so the fix is the root and never an exception entry.
    roots = ("scripts", "docs", "tests", "src", "papers", "lean", "figures",
             "temporary", "notebooks", "docker", ".claude/plugins/skeft-qa")
    # `.lake` holds the whole Mathlib build tree — tens of thousands of files that no
    # architecture document references. Walking it turns a sub-second scan into minutes.
    skip_parts = {".lake", ".git", "__pycache__", "node_modules", ".pytest_cache"}
    known: set[str] = set()
    bases: set[str] = set()
    for r in roots:
        base = _H.PROJECT_ROOT / r
        if not base.is_dir():
            continue
        for f in base.rglob("*"):
            if not f.is_file() or skip_parts & set(f.parts):
                continue
            try:
                rel = f.relative_to(_H.PROJECT_ROOT).as_posix()
            except ValueError:
                continue
            known.add(rel)
            bases.add(f.name)
    for f in _H.PROJECT_ROOT.glob("*"):
        if f.is_file():
            known.add(f.name)
            bases.add(f.name)

    dangling: list[str] = []
    n_refs = 0
    for md in sorted(arch_dir.glob("*.md")):
        for tok in sorted(set(re.findall(r"`([^`\n]+)`", md.read_text()))):
            tok = tok.strip()
            if not pathish.match(tok) or tok in deliberately_absent:
                continue
            n_refs += 1
            if tok in known or tok in bases:
                continue
            if any(k.endswith("/" + tok) for k in known):
                continue
            dangling.append(f"{md.name}: {tok}")

    if n_refs == 0:
        all_pass = False
        details.append(Detail(
            "doc_refs_resolve", False,
            "no path-like reference found in any narrative — the scan matched nothing, "
            "which is not evidence that every reference resolves"))
    else:
        details.append(Detail(
            "doc_refs_resolve", not dangling,
            f"{n_refs} path-like reference(s) across {arch_dir.name}/ all resolve "
            f"({len(deliberately_absent)} documented-absent refs exempt)"
            if not dangling else
            f"reference(s) naming a file that does not exist — a rename or deletion "
            f"the prose did not follow: {dangling[:6]}"))
        if dangling:
            all_pass = False

    current = doc.read_text()
    if current == fresh:
        details.insert(0, Detail(
            "inventory_fresh", True,
            f"{doc.name} matches a fresh derivation ({len(fresh.splitlines())} lines)"))
        return CheckResult(passed=all_pass, details=details)

    cur_lines, new_lines = current.splitlines(), fresh.splitlines()
    first = next((i for i, (a, b) in enumerate(zip(cur_lines, new_lines)) if a != b),
                 min(len(cur_lines), len(new_lines)))
    details.insert(0, Detail(
        "inventory_fresh", False,
        f"{doc.name} is STALE — the system's surface changed and the census did not. "
        f"First divergence at line {first + 1}: tracked "
        f"{cur_lines[first][:90] if first < len(cur_lines) else '<eof>'!r} vs derived "
        f"{new_lines[first][:90] if first < len(new_lines) else '<eof>'!r}. "
        f"Run `uv run python scripts/architecture_inventory.py --write`."))
    return CheckResult(passed=False, details=details)


@register_check(
    "bundle_counts_fresh",
    "papers/<CODE>/bundle_counts.tex matches a fresh derivation from the bundle's apex closure")
def check_bundle_counts_fresh() -> CheckResult:
    """CHECK: a paper's own substrate figures cannot drift from its substrate.

    `\\bundleTheorems` / `\\bundleDecls` / `\\bundleModules` are generated per bundle by
    `scripts/render_bundle_counts.py` from that bundle's declared-apex closure. They
    exist because the **project-wide** `\\substantivetheorems` was being used for
    **paper-scoped** claims: measured 2026-08-09, E2's verification-chain parenthetical
    stated 26 329 against a verified chain of **6** theorems, and E1's stated the same
    against **11** (TODO-D9).

    ⚠️ **A generated macro is only as honest as its regeneration.** `\\substantivetheorems`
    was itself introduced to stop hand-maintained counts, and it produced the portfolio's
    largest numerical overclaim *because it grew with the library while the sentence
    around it stayed still*. A per-bundle macro fails the same way if nothing re-derives
    it after the apex list changes, so this check is part of the fix rather than a
    nicety.

    Delegates wholly to `render_bundle_counts.build()` — no second derivation lives here.
    The `chain_backing_targets_resolve` precedent is the reason: a check that carried its
    own resolver beside a working one disagreed with it and reported a third more
    failures than the truth.

    ⚠️ **A bundle with no declared apexes emits no file, and that is not a failure** — its
    substrate is UNKNOWN, and a `0` in a manuscript would be a confident wrong number.
    It is reported, and the missing `\\input` fails that draft's compile, which is the
    loud path. An existing file with no measurable derived body is instead a binding
    freshness failure: it can still be read by a manuscript.
    """
    try:
        import render_bundle_counts as rbc
    except Exception as exc:  # noqa: BLE001
        return CheckResult(passed=False, measured=False, details=[Detail(
            "import", False,
            f"could not import render_bundle_counts ({exc}) — per-bundle counts are "
            f"UNVERIFIED, not fresh")])

    try:
        rendered = rbc.build()
    except Exception as exc:  # noqa: BLE001
        return CheckResult(passed=False, measured=False, details=[Detail(
            "derive", False,
            f"could not derive per-bundle counts ({exc}) — UNVERIFIED, not fresh")])

    details: List[Detail] = []
    stale, missing, undeclared, unmeasurable, ok = [], [], [], [], 0
    for code, body in rendered.items():
        target = _H.PAPERS_DIR / code / "bundle_counts.tex"
        if body is None:
            if target.exists() or target.is_symlink():
                unmeasurable.append(code)
            else:
                undeclared.append(code)
            continue
        if not target.is_file():
            missing.append(code)
            continue
        if target.read_text() != body:
            stale.append(code)
        else:
            ok += 1

    if undeclared:
        details.append(Detail(
            "undeclared", True,
            f"{len(undeclared)} bundle(s) declare no apexes, so no counts file is emitted "
            f"(substrate UNKNOWN, not zero): {', '.join(sorted(undeclared))}", warning=True))
    for code in sorted(unmeasurable):
        details.append(Detail(
            f"unmeasurable:{code}", False,
            f"{code}: bundle_counts.tex exists but has no measurable derived body — "
            f"repair the declared apexes or remove the unsupported artifact and review its "
            f"manuscript inputs; UNVERIFIED, not fresh", measured=False))
    if not ok and not stale and not missing:
        return CheckResult(passed=False, measured=False, details=details + [Detail(
            "seam", False,
            "no bundle produced a counts file — an empty population cannot evidence "
            "freshness; UNVERIFIED, not passing")])
    for code in sorted(missing):
        details.append(Detail(
            f"missing:{code}", False,
            f"{code}: bundle_counts.tex is absent while its apexes are declared — run "
            f"scripts/render_bundle_counts.py (its draft's \\input will also fail)"))
    for code in sorted(stale):
        details.append(Detail(
            f"stale:{code}", False,
            f"{code}: bundle_counts.tex disagrees with a fresh derivation from its apex "
            f"closure — the paper is quoting a substrate figure it no longer has. Run "
            f"scripts/render_bundle_counts.py"))
    details.append(Detail(
        "summary", not (stale or missing or unmeasurable),
        f"{ok}/{ok + len(stale) + len(missing)} measurable declared bundle(s) carry a current "
        f"bundle_counts.tex; {len(unmeasurable)} existing artifact(s) have no measurable body"))
    return CheckResult(passed=not (stale or missing or unmeasurable), details=details)


# ═══════════════════════════════════════════════════════════════════════
# ADR-013 — the module census
# ═══════════════════════════════════════════════════════════════════════

#: Modules in `src/` and `scripts/` carrying no module docstring. Down-only.
#:
#: Measured 2026-08-13 at 4: `src/{dark_sector,fermi_hubbard,graphene}/__init__.py` and
#: `scripts/tests/test_system2.py`. 315 of 319 modules DO carry one, which is why this is
#: a ratchet and not a hard failure — three of the four are `__init__.py`, where a
#: docstring is a style question rather than a defect, and a gate that fires on correct
#: work gets switched off (VALIDATION_GATE_TOPOLOGY §3).
#:
#: ⚠️ **The ceiling keys on the UNDOCUMENTED set, so adding documented modules cannot move
#: it.** Building the census added `scripts/module_census.py` and took the population 318
#: → 319 without touching this number — which is the property a ratchet on a defect
#: population must have.
#:
#: ⚠️ **An earlier draft of ADR-013 also ratcheted a "title-only" population. It does not
#: exist**: it came from a character threshold, and the population moved with the
#: threshold (3 at ≤60 chars, 8 at "one line", 10 at "one line without terminal
#: punctuation"). The modules it flagged carry good docstrings. A non-arbitrary predicate
#: — the docstring restates the module name and adds no new word — returns zero.
_NO_DOCSTRING_CEILING: int = 4


@register_check("module_census_fresh",
                "docs/MODULE_CENSUS.md matches a fresh derivation, and the undocumented "
                "module population is ratcheted")
def check_module_census_fresh() -> CheckResult:
    """The census is derived from module docstrings via the AST; this asserts it is current
    and that the population it cannot describe is not growing.

    ⚠️ **The ratchet reads SOURCE, not the rendered artifact.** The census regenerates and
    auto-restages at the commit gate, so a check keyed on the artifact would be satisfied
    by the regeneration that introduced the regression — the artifact always agrees with
    itself. Counting undocumented modules from the walk is what makes the leg able to fail.
    """
    try:
        import module_census as mc
    except ImportError as exc:
        return CheckResult(passed=False, measured=False, details=[Detail(
            "import", False,
            f"SKIPPED — module_census not importable: {exc}; UNVERIFIED, not passing")])

    try:
        data = mc.collect()
        fresh = mc.render(data)
    except Exception as exc:  # noqa: BLE001 — a broken derivation must not read as clean
        return CheckResult(passed=False, measured=False, details=[Detail(
            "derive", False,
            f"module_census failed to derive ({exc}) — the census cannot be compared, "
            f"which is UNVERIFIED rather than fresh")])

    details: list[Detail] = []
    all_pass = True
    n_doc = len(data["documented"])
    n_un = len(data["undocumented"])

    # ── Leg 1: the seam. A walk that reached nothing proves nothing (guide §2.5) ──
    if n_doc + n_un == 0:
        return CheckResult(passed=False, measured=False, details=[Detail(
            "population", False,
            f"the walk over {list(mc.TREES)} found zero modules — the legs below would "
            f"pass vacuously over an empty population, which is not evidence they hold")])
    details.append(Detail(
        "population", True,
        f"{n_doc + n_un} module(s) walked across {', '.join(mc.TREES)}/"))

    # ── Leg 2: the tracked artifact matches a fresh derivation ────────────────
    if not mc.OUT_PATH.is_file():
        all_pass = False
        details.append(Detail(
            "census_fresh", False,
            f"{mc.OUT_PATH.name} is absent — run "
            f"`uv run python scripts/module_census.py --write`"))
    else:
        current = mc.OUT_PATH.read_text(encoding="utf-8")
        ok = current == fresh
        details.append(Detail(
            "census_fresh", ok,
            f"{mc.OUT_PATH.name} matches a fresh derivation ({n_doc} described)"
            if ok else
            f"{mc.OUT_PATH.name} is STALE — a module docstring changed and the census did "
            f"not follow. Run `uv run python scripts/module_census.py --write`. It is "
            f"regenerated and restaged by the commit gate, so a stale one means that gate "
            f"did not run for this change."))
        if not ok:
            all_pass = False

    # ── Leg 3: the undocumented population is ratcheted, down-only ────────────
    ok = n_un <= _NO_DOCSTRING_CEILING
    names = [rel for rel, _ in data["undocumented"]]
    details.append(Detail(
        "undocumented_modules", ok,
        f"{n_un} module(s) without a docstring, at or below the down-only ceiling of "
        f"{_NO_DOCSTRING_CEILING}"
        if ok else
        f"{n_un} module(s) without a docstring EXCEEDS the down-only ceiling of "
        f"{_NO_DOCSTRING_CEILING}. The census cannot describe them, and the fix is a "
        f"docstring in the module rather than a line in a hand-maintained catalogue: "
        f"{names[:8]}"))
    if not ok:
        all_pass = False
    elif n_un < _NO_DOCSTRING_CEILING:
        details.append(Detail(
            "ratchet_slack", True,
            f"the ceiling now carries {_NO_DOCSTRING_CEILING - n_un} of headroom — lower it "
            f"to {n_un} in this commit; a ratchet with slack cannot fire (guide §2.3)",
            warning=True))

    return CheckResult(passed=all_pass, details=details)
