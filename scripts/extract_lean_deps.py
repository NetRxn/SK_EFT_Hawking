#!/usr/bin/env python3
"""Lean Declaration Extraction Wrapper — the Lean declaration taxonomy plus
per-declaration axiom dependencies.

Manages staleness checking and invocation of the Lean meta script
`ExtractDeps.lean`. Provides `load_lean_deps()` for use by
`build_graph.py` and other consumers.

The JSON is stored in `lean/lean_deps_shards/` with a source hash file at
`lean/lean_deps.json.hash`. Re-extraction only happens when .lean
files change.
"""

from __future__ import annotations

import hashlib
import json
import logging
import subprocess
import sys
from pathlib import Path

if __package__:
    from . import lean_dep_store as store
    from .lean_slots.state import HeavyChildInterrupted, heavy_lock
else:
    import lean_dep_store as store
    from lean_slots.state import HeavyChildInterrupted, heavy_lock

logger = logging.getLogger(__name__)

PROJECT_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = PROJECT_ROOT / "lean" / "SKEFTHawking"
LEAN_ROOT = PROJECT_ROOT / "lean"
JSON_PATH = LEAN_ROOT / "lean_deps.json"
HASH_PATH = LEAN_ROOT / "lean_deps.json.hash"
# In-repository libraries that SKEFTHawking imports. Their axioms reach its records.
IMPORTED_LIBRARIES = ("NavierStokes",)


def serialize_deps(data: list) -> str:
    """Return the legacy canonical representation for independent comparisons."""
    return store.serialize_deps(data)


def compute_lean_hash() -> str:
    """SHA-256 hash (16 hex chars) of all .lean source files (recursive).

    Uses ``rglob("*.lean")`` to walk every subdirectory under ``SKEFTHawking/``
    so that changes inside namespace folders (e.g. ``GloriosoLiu/``,
    ``CrooksAnalogHawking/``, ``QuantumCrooks/``, ``SymTFTAudit/``,
    ``Resurgence/``) trigger re-extraction. The earlier non-recursive
    ``glob`` missed sub-directory edits and let ``lean_deps.json`` go stale
    silently — observed during Phase 6n session 7 when the new
    ``CrooksAnalogHawking/SKEFTHorizonBridge.lean`` and modified
    ``GloriosoLiu/{EntropyCurrent,OnsagerReciprocity}.lean`` did not refresh
    counts because no top-level file changed.

    ⚠️ **The root aggregate is hashed too, and it is the load-bearing one.**
    ``lean/SKEFTHawking.lean`` sits ONE LEVEL ABOVE ``LEAN_DIR`` and is what
    ``ExtractDeps.lean`` imports, so it alone decides **which modules are in scope
    for extraction**. Adding or removing an import there changes the extracted
    population without touching any file under ``SKEFTHawking/`` — so hashing only
    the subtree left the one edit that changes scope invisible to the cache.

    That is the same defect the paragraph above records fixing, one level up: the
    earlier repair widened the walk from ``glob`` to ``rglob`` — it went *deeper*
    and never went *up*. Added 2026-08-06 after the end-to-end architecture map
    measured it (`docs/architecture/END_TO_END_MAP.md` §4).

    ``IMPORTED_LIBRARIES`` are hashed as well: a new axiom in one of them changes the axiom
    closure recorded for every SKEFTHawking declaration that depends on it.
    """
    hasher = hashlib.sha256()
    if LEAN_DIR.is_dir():
        for fp in sorted(LEAN_DIR.rglob("*.lean")):
            hasher.update(fp.read_bytes())
    # The aggregate LAST and unconditionally — a missing aggregate must change the
    # hash too, or its deletion would read as "nothing changed".
    aggregate = LEAN_ROOT / "SKEFTHawking.lean"
    hasher.update(aggregate.read_bytes() if aggregate.is_file() else b"<absent>")
    for library in IMPORTED_LIBRARIES:
        for fp in [LEAN_ROOT / f"{library}.lean", *sorted((LEAN_ROOT / library).rglob("*.lean"))]:
            if fp.is_file():
                hasher.update(fp.read_bytes())
    return hasher.hexdigest()[:16]


def _needs_refresh() -> bool:
    """Check if lean_deps.json is stale or missing."""
    if not store.storage_path(JSON_PATH).is_file():
        return True
    if not HASH_PATH.exists():
        return True
    stored_hash = HASH_PATH.read_text().strip()
    return stored_hash != compute_lean_hash()


def _run_extraction() -> bool:
    """Run the Lean extraction script and write the JSON output.

    Serialized at the extraction CHOKEPOINT by the shared ``regen_lock("lean_deps")``
    (ADR-005 D-G.1). The regen lock was previously applied only at the ``/sync``
    orchestration layer, so direct ``load_lean_deps()`` callers (``validate.py``
    ``graph_integrity``, ``build_graph.py``, the dashboard, a swarm lead) bypassed it and
    could launch competing ~5-min extractions — the multi-agent stampede. Wrapping it here
    means every entry point inherits both cross-checkout heavy admission and single-writer
    serialization. A participating heavy holder makes admission fail non-green; the
    existing per-artifact guard can still skip older, unwrapped regen callers.
    """
    # Local import + path guard: harness_lock lives alongside this script.
    import sys as _sys
    _sys.path.insert(0, str(Path(__file__).resolve().parent))
    import harness_lock  # noqa: E402

    # Host contention must fail fast, including same-clone callers.
    with heavy_lock(), harness_lock.regen_lock("lean_deps") as got:
        if not got:
            # ⚠️ WARNING, not INFO. A skip means this process is about to read a
            # lean_deps.json it KNOWS is stale — `_needs_refresh()` already returned True.
            # Everything downstream (counts, the atlas, the graph, the axiom closure) is then
            # computed from the previous extraction. At INFO this was invisible under the
            # default logging level, so a caller could not tell a refreshed run from a skipped
            # one (ARCHITECTURE_TODOs A1).
            logger.warning(
                "lean_deps is STALE and its regen is held by another process — proceeding on "
                "the PREVIOUS extraction. Counts, atlas, graph and axiom-closure results from "
                "this run reflect the older tree; re-run once the other process finishes."
            )
            return False
        return _run_extraction_locked()


def _run_extraction_locked() -> bool:
    """The actual extraction body (runs only while holding the lean_deps regen lock)."""
    source_before = compute_lean_hash()
    logger.info("Lean deps stale — running ExtractDeps.lean...")
    try:
        # Timeout: 1800s = 30 min. ExtractDeps walks every declaration in
        # the SKEFTHawking namespace (~5000+ decls post-Phase-6m) and runs
        # `collectAxioms` on each. Phase 7a sub-wave 7a.0.4 bump from 600s.
        result = subprocess.run(
            ["lake", "env", "lean", "--run", "SKEFTHawking/ExtractDeps.lean"],
            capture_output=True,
            text=True,
            cwd=str(LEAN_ROOT),
            timeout=1800,
        )
        if result.returncode < 0:
            raise HeavyChildInterrupted("dependency extraction terminated by signal")
        if result.returncode != 0:
            # Lean reports import/elaboration errors on STDOUT (stderr is often
            # empty) — surface both, or failures look blank (2026-07-13 lesson:
            # a missing-olean error hid on stdout through repeated sync failures).
            err = (result.stderr or "").strip() or (result.stdout or "").strip()
            logger.error("ExtractDeps.lean failed:\n%s", err[:500])
            raise RuntimeError(f"ExtractDeps failed: {err[:500]}")

        # Phase 5v Wave 9e: Lean sometimes prints compile warnings
        # (e.g. "String.trim has been deprecated") to stdout before the
        # JSON array. Strip any non-JSON prefix before parsing. The
        # JSON output always begins with `[{` (array of objects).
        stdout = result.stdout
        array_start = stdout.find('[{')
        if array_start > 0:
            prefix = stdout[:array_start].strip()
            if prefix:
                logger.warning("ExtractDeps emitted non-JSON prefix (stripped): %s",
                               prefix[:300])
            stdout = stdout[array_start:]

        # Validate JSON before writing
        data = json.loads(stdout)
        assert isinstance(data, list), "ExtractDeps output must be a JSON array"

        # Persist LINE-ORIENTED, not ExtractDeps' single-line stdout — see serialize_deps().
        if compute_lean_hash() != source_before:
            raise RuntimeError("Lean sources changed during extraction; retry on a stable tree.")
        if store.storage_path(JSON_PATH) == JSON_PATH:
            JSON_PATH.write_text(serialize_deps(data), encoding="utf-8")
            HASH_PATH.write_text(source_before)
        else:
            store.write(JSON_PATH, data, source_fingerprint=source_before)
        logger.info("Wrote %d declarations to %s", len(data), JSON_PATH)

        # Stage EXTRACT_NAME_DEPS diagnostics from stderr to user visibility.
        if result.stderr:
            # Lean stderr includes our `[name_deps]` status lines — surface
            # them so users know whether proof-dep data is populated.
            for line in result.stderr.splitlines():
                if line.startswith('[name_deps]'):
                    logger.info(line)
        return True

    except FileNotFoundError:
        logger.warning("lake not found — cannot run ExtractDeps. Using cached data if available.")
        if not store.present(JSON_PATH):
            raise RuntimeError("No cached lean_deps.json and lake not available")
        return False
    except subprocess.TimeoutExpired as exc:
        logger.error("ExtractDeps timed out after 1800s")
        raise HeavyChildInterrupted("dependency extraction timed out") from exc


def load_lean_deps() -> list[dict]:
    """Load Lean declaration data, refreshing if stale.

    Returns a list of declaration dicts with keys:
        name, kind, module, type, axiom_deps_project, axiom_deps_core, structure_fields
    """
    if _needs_refresh():
        _run_extraction()

    if not store.present(JSON_PATH):
        logger.warning("lean_deps.json not found — returning empty list")
        return []

    return store.read(JSON_PATH)


def main() -> int:
    """CLI entry point: refresh `lean_deps.json` if stale (hash-guarded, regen-locked).

    Historically this module was library-only — running it as a script was a SILENT
    no-op (arm-2 friction, 2026-07-12). This entry point makes the script form honest:
    it configures logging (the library's `logger.info` lines are invisible without a
    handler), runs the same guarded `load_lean_deps()` every consumer uses, and reports
    what happened. `--check` reports staleness without extracting (exit 1 if stale).
    """
    import argparse

    logging.basicConfig(level=logging.INFO, format="%(message)s")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="report staleness only; do not extract (exit 1 if stale)")
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--materialize", type=Path, metavar="OUTPUT",
                         help="reassemble the verified graph to a separate legacy JSON file")
    options.add_argument("--repair", action="store_true",
                         help="regenerate even if the source hash matches (requires Lean)")
    args = parser.parse_args()
    if args.check and (args.materialize or args.repair):
        parser.error("--check is read-only; select only one operation")
    if args.materialize:
        output = args.materialize.resolve()
        if output in (JSON_PATH.resolve(), HASH_PATH.resolve()) or (
                (JSON_PATH.parent / store.SHARD_DIR).resolve() in output.parents):
            parser.error("--materialize must not overwrite the stored graph or its source hash")
        output.write_bytes(store.canonical_bytes(JSON_PATH))
        return 0
    if args.repair:
        if not _run_extraction():
            logger.error("Lean dependency repair did not run.")
            return 1
        store.canonical_bytes(JSON_PATH)
        return 1 if _needs_refresh() else 0

    if args.check:
        stale = _needs_refresh()
        if not stale:
            store.canonical_bytes(JSON_PATH)
        print(f"lean_deps.json: {'STALE (extraction needed)' if stale else 'fresh'}")
        return 1 if stale else 0

    stale_before = _needs_refresh()
    decls = load_lean_deps()
    if _needs_refresh():
        logger.error("Lean dependency snapshot is still stale after the refresh attempt.")
        return 1
    print(f"lean_deps.json: {len(decls)} declarations "
          f"({'refreshed' if stale_before else 'already fresh — no extraction run'})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
