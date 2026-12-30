#!/usr/bin/env python3
"""Regenerate ``lean/SKEFTHawking/KernelNoGos.lean`` — the Lean-side consolidated fence for the
kernel-verified no-gos.

**DERIVED artifact — never hand-edit the ``.lean`` output.** The single source of truth is the
``KERNEL_NOGO_REGISTRY`` in ``src/core/constants.py`` (already consumed by ``atlas_view.py`` for the
negative frontier and by ``validate.py`` for the ``nogo_substrate_integrity`` gate). This script adds
a *Lean-visible* view of that same registry: it reads the explicit fully-qualified backing-module associations from
``KERNEL_NOGO_BACKING_MODULES``, then emits a module that

  (a) ``import``s every source module (so the module is in the build closure), and
  (b) re-exports each backing theorem under an ``alias`` whose docstring is the registry's
      ``false_statement`` — i.e. a single browsable place a Lean developer sees the fenced forks.

Adding or renaming a backing theorem requires its exact module association.
The cheap generator deliberately does not extract Lean dependencies: its output is
part of the dependency source fingerprint. The ``sync_manifest`` staleness edge flags
an out-of-date render, and the ordinary ``nogo_substrate_integrity`` gate verifies
the associations against the candidate's fresh elaborated graph.

Usage:  ``python scripts/gen_kernel_nogos_module.py [--check]``
  (no args) writes the module; ``--check`` exits 1 (without writing) if the on-disk module differs
  from a fresh render — the staleness detector used by ``sync_manifest``.

Stdlib only (plus the in-repo ``src.core.constants``).
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
LEAN = ROOT / "lean"
LEAN_SRC = LEAN / "SKEFTHawking"
OUT = LEAN_SRC / "KernelNoGos.lean"

sys.path.insert(0, str(ROOT))
from src.core.constants import KERNEL_NOGO_BACKING_MODULES, KERNEL_NOGO_REGISTRY  # noqa: E402

_MODULE_RE = re.compile(r"SKEFTHawking(?:\.[A-Za-z_][A-Za-z0-9_']*)+")


def resolve_backing_modules(registry, associations) -> dict[str, str]:
    """Validate the explicit roster without reading or extracting the Lean graph.

    Repeated references across forks are legitimate; duplicate association rows,
    missing/extraneous names and duplicate references within a fork are not.
    The ordinary no-go substrate gate independently checks each association
    against the candidate's elaborated graph.
    """
    backing: set[str] = set()
    for key, entry in registry.items():
        names = entry.get("backing_theorems") or []
        if not names:
            raise ValueError(f"{key}: no backing theorem")
        if len(names) != len(set(names)):
            raise ValueError(f"{key}: duplicate backing theorem")
        backing.update(names)

    modules: dict[str, str] = {}
    for fq, module in associations:
        if fq in modules:
            raise ValueError(f"duplicate/conflicting backing module association: {fq}")
        if not isinstance(module, str) or not _MODULE_RE.fullmatch(module):
            raise ValueError(f"invalid backing module for {fq}: {module!r}")
        modules[fq] = module
    missing = sorted(backing - modules.keys())
    extra = sorted(modules.keys() - backing)
    if missing or extra:
        raise ValueError(f"backing module associations: missing={missing}; extra={extra}")
    return modules


def _alias_name(short: str, used: set[str]) -> str:
    """A collision-free `nogo_`-prefixed alias handle for the KernelNoGos namespace."""
    base = f"nogo_{short}"
    name = base
    i = 2
    while name in used:
        name = f"{base}_{i}"
        i += 1
    used.add(name)
    return name


def _wrap(text: str, width: int = 108, indent: str = "  ") -> list[str]:
    """Soft-wrap a docstring/comment body to keep lines readable (mathlib 100-col convention leeway)."""
    words = text.split()
    lines: list[str] = []
    cur = indent.rstrip("\n")
    for w in words:
        if cur and len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = indent + w
        else:
            cur = (cur + " " + w) if cur.strip() else (indent + w)
    if cur.strip():
        lines.append(cur)
    return lines


def render() -> str:
    # No source grep, extraction, or dependency-freshness prerequisite: the
    # generated module is itself included in the Lean source fingerprint.
    modules = resolve_backing_modules(KERNEL_NOGO_REGISTRY, KERNEL_NOGO_BACKING_MODULES)
    for module in sorted(set(modules.values())):
        if not LEAN.joinpath(*module.split('.')).with_suffix('.lean').is_file():
            raise ValueError(f"backing module source not found: {module}")
    # Collect, in registry order, each fork's resolved backing theorems.
    forks: list[dict] = []
    imports: set[str] = set()
    for key, e in KERNEL_NOGO_REGISTRY.items():
        fid = e.get("fork_id", key)
        false_statement = (e.get("false_statement") or "").strip()
        # Optional citation bound: exactly what the backing theorems do and do NOT support. Present
        # when an entry has previously been over-cited; rendered verbatim so a reader of the Lean
        # fence sees the limit at the same place they read the claim.
        scope_limit = (e.get("scope_limit") or "").strip()
        kind = e.get("nogo_kind", "?")
        backing = list(e.get("backing_theorems") or [])
        resolved: list[tuple[str, str, str]] = []  # (short, fq, module)
        for t in backing:
            mod = modules[t]
            imports.add(mod)
            resolved.append((t.split(".")[-1], t, mod))
        forks.append({
            "key": key, "fid": fid, "false_statement": false_statement, "kind": kind,
            "scope_limit": scope_limit,
            "resolved": resolved,
        })

    lines: list[str] = []
    ap = lines.append

    # --- module docstring: the human-readable "clearly avoid" index ---
    ap("/-")
    ap("# Kernel-verified NO-GO fence — the consolidated register (GENERATED)")
    ap("")
    ap("**DO NOT HAND-EDIT.** This module is regenerated by `scripts/gen_kernel_nogos_module.py`")
    ap("from `KERNEL_NOGO_REGISTRY` and `KERNEL_NOGO_BACKING_MODULES` (`src/core/constants.py`) and is kept")
    ap("fresh by the `sync_manifest` staleness edge (pre-commit + `/sync`). It gathers EVERY")
    ap("kernel-checked no-go of the project into one place so future work — and fresh-context")
    ap("workers — see the provably-false forks that must NEVER be re-derived, and so the compiler")
    ap("itself enforces their presence: if a backing refutation theorem is renamed or removed, this")
    ap("module fails to build (the fence is down → investigate before proceeding).")
    ap("")
    ap("Companion registers: the machine `KERNEL_NOGO_REGISTRY` (Python; feeds the atlas negative")
    ap("frontier + `validate.py --check nogo_substrate_integrity`) and the prose")
    ap("`docs/dev-loops/SETTLED_FORKS.md` (policy/route bans, not kernel-encodable).")
    ap("")
    ap("## The register (fork-id → FALSE statement → backing theorem[s])")
    ap("")
    for i, fk in enumerate(forks, 1):
        ap(f"{i}. `{fk['fid']}` [{fk['kind']}]")
        for wl in _wrap(fk["false_statement"] or "(no false-statement recorded)", indent="   "):
            ap(wl)
        if fk["scope_limit"]:
            for wl in _wrap("SCOPE LIMIT — " + fk["scope_limit"], indent="   "):
                ap(wl)
        if fk["resolved"]:
            ap("   backing: " + ", ".join(f"`{s}`" for s, _, _ in fk["resolved"]))
        ap("")
    ap("-/")

    # --- imports (deduped, sorted) ---
    for mod in sorted(imports):
        ap(f"import {mod}")
    ap("")
    ap("namespace SKEFTHawking.KernelNoGos")
    ap("")

    # --- per-theorem re-export aliases (the compile-time fence + reusable handles) ---
    used: set[str] = set()
    for fk in forks:
        for short, fq, _mod in fk["resolved"]:
            handle = _alias_name(short, used)
            summary = (fk["false_statement"] or "").strip()
            # keep the per-alias docstring to a single tight sentence pointing at the fork
            first = summary.split(". ")[0].strip()
            if first and not first.endswith("."):
                first += "."
            limit = (" ⚠ SCOPE-LIMITED — read the SCOPE LIMIT for this fork in the module docstring "
                     "before citing it; it supports LESS than the headline suggests."
                     if fk["scope_limit"] else "")
            ap(f"/-- NO-GO [`{fk['fid']}`] — do NOT re-derive. FALSE: {first} "
               f"Backing refutation: `{fq}`.{limit} -/")
            ap(f"alias {handle} := {fq}")
            ap("")
    ap("end SKEFTHawking.KernelNoGos")
    out = "\n".join(lines)
    if not out.endswith("\n"):
        out += "\n"
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true",
                    help="exit 1 (without writing) if the on-disk module differs from a fresh render")
    args = ap.parse_args(argv)
    try:
        fresh = render()
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    if args.check:
        current = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        if current != fresh:
            print(f"STALE: {OUT.relative_to(ROOT)} differs from a fresh render of KERNEL_NOGO_REGISTRY")
            return 1
        print(f"fresh: {OUT.relative_to(ROOT)}")
        return 0
    OUT.write_text(fresh, encoding="utf-8")
    n_forks = len(KERNEL_NOGO_REGISTRY)
    n_alias = fresh.count("\nalias ")
    print(f"wrote {OUT.relative_to(ROOT)}  ({n_forks} forks, {n_alias} backing-theorem aliases)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
