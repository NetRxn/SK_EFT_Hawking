#!/usr/bin/env python3
"""Check tracked counts, proof atlas, and Lean graph against their generators."""

from __future__ import annotations

import argparse
from datetime import datetime
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory, mkdtemp

import atlas_heatmap
import atlas_view
import extract_lean_deps
if __package__:
    from . import lean_dep_store as store
else:
    import lean_dep_store as store
import update_counts
from lean_slots.state import HeavyChildInterrupted, heavy_lock, run_heavy
from validation.checks.freshness import _mapping_row_drift


def _require_fresh_snapshot() -> None:
    if extract_lean_deps._needs_refresh():
        raise ValueError(
            "lean/lean_deps.json or its source hash is stale or missing. "
            "Supply a fresh candidate snapshot before checking generated artifacts."
        )


def _validate_rows(rows) -> list[dict]:
    if not isinstance(rows, list) or not rows or any(
        not isinstance(row, dict) or not all(
            isinstance(row.get(key), str) and row[key] for key in ("name", "module", "kind")
        )
        for row in rows
    ):
        raise ValueError("Lean dependency extraction must contain named declaration records.")
    return rows


def _compare(path: Path, expected: bytes) -> None:
    if path.read_bytes() != expected:
        raise ValueError(f"{path.name} differs from the canonical generator output.")


def _check_counts(deps: list[dict]) -> None:
    counts_on_disk = update_counts.OUTPUT_JSON.read_bytes()
    recorded = json.loads(counts_on_disk)
    generated = recorded.get("generated") if isinstance(recorded, dict) else None
    if not isinstance(generated, str):
        raise ValueError("counts.json is missing its generation timestamp.")
    datetime.fromisoformat(generated)

    # The collector imports the repository's test modules. Run only with a fresh snapshot.
    _require_fresh_snapshot()
    cases = update_counts.collect_pytest_cases()
    _require_fresh_snapshot()
    counts = {
        "generated": generated,
        "lean_deps_source": update_counts.LEAN_DEPS.relative_to(update_counts.PROJECT_ROOT).as_posix(),
        "lean": update_counts.count_lean(update_counts.LEAN_DEPS, preloaded=deps),
        "python": update_counts.count_python(cases),
        "aristotle": update_counts.count_aristotle(),
    }
    encoded = (json.dumps(counts, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    if counts_on_disk != encoded:
        raise ValueError("counts.json differs from the canonical generator output.")

    # generate_tex has a single writer API. Its output goes to a scratch file.
    with TemporaryDirectory(prefix="skeft-counts-parity-") as scratch:
        rendered = Path(scratch) / "counts.tex"
        update_counts.generate_tex(counts, rendered, deps=deps, cases_by_module=cases)
        _compare(update_counts.OUTPUT_TEX, rendered.read_bytes())

    # Preserve the hand-written row check from counts_fresh without its auto-repair.
    for detail in _mapping_row_drift():
        if not detail.passed or not detail.measured:
            raise ValueError(f"{detail.name}: {detail.message}")


def _check_atlas(deps: list[dict]) -> None:
    atlas = atlas_view.build_atlas(deps)
    _compare(atlas_view.ATLAS_VIEW_PATH, json.dumps(atlas, indent=2).encode("utf-8"))
    _compare(atlas_heatmap.HEATMAP_PATH, atlas_heatmap.render(atlas).encode("utf-8"))


_ABSENT = object()


def _row_differences(stored: list[dict], fresh: list[dict], limit: int = 10) -> str:
    """Name the differing declarations and fields, never their contents."""
    old, new = ({row["name"]: row for row in rows} for rows in (stored, fresh))
    found = []
    for name in sorted(old.keys() | new.keys()):
        if name not in new:
            found.append(f"{name} (no longer extracted)")
        elif name not in old:
            found.append(f"{name} (not stored)")
        elif old[name] != new[name]:
            fields = [key for key in sorted(old[name].keys() | new[name].keys())
                      if old[name].get(key, _ABSENT) != new[name].get(key, _ABSENT)]
            found.append(f"{name} ({', '.join(fields)})")
    if not found:
        return "The records match but their order or repetition differs."
    more = f"; and {len(found) - limit} more" if len(found) > limit else ""
    shown = "; ".join(item if len(item) <= 300 else item[:300] + "…" for item in found[:limit])
    return f"{len(found)} declarations differ: {shown}{more}"


def _check_graph() -> None:
    root = extract_lean_deps.LEAN_ROOT
    entry = Path("SKEFTHawking/ExtractDeps.lean")
    compiled = root / ".lake/build/lib/lean" / entry.with_suffix(".olean")
    if not compiled.is_file():
        raise ValueError("Missing compiled ExtractDeps.lean. Run the candidate controller build first.")

    # As in the extractor's cold-cache test, obtain the candidate's Lean search
    # path with Lake and then run in scratch so no persisted extraction cache is reused.
    with heavy_lock():
        directory = Path(mkdtemp(prefix="skeft-graph-parity-"))
        preserve = False
        try:
            (directory / entry.parent).mkdir()
            for path in (entry, Path("lean-toolchain"), Path("lake-manifest.json"), Path("lakefile.toml")):
                shutil.copyfile(root / path, directory / path)
            result = run_heavy(
                ["lake", "env", sys.executable, "-c",
                 "import os, sys; os.chdir(sys.argv[1]); os.execvp('lean', ['lean', '--run', sys.argv[2]])",
                 str(directory), str(entry)],
                cwd=root, capture_output=True, timeout=1800,
            )
        except (HeavyChildInterrupted, KeyboardInterrupt, SystemExit):
            # A surviving original-group process may still use the scratch
            # directory. Keep it for the same explicit recovery audit.
            preserve = True
            raise
        finally:
            if not preserve:
                shutil.rmtree(directory)
    if result.returncode:
        error = (result.stderr.strip() or result.stdout.strip())[:500]
        raise ValueError(f"Lean dependency extraction failed ({result.returncode}): {error}")

    # The extractor can emit compile warnings before its compact JSON array.
    start = result.stdout.find("[{")
    rows = _validate_rows(json.loads(result.stdout[start:] if start >= 0 else result.stdout))
    stored = store.canonical_bytes(extract_lean_deps.JSON_PATH)
    if stored != store.serialize_deps(rows).encode("ascii"):
        raise ValueError("lean_deps.json differs from the canonical generator output. "
                         + _row_differences(_validate_rows(json.loads(stored)), rows))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counts", action="store_true", help="check counts.json and counts.tex")
    parser.add_argument("--atlas", action="store_true", help="check atlas_view.json and ATLAS_HEATMAP.md")
    parser.add_argument("--graph", action="store_true",
                        help="compare with a fresh extraction from a controller-built candidate")
    args = parser.parse_args(argv)
    if not (args.counts or args.atlas or args.graph):
        parser.error("select at least one of --counts, --atlas, or --graph")

    try:
        _require_fresh_snapshot()
        if args.graph:
            _check_graph()
            print("Lean dependency graph matches.")
        if args.counts or args.atlas:
            deps = _validate_rows(store.read(extract_lean_deps.JSON_PATH))
        if args.counts:
            _check_counts(deps)
            print("Counts JSON and TeX match.")
        if args.atlas:
            _check_atlas(deps)
            print("Proof atlas JSON and heatmap match.")
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
        print(f"Generated artifact verification failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
