#!/usr/bin/env python3
"""Select local verification from Git changes. Use --plan to inspect any workflow."""

from __future__ import annotations

import argparse
import ast
import os
from pathlib import Path
import shlex
import subprocess
import sys
import time

from codex_continuity import ContinuityError, source_state
from lean_slots.state import Inventory, SlotError
from verification_profiles import PROFILES, SLOT_TESTS, plan as _plan, slot_fixture_modules

REPO = Path(__file__).resolve().parents[1]


def _git(*args: str) -> bytes:
    result = subprocess.run(["git", *args], cwd=REPO, capture_output=True)
    if result.returncode:
        raise ValueError(os.fsdecode(result.stderr).strip() or f"git {args[0]} failed")
    return result.stdout


def _paths(*args: str) -> set[str]:
    return {os.fsdecode(path) for path in _git(*args).split(b"\0") if path}


def _base_ref() -> str | None:
    """Choose a locally available integration ref without contacting a remote."""
    refs = _git("for-each-ref", "--format=%(refname)", "refs/heads", "refs/remotes")
    names = set(os.fsdecode(refs).splitlines())
    for name in ("refs/remotes/origin/HEAD", "refs/remotes/origin/main", "refs/heads/main",
                 "refs/remotes/origin/master", "refs/heads/master"):
        if name in names:
            return name
    return None


def _changes(since: str | None) -> tuple[list[str], str, str]:
    # Two diffs preserve a staged change even if its working-tree copy was reverted.
    diff = ("diff", "--no-renames", "--name-only", "-z")
    paths = _paths(*diff, "--") | _paths(*diff, "--cached", "--")
    paths.update(_paths("ls-files", "--others", "--exclude-standard", "-z"))
    if paths and since is None:
        return sorted(paths), "staged, unstaged and untracked changes", "HEAD"
    base = since or _base_ref()
    if base is None:
        raise ValueError("No integration ref found. Supply --since REF or --profile NAME.")
    commit = _git("rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}").decode().strip()
    ancestor = _git("merge-base", commit, "HEAD").decode().strip()
    paths.update(_paths(*diff, ancestor, "HEAD", "--"))
    return sorted(paths), f"changes since the merge base with {base}, plus local edits", ancestor


def _proof_metadata(source: bytes):
    """Compare syntax without executing constants.py. Mask only known literal values."""
    tree = ast.parse(source)
    registry = ceiling = None
    hypotheses = {}
    for node in tree.body:
        if isinstance(node, ast.AnnAssign):
            target = node.target
        elif isinstance(node, ast.Assign) and len(node.targets) == 1:
            target = node.targets[0]
        else:
            continue
        if not isinstance(target, ast.Name):
            continue
        if target.id in ("KERNEL_NOGO_REGISTRY", "HYPOTHESIS_REGISTRY"):
            seen = registry if target.id == "KERNEL_NOGO_REGISTRY" else (hypotheses or None)
            if seen is not None or not isinstance(node.value, ast.Dict):
                raise ValueError("Ambiguous proof registry")
            for item in ast.walk(node.value):
                if isinstance(item, ast.Dict):
                    keys = {k.value for k in item.keys
                            if isinstance(k, ast.Constant) and isinstance(k.value, str)}
                    if len(keys) != len(item.keys):
                        raise ValueError("Duplicate or dynamic registry key")
            values = ast.literal_eval(node.value)
            if not all(isinstance(v, dict) for v in values.values()):
                raise ValueError("Expected literal registry records")
            records = [(k, ast.dump(v)) for k, v in zip(values, node.value.values)]
            if target.id == "KERNEL_NOGO_REGISTRY":
                registry = records
            else:
                hypotheses = dict(records)
        elif target.id == "NATIVE_DECIDE_DECL_CLOSURE_CEILING":
            if ceiling is not None or not isinstance(node.value, ast.Constant):
                raise ValueError("Ambiguous trust ceiling")
            ceiling = node.value.value
            if type(ceiling) is not int or ceiling < 0:
                raise ValueError("Invalid trust ceiling")
        else:
            continue
        node.value = ast.Constant(None)
    if registry is None or ceiling is None:
        raise ValueError("Missing proof metadata")
    return ast.dump(tree), registry, ceiling, hypotheses


def _proof_constants_only(paths, base, head=None) -> str | None:
    """Appended no-gos, hypothesis records under unchanged keys and a non-increasing ceiling."""
    path = "src/core/constants.py"
    if path not in paths:
        return None
    try:
        before = _git("show", f"{base}:{path}")
        if head is None:
            # A staged scientific change can be hidden by an unstaged reversal.
            revisions = [_git("show", f"HEAD:{path}"), _git("show", f":{path}"),
                         (REPO / path).read_bytes()]
        else:
            revisions = [_git("show", f"{head}:{path}")]
        syntax, records, limit, hypotheses = _proof_metadata(before)
        initial_size, initial_limit, initial_hypotheses = len(records), limit, hypotheses
        for source in revisions:
            if source == before:
                continue
            other, newer, bound, assumed = _proof_metadata(source)
            if (other != syntax or newer[:len(records)] != records or bound > limit
                    or list(assumed) != list(hypotheses)):
                return None
            before, records, limit, hypotheses = source, newer, bound, assumed
        if hypotheses != initial_hypotheses:
            return "hypotheses"
        if len(records) > initial_size:
            return "registry"
        return "ceiling" if limit < initial_limit else None
    except (OSError, SyntaxError, TypeError, ValueError, RecursionError):
        return None


def _tree_state() -> dict:
    # This existing snapshot includes bytes of dirty/untracked files and the index.
    return source_state(REPO)


def _commit(ref: str) -> str:
    return _git("rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}").decode().strip()


def _merge_scope(since):
    base = since or _base_ref()
    if not base:
        raise ValueError("No integration ref. Fetch the target and supply --since REF.")
    head, target = _commit("HEAD"), _commit(base)
    print(f"Merge candidate {head} against {base} ({target})")
    if _git("status", "--porcelain=v1", "-z", "--untracked-files=all"):
        raise ValueError("Commit the candidate and verify a clean checkout.")
    if _git("merge-base", target, head).decode().strip() != target:
        raise ValueError("Candidate does not include the target base. Update it before verification.")
    paths = sorted(_paths("diff", "--no-renames", "--name-only", "-z", target, head, "--"))
    if not paths:
        raise ValueError("Empty candidate delta. Select the intended target with --since REF.")
    for path in paths:
        print(f"  {path!r}")
    return (base, target, head), paths


def _graph_extraction_only(paths, candidate):
    """The live PG test writes synthetic rows, independent of file-backed extractors."""
    source = "scripts/build_graph.py"
    if source not in paths or "tests/test_build_graph.py" in paths:
        return False

    def outside_extractors(commit):
        tree = ast.parse(_git("show", f"{commit}:{source}"))
        for node in tree.body:
            if isinstance(node, ast.FunctionDef) and node.name.startswith("extract_"):
                node.body = []
        return ast.dump(tree)

    try:
        return outside_extractors(candidate[1]) == outside_extractors(candidate[2])
    except (ValueError, SyntaxError):
        return False  # Missing or unreadable source retains the live test.


def _full_plan() -> list:
    from validation._config import CI_SKIP
    excluded = [arg for check in sorted(CI_SKIP) for arg in ("--check", check)]
    return [
        ("authoritative candidate build", ["uv", "run", "python", "scripts/slotctl.py", "build"]),
        ("fresh Lean dependency snapshot", ["uv", "run", "python", "scripts/extract_lean_deps.py", "--check"]),
        ("full pytest suite", ["uv", "run", "python", "-m", "pytest", "-m", "", "-q"]),
        ("validation coverage floor", ["uv", "run", "python", "scripts/validate.py",
                                      "--ci", "--no-memo", "--candidate"]),
        ("checks excluded by CI", ["uv", "run", "python", "scripts/validate.py",
                                   *excluded, "--no-memo", "--force-notebooks"]),
    ]


def _require_build_checkout() -> None:
    primary = Path(os.fsdecode(_git("rev-parse", "--path-format=absolute", "--git-common-dir")).strip()).parent
    if REPO != primary or Inventory.load().repo_root != REPO:
        raise ValueError("Authoritative Lean builds require the configured primary checkout "
                         "at the candidate commit. Use the selected managed primary or "
                         "an independently prepared standalone environment.")
    if _git("status", "--porcelain=v1", "-z", "--untracked-files=all"):
        raise ValueError("Commit the candidate before its authoritative build.")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    select = parser.add_mutually_exclusive_group()
    parser.add_argument("--since", metavar="REF", help="base for change selection or scoped merge")
    select.add_argument("--profile", choices=PROFILES, action="append", help="run a workflow by name (repeatable)")
    select.add_argument("--merge-gate", action="store_true", help="verify affected workflows on a clean candidate")
    select.add_argument("--full-gate", action="store_true", help="opt in to the full integration backstop")
    parser.add_argument("--workspace", type=Path,
                        help="read-only context for live host tests, the slots profile, merge or full gate")
    parser.add_argument("--qualify-slot-fixtures", action="store_true",
                        help="allow the scoped merge gate to run affected heavy controller test modules")
    parser.add_argument("--plan", action="store_true", help="print the commands without running them")
    args = parser.parse_args(argv)
    try:
        notices = []
        candidate = None
        if args.qualify_slot_fixtures and not args.merge_gate:
            raise ValueError("--qualify-slot-fixtures requires --merge-gate.")
        if args.workspace is not None and args.profile and args.profile != ["slots"]:
            raise ValueError("--workspace requires --merge-gate, --full-gate or --profile slots.")
        workspace = args.workspace.resolve(strict=True) if args.workspace is not None else None
        if workspace is not None and not workspace.is_dir():
            raise ValueError("--workspace must name a directory.")
        if workspace is not None:
            print(f"Read-only live workspace context: {workspace}")
        if args.since is not None and (args.profile or args.full_gate):
            raise ValueError("--since cannot narrow an explicit profile or the full backstop.")
        if args.merge_gate:
            candidate, paths = _merge_scope(args.since)
            steps, notices = _plan(paths, merge=True,
                                   proof_constants=_proof_constants_only(paths, *candidate[1:]))
            if not steps:
                raise ValueError("Explicit review required. No checks selected.")
            print("Scoped merge verification. Independent review is still required.")
            print("Missing measurements, uncovered paths or revision changes require explicit review.")
        elif args.full_gate:
            steps = _full_plan()
            print("Full integration backstop")
        elif args.profile:
            steps, notices = _plan([], args.profile)
            print("Requested workflows:", ", ".join(args.profile))
            if "slots" in args.profile and workspace is None:
                notices.append("No explicit live workspace. Missing local MCP evidence remains unmeasured. "
                               "Use --profile slots --workspace PATH on a managed host.")
        else:
            paths, basis, base = _changes(args.since)
            live_test = "tests/test_public_primary_guard.py" in paths
            if workspace is not None and not live_test:
                raise ValueError("--workspace requires live host tests, --merge-gate, --full-gate or --profile slots.")
            if live_test and workspace is None:
                print("Host tests selected. Use --workspace PATH if the live MCP config is outside this checkout.")
            print(f"Selecting from {basis} ({len(paths)} paths)")
            for path in paths:
                print(f"  {path!r}")
            if not paths:
                print("No changes detected. Choose --profile to verify a workflow explicitly.")
                return 0
            steps, notices = _plan(paths, proof_constants=_proof_constants_only(paths, base))

        if args.merge_gate or args.full_gate:
            # A toolchain change replaces the compiled files, so check them after any build.
            after = next((i for i, (_, argv) in enumerate(steps, 1) if "scripts/slotctl.py" in argv), 0)
            version_check = ["uv", "run", "python", "scripts/lean_version_check.py", "--candidate", "."]
            if workspace is not None:
                version_check += ["--workspace", str(workspace)]
            steps.insert(after, ("Lean version of the candidate and live checkouts", version_check))

        commands = {}
        for label, args_list in steps:
            command = tuple(args_list)
            controller_tests = any(arg.partition("::")[0] in SLOT_TESTS for arg in command)
            if "pytest" in command and (args.merge_gate or controller_tests and not args.full_gate):
                # Report expensive setup, call and teardown phases without changing selection.
                command += ("-p", "scripts.merge_pytest", "--durations=25", "--durations-min=0.1")
                if args.merge_gate and _graph_extraction_only(paths, candidate):
                    command += ("--deselect=tests/test_build_graph.py::TestPGWrite::",)
                    print("File-backed extractors changed. The synthetic database writer is unchanged.")
            if "scripts/validate.py" in command:
                if "--candidate" not in command:
                    command += ("--iteration",)
                command += ("--require-measured",)
            commands.setdefault(command, label)
        for command, label in commands.items():
            print(f"  {label}\n    {shlex.join(command)}")
        for notice in notices:
            print(f"  NOT CERTIFIED: {notice}")
        if args.merge_gate and slot_fixture_modules(paths):
            print("Heavy controller qualification includes complete affected modules and can take "
                  "many minutes. Execution requires --qualify-slot-fixtures.")
            if not args.plan and not args.qualify_slot_fixtures:
                raise ValueError("Review --plan, then repeat the merge gate with --qualify-slot-fixtures.")
        if not (args.merge_gate or args.full_gate):
            print("Local feedback. Use --merge-gate on the clean candidate before integration.")
        if args.plan or not commands:
            return 0
        if any("scripts/slotctl.py" in cmd and "build" in cmd for cmd in commands):
            _require_build_checkout()
        before = _tree_state()
        if candidate and (before["head"] != candidate[2] or before["changed_files"]):
            raise ValueError("Candidate changed during selection.")
        failed = []
        for command, label in commands.items():
            print(f"\nRunning {label}", flush=True)
            start = time.monotonic()
            env = os.environ.copy()
            env.pop("SKEFT_LIVE_WORKSPACE", None)
            if "pytest" in command:
                env.pop("PYTEST_ADDOPTS", None)
                if workspace is not None:
                    # Only the live MCP classification test consumes this read-only context.
                    env["SKEFT_LIVE_WORKSPACE"] = str(workspace)
            full_pytest = command[-3:] == ("-m", "", "-q")
            if "pytest" in command and (full_pytest or any(arg.startswith("tests/e2e") for arg in command)):
                env["SKEFT_REQUIRE_BROWSER"] = "1"
            result = subprocess.run(command, cwd=REPO, env=env)
            print(f"{label} — exit {result.returncode}, {time.monotonic() - start:.2f} s", flush=True)
            if result.returncode:
                failed.append(label)
                stops = {"scripts/slotctl.py", "scripts/lean_version_check.py", "scripts/verify_generated.py"}
                if args.merge_gate or stops & set(command):
                    break
        after = _tree_state()
        if candidate and _commit(candidate[0]) != candidate[1]:
            failed.append("target base changed")
        if before != after:
            files = sorted(p for p in before["changed_files"].keys() | after["changed_files"].keys()
                           if before["changed_files"].get(p) != after["changed_files"].get(p))
            print("Checkout changed during verification:", ", ".join(files) or "HEAD, index or status")
            failed.append("checkout integrity")
        if failed:
            print("Failed:", ", ".join(failed), file=sys.stderr)
            return 1
        print("Passed:", ", ".join(commands.values()))
        return 0
    except (OSError, ValueError, ContinuityError, SlotError) as exc:
        print(f"Verification unavailable: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
