"""Give index-scoped paper feedback without running the submission suite."""

from __future__ import annotations

import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

from validation._tex import _EM_DASH_RE, _strip_tex_comments, abstract_plain_text, declared_abstract_ceiling

_HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,\d+)? @@")


def git(*args: str, allow_absent: bool = False) -> bytes:
    proc = subprocess.run(["git", *args], capture_output=True)
    if allow_absent and proc.returncode == 128:
        # Optional HEAD/index lookups: the file need not exist in both trees.
        return b""
    proc.check_returncode()
    return proc.stdout


def blob(tree: str, path: PurePosixPath) -> str:
    return git("show", f"{tree}:{path}", allow_absent=True).decode("utf-8", errors="replace")


def added_lines(path: PurePosixPath):
    patch = git("diff", "--cached", "--no-renames", "--no-ext-diff", "--no-textconv",
                "--no-color", "--text", "-U0", "--", f":(literal){path}")
    number = None
    for line in patch.decode("utf-8", errors="replace").split("\n"):
        if match := _HUNK.match(line):
            number = int(match[1])
        elif number is not None and line.startswith("+"):
            yield number, line[1:]
            number += 1
        elif number is not None and line.startswith(" "):
            number += 1


def ceiling_at(tree: str, draft: PurePosixPath):
    path = draft.with_name("bundle_metadata.json")
    raw = blob(tree, path)
    if not raw:
        return None
    return declared_abstract_ceiling(json.loads(raw))


def warn(message: str) -> None:
    print(f"WARNING paper pre-commit: {message}", file=sys.stderr, flush=True)


def check_abstract(draft: PurePosixPath) -> None:
    try:
        new = abstract_plain_text(blob("", draft))
        spec = ceiling_at("", draft)
        old = abstract_plain_text(blob("HEAD", draft))
        try:
            old_spec = ceiling_at("HEAD", draft)
        except (ValueError, TypeError, AttributeError):
            old_spec = None  # An invalid prior declaration must not hide a correction.
        if spec == old_spec and new == old:
            return
        if spec is None:
            if old_spec is not None:
                warn(f"{draft}: abstract ceiling removed; length is unmeasured.")
            return
        spec, unit, limit = spec
    except (ValueError, TypeError, AttributeError, KeyError) as exc:
        warn(f"{draft}: abstract ceiling unmeasured ({exc}).")
        return
    if new is None:
        warn(f"{draft}: declared abstract ceiling, but no inline abstract could be measured.")
        return
    count = len(new.split()) if unit == "words" else len(new)
    if count > limit:
        source = "" if spec.get("source_verified") else "; venue ceiling unverified"
        warn(f"{draft}: abstract proxy {count} {unit} exceeds declared ceiling {limit}{source}.")


def check_figures(paths: list[str]) -> int:
    # Plotly uses working-tree Python. Only use it as the staged source estimate
    # when the registry and project modules agree with the index.
    inputs = ("scripts/review_figures.py", "src/")
    if (git("diff", "--name-only", "-z", "--", *inputs)
            or git("ls-files", "--others", "--exclude-standard", "-z", "--", *inputs)):
        warn("figure text size unmeasured: figure sources have unstaged changes.")
        return 0

    # Force this checkout to win over another checkout's editable environment.
    sys.path.insert(0, os.fspath(Path(__file__).resolve().parent.parent))
    from validation.checks.bundles_readiness import BUNDLE_FIGURE_TEXT_FLOOR_PT
    from review_figures import FIGURE_REGISTRY
    from src.core import visualizations

    specs = {spec.name: spec.function for spec in FIGURE_REGISTRY}
    for name in paths:
        path = PurePosixPath(name)
        registered = path.suffix.lower() == ".png" and path.stem.startswith(
            f"{path.parts[1].lower()}_")
        function = specs.get(path.stem) if registered else None
        if function is None:
            warn(f"{path}: no registered Plotly source; printed text size unmeasured.")
            continue
        try:
            pt = visualizations.bundle_figure_typeset_pt(getattr(visualizations, function)())
        except Exception as exc:
            warn(f"{path}: figure text size unmeasured ({type(exc).__name__}: {exc}).")
            continue
        if pt < BUNDLE_FIGURE_TEXT_FLOOR_PT:
            warn(f"{path}: working-tree Plotly source estimates {pt:.2f} pt at full width "
                 f"(< {BUNDLE_FIGURE_TEXT_FLOOR_PT:g} pt); check staged artwork and placement.")
    return 0


def main() -> int:
    staged = git("diff", "--cached", "--no-renames", "--name-status", "-z",
                 "--diff-filter=AMTD", "--", "papers/")
    # With rename detection off, each NUL-delimited record is one status and one path.
    fields = staged.split(b"\0")[:-1]
    statuses = {PurePosixPath(os.fsdecode(path)): status
                for status, path in zip(fields[::2], fields[1::2])}
    blocked = False
    drafts = set()
    figures = []
    for path, status in statuses.items():
        if status != b"D" and path.suffix == ".tex" and path.name != "bundle_counts.tex":
            for number, line in added_lines(path):
                if _EM_DASH_RE.search(_strip_tex_comments(line)):
                    print(f"ERROR paper pre-commit: {path}:{number}: em dash on a staged line; "
                          "rewrite the punctuation in context.", file=sys.stderr)
                    blocked = True
        if path.name in {"paper_draft.tex", "bundle_metadata.json"}:
            drafts.add(path.with_name("paper_draft.tex"))
        if status != b"D" and "figures" in path.parts[2:-1] and path.suffix.lower() in {
            ".png", ".pdf", ".svg", ".jpg", ".jpeg", ".eps",
        }:
            figures.append(path.as_posix())
    for draft in sorted(drafts):
        if statuses.get(draft) != b"D":
            check_abstract(draft)
    if figures:
        try:
            subprocess.run([sys.executable, __file__, "--figures", *figures],
                           check=True, timeout=8)
        except (OSError, subprocess.SubprocessError):
            warn("figure preflight incomplete; run the existing bundle figure validator.")
    return int(blocked)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--figures"]:
        sys.exit(check_figures(sys.argv[2:]))
    try:
        result = main()
        sys.exit(10 if result and sys.argv[1:] == ["--hook"] else result)
    except (OSError, subprocess.SubprocessError) as exc:
        warn(f"index inspection incomplete ({exc}).")
        sys.exit(2)
