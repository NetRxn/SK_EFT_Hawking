#!/usr/bin/env python3
"""Report any live checkout, compiled file, server or process off the pinned Lean version.

A `.lean-coordinators` folder in a parent directory marks a managed workspace:

- `*-primary.json` names the primary folder and its Lean version.
- `live-checkouts.json` lists the checkouts that must be on that version, as glob patterns
  relative to the workspace: `{"checkouts": ["SK_EFT_Hawking", ".lean-coordinators/*/*"]}`.

The pin is `lean/lean-toolchain` on `origin/main`, as last fetched in the primary. The check is
read-only and never fetches. Without a managed workspace there is nothing to compare.

By default any drift fails. With `--candidate`, as in a merge gate, only that checkout can fail,
judged by its own pin. Drift elsewhere is a warning, so it cannot block unrelated work.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
PIN = "lean/lean-toolchain"
PREFIX = "leanprover/lean4:v"
STAMP = re.compile(rb"\d+\.\d+\.\d+(-[\w.-]+)?")
SERVER_PATH = re.compile(r"""(?:--lean-project-path|LEAN_PROJECT_PATH)["']?[\s,:=]+["']?([^"'\s,]+)""")
LEAN = re.compile(r"\S*/leanprover--lean4---v([^/\s]+)/bin/(?:lean|lake)(?:\s|$)")


def git(repo: Path, *args: str) -> str:
    """Git output, or nothing when the object does not exist."""
    done = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True)
    return done.stdout.strip() if done.returncode == 0 else ""


def lsof(*args: str) -> list[str]:
    """Matching lines. `lsof` exits 1 in silence when nothing matches."""
    done = subprocess.run(["lsof", "-w", "-nP", *args], capture_output=True, text=True)
    if done.returncode and done.stderr.strip():
        raise OSError(f"lsof failed: {done.stderr.strip()}")
    return done.stdout.splitlines()


def folders_of(pids: list[str]) -> dict[str, str]:
    """The working folder of each process that is still running."""
    found, pid = {}, ""
    for field in lsof("-a", "-p", ",".join(pids), "-d", "cwd", "-Fn") if pids else ():
        if field.startswith("p"):
            pid = field[1:]
        elif field.startswith("n"):
            found[pid] = field[1:]
    return found


def pin_of(root: Path) -> str:
    path = root / PIN
    return path.read_text(encoding="utf-8").strip() if path.is_file() else "no pin file"


def owner_pin(path: str) -> str:
    """The version of the checkout that contains `path`."""
    for parent in (Path(path), *Path(path).parents):
        if (parent / PIN).is_file():
            return pin_of(parent)
    return "no pin file"


def oleans(folder: Path) -> Iterator[Path]:
    def failed(error: OSError) -> None:
        # A running build replaces folders, and a stray file is not a package.
        if not isinstance(error, (FileNotFoundError, NotADirectoryError)):
            raise error

    for parent, _, names in os.walk(folder, onerror=failed):
        yield from (Path(parent, name) for name in names if name.endswith(".olean"))


def stamps(root: Path) -> Counter[str] | OSError:
    """Count the Lean versions in a checkout's own files and one file from each package."""
    try:
        return read_stamps(root)
    except OSError as exc:
        return exc


def read_stamps(root: Path) -> Counter[str]:
    lake = root / "lean/.lake"
    files = list(oleans(lake / "build/lib/lean"))
    packages = lake / "packages"
    for package in packages.iterdir() if packages.is_dir() else ():
        files += islice(oleans(package / ".lake/build/lib/lean"), 1)
    found: Counter[str] = Counter()
    for path in files:
        try:
            with path.open("rb") as handle:
                match = STAMP.search(handle.read(64))
        except FileNotFoundError:
            continue  # A running build replaces files.
        found[match.group().decode() if match else "unknown"] += 1
    return found


def stale_plugins(primaries: list[Path], installed: Path) -> list[str]:
    """Installed plugins whose files differ from the same plugin on origin/main."""
    if not installed.is_file():
        return []
    stale = set()
    try:
        for key, entries in json.loads(installed.read_text(encoding="utf-8"))["plugins"].items():
            name = key.split("@")[0]
            for repo in primaries:
                tree = git(repo, "ls-tree", "-r", f"origin/main:.claude/plugins/{name}")
                files = [line.split("\t", 1) for line in tree.splitlines()]
                for entry in entries if files else ():
                    root = Path(entry["installPath"])
                    if any(not (root / relative).is_file() or meta.split()[2]
                           != git(repo, "hash-object", "--no-filters", str(root / relative))
                           for meta, relative in files):
                        stale.add(f"plugin {key} differs from origin/main in {repo.name}")
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        stale.add(f"installed plugins could not be compared: {exc!r}")
    return sorted(stale)


def inspect(workspace: Path, candidate: Path | None, installed: Path) -> tuple[str, list[str], list[str]]:
    registry = workspace / ".lean-coordinators"
    failures: list[str] = []
    warnings: list[str] = []
    # Outside a gate all drift fails. In a gate only the candidate's own drift does.
    elsewhere = warnings if candidate else failures

    selections = {path.name: json.loads(path.read_text(encoding="utf-8"))
                  for path in sorted(registry.glob("*-primary.json"))}
    folders = sorted({registry / value["coordinator"] for value in selections.values()})
    primaries = [path.parent for folder in folders for path in sorted(folder.glob("*/.git"))]
    pins = {str(repo.relative_to(workspace)): git(repo, "show", f"origin/main:{PIN}") for repo in primaries}
    pins |= {name: value["toolchain"] for name, value in selections.items()}
    if not primaries or not all(value.startswith(PREFIX) for value in pins.values()):
        raise ValueError(f"no usable primary and pin in {registry}: {pins}")
    want = next(iter(pins.values()))
    if len(set(pins.values())) != 1:
        elsewhere.append(f"the pins disagree: {pins}")
    allowed = {want} | ({pin_of(candidate)} if candidate else set())

    live: dict[Path, None] = {candidate: None} if candidate else {}
    for pattern in json.loads((registry / "live-checkouts.json").read_text(encoding="utf-8"))["checkouts"]:
        matches = [path.resolve() for path in sorted(workspace.glob(pattern))
                   if (path / PIN).is_file() or (path / ".git").exists()]
        if not matches:
            elsewhere.append(f"live-checkouts.json: {pattern} matches no checkout")
        live |= dict.fromkeys(matches)
    with ThreadPoolExecutor(4) as pool:
        counts = dict(zip(live, pool.map(stamps, live)))
    for root, found in counts.items():
        name = root.relative_to(workspace) if root.is_relative_to(workspace) else root
        report, expected = (failures, pin_of(root)) if root == candidate else (elsewhere, want)
        if isinstance(found, OSError):
            report.append(f"checkout {name} could not be checked: {found}")
            continue
        if pin_of(root) != want and root == candidate:
            warnings.append(f"the candidate pins {pin_of(root)}, and origin/main has {want}")
        if pin_of(root) != expected or not expected.startswith(PREFIX):
            report.append(f"checkout {name} pins {pin_of(root)}")
        for version, count in sorted(found.items()):
            if PREFIX + version != expected:
                report.append(f"checkout {name} has {count} files compiled by Lean {version}")
        if not found:
            elsewhere.append(f"checkout {name} has no compiled files")
        fetched = git(root, "show", f"origin/main:{PIN}") if (root / ".git").exists() else ""
        if fetched and fetched != want:
            elsewhere.append(f"checkout {name} has fetched an origin/main on {fetched}, "
                             f"but the primary has {want}. Fetch in the one that is behind")

    for config in (workspace / ".mcp.json", workspace / ".codex/config.toml"):
        for path in SERVER_PATH.findall(config.read_text(encoding="utf-8") if config.is_file() else ""):
            if owner_pin(path) not in allowed:
                elsewhere.append(f"{config.relative_to(workspace)} starts a server on {owner_pin(path)}")

    checked = 0
    try:
        checked = inspect_processes(workspace, primaries, allowed, elsewhere)
    except (OSError, subprocess.SubprocessError) as exc:
        elsewhere.append(f"processes and ports could not be checked: {exc}")
    files = sum(found.total() for found in counts.values() if isinstance(found, Counter))
    summary = (f"Lean {want.removeprefix(PREFIX)}: {len(live)} live checkouts, "
               f"{files} compiled files, {checked} processes and ports checked")
    return summary, failures, warnings + stale_plugins(primaries, installed)


def inspect_processes(workspace: Path, primaries: list[Path], allowed: set[str], report: list[str]) -> int:
    """Report Lean processes, servers and slot ports off the allowed versions. Returns how many it saw."""
    checked = 0
    lean: dict[str, tuple[str, str]] = {}
    table = subprocess.run(["ps", "-axww", "-o", "pid=,command="], capture_output=True, text=True, check=True)
    for line in table.stdout.splitlines():
        pid, _, command = line.strip().partition(" ")
        # Match what is running, not a shell whose arguments mention it.
        if match := LEAN.match(command.strip()):
            lean[pid] = (match[1], command)
        elif "lean-lsp-mcp" in [Path(word).name for word in command.split()[:2]]:
            server = SERVER_PATH.search(command)
            if server and Path(server[1]).is_relative_to(workspace):
                checked += 1
                if owner_pin(server[1]) not in allowed:
                    report.append(f"server process {pid} serves a checkout on {owner_pin(server[1])}")
    folder = folders_of([pid for pid, (_, command) in lean.items() if str(workspace) not in command])
    for pid, (version, command) in lean.items():
        if str(workspace) in command or Path(folder.get(pid, "/")).is_relative_to(workspace):
            checked += 1
            if PREFIX + version not in allowed:
                report.append(f"process {pid} runs Lean {version}")
    ports = {slot["proxy_port"] for repo in primaries for path in repo.glob("config/lean-slots.*.json")
             for slot in json.loads(path.read_text(encoding="utf-8"))["slots"].values()}
    for port in sorted(ports):
        for pid, cwd in folders_of(lsof(f"-tiTCP:{port}", "-sTCP:LISTEN")).items():
            checked += 1
            if owner_pin(cwd) not in allowed:
                report.append(f"port {port} is served by process {pid} from {cwd} on {owner_pin(cwd)}")
    return checked


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--workspace", type=Path, help="default: the managed workspace above this script")
    parser.add_argument("--candidate", type=Path,
                        help="for a merge gate: the only checkout that can fail, judged by its own pin")
    parser.add_argument("--quiet", action="store_true", help="print only failures and warnings")
    parser.add_argument("--installed-plugins", type=Path, help=argparse.SUPPRESS,
                        default=Path.home() / ".claude/plugins/installed_plugins.json")
    args = parser.parse_args(argv)
    workspace = args.workspace or next(
        (path for path in REPO_ROOT.parents if (path / ".lean-coordinators").exists()), None)
    if workspace is None:
        if not args.quiet:
            print("Lean version check: no managed workspace, nothing to compare")
        return 0
    try:
        summary, failures, warnings = inspect(
            workspace.resolve(), args.candidate and args.candidate.resolve(), args.installed_plugins)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError) as exc:
        print(f"Lean version check could not run: {exc}")
        return 2
    if failures or not args.quiet:
        print(summary)
    for failure in failures:
        print(f"FAIL {failure}")
    for warning in warnings:
        print(f"WARN {warning}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
