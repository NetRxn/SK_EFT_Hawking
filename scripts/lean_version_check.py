#!/usr/bin/env python3
"""Report any live checkout, compiled file, server or process off the pinned Lean version.

A `.lean-coordinators` folder in a parent directory marks a managed workspace:

- `*-primary.json` names the primary folder and its Lean version.
- `live-checkouts.json` lists the checkouts that must be on that version, as glob patterns
  relative to the workspace: `{"checkouts": ["SK_EFT_Hawking", ".lean-coordinators/*/*"]}`.

The pin is `lean/lean-toolchain` on `origin/main`, as last fetched in the primary. The check is
read-only and never fetches. Without a managed workspace there is nothing to compare.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
PIN = "lean/lean-toolchain"
PREFIX = "leanprover/lean4:v"
STAMP = re.compile(rb"\d+\.\d+\.\d+(-rc\d+)?")
SERVER_PATH = re.compile(r'--lean-project-path"?[\s,]+"?([^"\s]+)')


def run(*command: str) -> str:
    """Output of a query whose failure means 'nothing found' (git show, lsof)."""
    done = subprocess.run(command, capture_output=True, text=True)
    return done.stdout.strip() if done.returncode == 0 else ""


def pin_of(root: Path) -> str:
    path = root / PIN
    return path.read_text(encoding="utf-8").strip() if path.is_file() else "no pin file"


def owner_pin(path: str) -> str:
    """The version of the checkout that contains `path`."""
    for parent in (Path(path), *Path(path).parents):
        if (parent / PIN).is_file():
            return pin_of(parent)
    return "no pin file"


def stamps(root: Path) -> Counter[str]:
    """Count the Lean versions stamped in a checkout's own files and its packages' top files."""
    lake = root / "lean/.lake"
    files = [Path(folder, name)
             for folder, _, names in os.walk(lake / "build/lib/lean")
             for name in names if name.endswith(".olean")]
    files += lake.glob("packages/*/.lake/build/lib/lean/*.olean")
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
    for key, entries in json.loads(installed.read_text(encoding="utf-8"))["plugins"].items():
        name = key.split("@")[0]
        for repo in primaries:
            tree = run("git", "-C", str(repo), "ls-tree", "-r", f"origin/main:.claude/plugins/{name}")
            for entry in entries if tree else ():
                root = Path(entry["installPath"])
                for line in tree.splitlines():
                    meta, relative = line.split("\t", 1)
                    path = root / relative
                    if not path.is_file() or run("git", "hash-object", "--no-filters", str(path)) != meta.split()[2]:
                        stale.add(f"plugin {key} differs from origin/main in {repo.name}")
                        break
    return sorted(stale)


def inspect(workspace: Path, candidate: Path | None, installed: Path) -> tuple[str, list[str], list[str]]:
    registry = workspace / ".lean-coordinators"
    problems: list[str] = []
    selections = {path.name: json.loads(path.read_text(encoding="utf-8"))
                  for path in sorted(registry.glob("*-primary.json"))}
    if not selections:
        raise ValueError(f"no *-primary.json in {registry}")
    folders = sorted({registry / value["coordinator"] for value in selections.values()})
    primaries = [path.parent for folder in folders for path in sorted(folder.glob("*/.git"))]
    pins = {str(repo.relative_to(workspace)): run("git", "-C", str(repo), "show", f"origin/main:{PIN}")
            for repo in primaries}
    pins |= {name: value["toolchain"] for name, value in selections.items()}
    if not primaries or len(set(pins.values())) != 1 or not next(iter(pins.values())).startswith(PREFIX):
        raise ValueError(f"the pins disagree or are missing: {pins}")
    want = next(iter(pins.values()))
    # A candidate that changes the toolchain is judged by its own pin until it lands.
    allowed = {want} | ({pin_of(candidate)} if candidate else set())

    live: dict[Path, None] = {}
    for pattern in json.loads((registry / "live-checkouts.json").read_text(encoding="utf-8"))["checkouts"]:
        matches = [path for path in sorted(workspace.glob(pattern)) if (path / PIN).is_file()]
        if not matches:
            problems.append(f"live-checkouts.json: {pattern} matches no Lean checkout")
        live |= dict.fromkeys(matches)
    with ThreadPoolExecutor(4) as pool:
        counts = dict(zip(live, pool.map(stamps, live)))
    for root, found in counts.items():
        name = root.relative_to(workspace)
        expected = pin_of(root) if candidate and root.resolve() == candidate else want
        if pin_of(root) != expected:
            problems.append(f"checkout {name} pins {pin_of(root)}")
        if not found:
            problems.append(f"checkout {name} has no compiled files")
        for version, count in sorted(found.items()):
            if PREFIX + version != expected:
                problems.append(f"checkout {name} has {count} files compiled by Lean {version}")

    for config in (workspace / ".mcp.json", workspace / ".codex/config.toml"):
        for path in SERVER_PATH.findall(config.read_text(encoding="utf-8") if config.is_file() else ""):
            if owner_pin(path) not in allowed:
                problems.append(f"{config.relative_to(workspace)} starts a server on {owner_pin(path)}")

    checked = 0
    table = subprocess.run(["ps", "-axww", "-o", "pid=,command="], capture_output=True, text=True, check=True)
    for line in table.stdout.splitlines():
        pid, _, command = line.strip().partition(" ")
        if str(workspace) not in command:
            continue
        lean = re.search(r"/leanprover--lean4---v([^/]+)/bin/(?:lean|lake)\b", command)
        server = SERVER_PATH.search(command) if "lean-lsp-mcp" in command else None
        checked += bool(lean or server)
        if lean and PREFIX + lean[1] not in allowed:
            problems.append(f"process {pid} runs Lean {lean[1]}")
        if server and owner_pin(server[1]) not in allowed:
            problems.append(f"server process {pid} serves a checkout on {owner_pin(server[1])}")
    ports = {slot["proxy_port"] for repo in primaries for path in repo.glob("config/lean-slots.*.json")
             for slot in json.loads(path.read_text(encoding="utf-8"))["slots"].values()}
    for port in sorted(ports):
        for pid in run("lsof", "-nP", f"-tiTCP:{port}", "-sTCP:LISTEN").split():
            checked += 1
            fields = run("lsof", "-a", "-p", pid, "-d", "cwd", "-Fn").splitlines()
            cwd = next((field[1:] for field in fields if field.startswith("n")), "/")
            if owner_pin(cwd) not in allowed:
                problems.append(f"port {port} is served from {cwd} on {owner_pin(cwd)}")
    summary = (f"Lean {want.removeprefix(PREFIX)}: {len(live)} live checkouts, "
               f"{sum(map(Counter.total, counts.values()))} compiled files, "
               f"{checked} processes and ports checked")
    return summary, problems, stale_plugins(primaries, installed)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--workspace", type=Path, help="default: the managed workspace above this script")
    parser.add_argument("--candidate", type=Path, help="checkout judged by its own pin, for a merge gate")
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
        summary, problems, warnings = inspect(
            workspace.resolve(), args.candidate and args.candidate.resolve(), args.installed_plugins)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError) as exc:
        print(f"Lean version check could not run: {exc}")
        return 2
    if problems or not args.quiet:
        print(summary)
    for problem in problems:
        print(f"FAIL {problem}")
    for warning in warnings:
        print(f"WARN {warning}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
