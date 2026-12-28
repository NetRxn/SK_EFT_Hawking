#!/usr/bin/env python3
"""Admit a known foreground Lean command cooperatively.

Every unfinished descendant must stay in the original process group or the
foreground command must wait for other groups/sessions to stop before exit.
This checks the original group, not the process tree or whole host.
"""

from __future__ import annotations

import argparse
import sys

from lean_slots.state import SlotError, heavy_lock, run_heavy


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args(argv)
    command = args.command
    if command and command[0] == "--":
        command = command[1:]
    if not command:
        parser.error("a foreground command is required after --")
    try:
        with heavy_lock():
            result = run_heavy(command)
            return result.returncode
    except (SlotError, OSError) as exc:
        print(f"lean_heavy: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
