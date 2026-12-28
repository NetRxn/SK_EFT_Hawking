#!/usr/bin/env python3
"""Cooperatively admit an unguarded foreground Lean build/assembly command."""

from __future__ import annotations

import argparse
import subprocess
import sys

from lean_slots.state import HeavyChildInterrupted, SlotError, heavy_lock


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
            result = subprocess.run(command, check=False)
            if result.returncode < 0:
                raise HeavyChildInterrupted("foreground command terminated by signal")
            return result.returncode
    except (SlotError, OSError) as exc:
        print(f"lean_heavy: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
