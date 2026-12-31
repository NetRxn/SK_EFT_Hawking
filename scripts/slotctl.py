#!/usr/bin/env python3
"""Repository entry point for the ADR-008 Lean slot controller."""
from __future__ import annotations

import json
import os
import sys
from pathlib import Path


def _project_python() -> bool:
    """Reject a foreign interpreter before importing controller code."""
    root = Path(__file__).resolve().parents[1]
    pin = root / ".python-version"
    managed = any(os.path.lexists(p / ".lean-coordinators") for p in root.parents)
    env = root / ".venv"
    if sys.version_info < (3, 14):
        return False
    if managed and (
        not (env / "pyvenv.cfg").is_file() or env.resolve() != env
        or Path(sys.prefix).resolve() != env or pin.is_symlink()
    ):
        return False
    if not managed and not pin.exists():
        return True
    try:
        return pin.read_text().strip() == f"{sys.version_info.major}.{sys.version_info.minor}"
    except (OSError, ValueError):
        return False


if not _project_python():
    raise SystemExit(
        "slotctl requires the project Python version. From the assigned primary use "
        ".venv/bin/python scripts/slotctl.py with the same arguments."
    )

from lean_slots.cli import main, parser  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[1]
INSPECT = {"status", "doctor", "dispatch-check"}


def require_primary() -> None:
    """In a managed workspace, run slot commands only from the selected primary.

    A `.lean-coordinators` directory in a parent folder marks a managed workspace, and its
    `public-primary.json` names the one primary and its Lean version. Sibling checkouts share
    fixed ports with that primary, so free ports do not show that a checkout may serve slots.
    Authoritative `build` follows the same selected-primary rule as other mutations.
    """
    registry = next(
        (p / ".lean-coordinators" for p in REPO_ROOT.parents
         if os.path.lexists(p / ".lean-coordinators")),
        None,
    )
    if registry is None:
        return  # A standalone checkout keeps the ordinary ADR-008 workflow.
    args = parser().parse_args()
    if args.command in INSPECT or (
        args.command == "supervisor" and args.action in {"status", "stop"}
    ):
        return  # Inspection and orderly shutdown stay available everywhere.

    marker = registry / "public-primary.json"
    selection = json.loads(marker.read_text(encoding="utf-8"))
    name, pin = selection["coordinator"], selection["toolchain"]
    if not isinstance(name, str) or name in {"", ".", ".."} or Path(name).name != name:
        raise ValueError(f"invalid coordinator name in {marker}")
    actual = (REPO_ROOT / "lean/lean-toolchain").read_text(encoding="utf-8").strip()
    if actual != pin:
        raise ValueError(f"{REPO_ROOT} is on {actual}, but {marker} selects {pin}")
    inventory = REPO_ROOT / "config/lean-slots.public.json"
    for value in (args.inventory, os.environ.get("LEAN_SLOT_CONFIG")):
        if value and Path(value).expanduser().resolve() != inventory:
            raise ValueError(f"inventory {value} does not belong to {REPO_ROOT}")
    # A shell prepared by `session env` for the primary must not direct a build elsewhere
    # into the primary's epochs.
    state = os.environ.get("LEAN_SLOT_STATE_DIR")
    if state and Path(state).expanduser().resolve() != (REPO_ROOT.parent / ".lean-slots").resolve():
        raise ValueError(f"state directory {state} does not belong to {REPO_ROOT}")
    primary = registry / name / "SK_EFT_Hawking"
    if REPO_ROOT != primary.resolve():
        raise ValueError(f"refusing {args.command} from {REPO_ROOT}; use {primary}")


if __name__ == "__main__":
    try:
        require_primary()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise SystemExit(f"slotctl: primary check failed: {exc}") from None
    raise SystemExit(main())
