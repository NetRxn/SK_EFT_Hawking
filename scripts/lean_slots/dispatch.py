"""Read-only ADR-008 packet validation and the checked Codex CLI dispatch."""

from __future__ import annotations

import json
import os
import re
import subprocess
from pathlib import Path
from typing import Any

from .controller import Controller, _git
from .state import Inventory, SlotError
from .supervisor import Supervisor

_PACKET_FIELDS = {
    "schema_version",
    "slot",
    "repo_role",
    "client",
    "primary",
    "worktree",
    "base_ref",
    "base_sha",
    "endpoint",
    "epoch",
    "toolchain",
    "prepared_at",
}


def _mismatch(field: str) -> SlotError:
    return SlotError(
        f"stale or mismatched dispatch packet: {field}; reconcile with the lead"
    )


def _unique_fields(items: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for name, value in items:
        if name in obj:
            raise SlotError("invalid dispatch packet: duplicate field")
        obj[name] = value
    return obj


def load_packet(path: Path) -> dict[str, Any]:
    packet = json.loads(
        path.read_text(encoding="utf-8"), object_pairs_hook=_unique_fields
    )
    if not isinstance(packet, dict) or set(packet) != _PACKET_FIELDS:
        raise SlotError("invalid dispatch packet: required fields must match schema 1")
    if type(packet["schema_version"]) is not int or packet["schema_version"] != 1:
        raise SlotError("invalid dispatch packet schema version")
    if type(packet["slot"]) is not int or packet["slot"] not in (1, 2, 3):
        raise SlotError("invalid dispatch packet slot")
    if any(
        not isinstance(packet[field], str) or not packet[field]
        for field in _PACKET_FIELDS - {"schema_version", "slot"}
    ):
        raise SlotError("invalid dispatch packet: expected nonempty string fields")
    if not re.fullmatch(r"[0-9a-f]{40}", packet["base_sha"]):
        raise SlotError("invalid dispatch packet: base_sha must be a full Git SHA")
    if not re.fullmatch(r"[0-9a-f]{64}", packet["epoch"]):
        raise SlotError("invalid dispatch packet: epoch must be a full SHA-256")
    return packet


def validate_packet(
    inventory: Inventory, packet: dict[str, Any], *, require_owner: bool = False
) -> None:
    """Check the presented packet, never repair or mint a replacement lease."""
    if (
        inventory.repo_role != "public"
        or inventory.client_auth_mode != "trusted-local"
        or packet["repo_role"] != "public"
        or packet["client"] != "codex"
    ):
        raise SlotError("checked dispatch requires a public trusted-local Codex lease")
    primary = inventory.repo_root
    if Path.cwd().resolve() != primary or packet["primary"] != str(primary):
        raise _mismatch("assigned primary")
    slot = packet["slot"]
    worktree = inventory.worktree(slot)
    lease = inventory.lease(slot, required=False)
    if lease is None or lease.get("state") != "ACTIVE":
        raise _mismatch("ACTIVE lease")
    expected = {
        "slot": slot,
        "repo_role": inventory.repo_role,
        "client": "codex",
        "client_auth": inventory.client_auth_mode,
        "worktree": str(worktree),
        "base_ref": packet["base_ref"],
        "base_sha": packet["base_sha"],
        "endpoint": inventory.slot(slot)["endpoint_name"],
        "prepared_at": packet["prepared_at"],
        "prepared_epoch": packet["epoch"],
    }
    for field, value in expected.items():
        if type(lease.get(field)) is not type(value) or lease[field] != value:
            raise _mismatch(field)
    for field in ("worktree", "endpoint"):
        if packet[field] != expected[field]:
            raise _mismatch(field)
    controller = Controller(inventory, create_state=False)
    if require_owner:
        controller._lease_for_command(slot, states={"ACTIVE"})
    if controller._primary_sha(lease["base_ref"]) != packet["base_sha"]:
        raise _mismatch("current base ref")
    if _git(worktree, "rev-parse", "--show-toplevel") != str(worktree):
        raise _mismatch("worktree Git root")
    if (
        _git(worktree, "symbolic-ref", "--short", "HEAD")
        != inventory.slot(slot)["branch"]
    ):
        raise _mismatch("worktree branch")
    if _git(worktree, "rev-parse", "HEAD") != packet["base_sha"]:
        raise _mismatch("worktree HEAD")
    toolchain = Path(inventory.raw["build"]["cwd"]) / "lean-toolchain"
    tracked = _git(primary, "show", f"{packet['base_sha']}:{toolchain.as_posix()}")
    if (worktree / toolchain).read_text(encoding="utf-8").strip() != packet[
        "toolchain"
    ] or (tracked != packet["toolchain"]):
        raise _mismatch("toolchain")
    if (
        controller._matching_epoch(packet["base_sha"]).get("epoch_id")
        != packet["epoch"]
    ):
        raise _mismatch("published build epoch")
    if require_owner:
        Supervisor(inventory).assert_healthy(slot)
    if inventory.lease(slot, required=False) != lease:
        raise _mismatch("lease changed during check")


def _assert_launch_profile(
    inventory: Inventory, packet: dict[str, Any], launch_root: Path
) -> None:
    """Confirm the existing client registration without writing trust or config."""
    outcome = subprocess.run(
        ["codex", "mcp", "list", "--json"],
        cwd=launch_root,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        check=False,
        timeout=30,
    )
    if outcome.returncode:
        raise SlotError("cannot read the existing Codex launch-root MCP registrations")
    try:
        entries = json.loads(outcome.stdout)
    except ValueError as exc:
        raise SlotError("invalid native Codex MCP registrations") from exc
    if not isinstance(entries, list) or not all(
        isinstance(entry, dict) for entry in entries
    ):
        raise SlotError("invalid native Codex MCP registrations")
    name = packet["endpoint"]
    matches = [entry for entry in entries if entry.get("name") == name]
    expected_url = f"http://127.0.0.1:{inventory.slot(packet['slot'])['proxy_port']}/mcp?client=codex"
    if len(matches) != 1 or matches[0].get("enabled") is not True:
        raise SlotError(
            "required public Lean endpoint is not enabled in the existing Codex launch root"
        )
    transport = matches[0].get("transport")
    if (
        not isinstance(transport, dict)
        or transport.get("type") != "streamable_http"
        or transport.get("url") != expected_url
    ):
        raise SlotError(
            "Codex launch root does not register the assigned public Lean endpoint"
        )


def launch(
    inventory: Inventory,
    packet_path: Path,
    task_path: Path,
    launch_root: Path,
    *,
    write_worktree: bool = False,
) -> int:
    packet_path = packet_path.resolve(strict=True)
    packet = load_packet(packet_path)
    validate_packet(inventory, packet, require_owner=True)
    launch_root = launch_root.resolve(strict=True)
    if write_worktree and launch_root != Path(packet["worktree"]):
        raise SlotError(
            "write mode requires launching from the assigned worktree, not a primary"
        )
    task = task_path.read_text(encoding="utf-8").strip()
    if not task:
        raise SlotError("dispatch task is empty")
    _assert_launch_profile(inventory, packet, launch_root)
    if load_packet(packet_path) != packet:
        raise _mismatch("packet changed during check")
    # The lease/ref/backend can still change after launch; keep the live MCP
    # lease gate and worker preflight. Never turn the checked packet into authority.
    validate_packet(inventory, packet, require_owner=True)
    from .upgrade_gate import Gate
    Gate(inventory).check("existing-dispatch", slot=packet["slot"])
    scope = "workspace-write" if write_worktree else "read-only"
    command = ["codex", "exec", "--skip-git-repo-check", "--sandbox", scope]
    for n in (1, 2, 3):
        if n != packet["slot"]:
            sibling = inventory.slot(n)["endpoint_name"]
            command.extend(["-c", f"mcp_servers.{sibling}.enabled=false"])
    prompt = (
        "This is a leased ADR-008 proof task. Before any Lean call or edit, "
        f"run the assigned primary's .venv/bin/python -B scripts/slotctl.py dispatch-check "
        f"with --slot {packet['slot']} and --packet pointing to {json.dumps(str(packet_path))}, "
        "from the assigned primary. "
        "Use only the stated endpoint and assigned worktree. Stop on any failure.\n"
        f"Assignment: {json.dumps(packet, sort_keys=True)}\n\n{task}"
    )
    # The worker must not inherit the lead's slot-controller owner identity.
    worker_env = os.environ.copy()
    for name in (
        "LEAN_SLOT_OWNER_SESSION",
        "LEAN_SLOT_OWNER_PID",
        "CODEX_THREAD_ID",
        "CLAUDE_CODE_SESSION_ID",
    ):
        worker_env.pop(name, None)
    try:
        return subprocess.run(
            [*command, "--", prompt],
            cwd=launch_root,
            env=worker_env,
            stdin=subprocess.DEVNULL,
            check=False,
        ).returncode
    except FileNotFoundError as exc:
        raise SlotError("native Codex executable not available") from exc
