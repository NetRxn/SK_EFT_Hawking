"""Command-line contract for the ADR-008 Lean slot controller."""

from __future__ import annotations

import argparse
from contextlib import nullcontext
import json
import math
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

from .admission import MAX_WAIT, SLOTS, label
from .controller import Controller
from .freshness import check as check_freshness, launch_agent, managed as managed_workspace
from .dispatch import launch, load_packet, validate_packet
from .proxy import serve
from .runtime import Runtime
from .state import Inventory, SlotError
from .supervisor import Supervisor
from .upgrade_gate import Gate


def _json(value: Any) -> None:
    print(json.dumps(value, indent=2, sort_keys=True))


def _status_human(value: dict[str, Any]) -> None:
    for item in value["slots"]:
        lease = item.get("lease")
        state = "FREE" if lease is None else lease.get("state", "INVALID")
        if lease is None:
            owner = ""
        elif lease.get("owner_kind") == "session":
            owner = f" {lease.get('client')} session={str(lease.get('owner_session_hash'))[:12]}"
        else:
            owner = f" {lease.get('client')} pid={lease.get('owner_pid')}"
        dirty = item.get("dirty") or []
        suffix = f" dirty={len(dirty)}" if dirty else ""
        error = f" error={item['error']}" if item.get("error") else ""
        advisory = item.get("paired_dependency_advisory")
        peer = f" peer={advisory}" if advisory is not None else ""
        print(f"wt{item['slot']}: {state}{owner}{suffix}{error}{peer}")


def _doctor_human(value: dict[str, Any]) -> None:
    for check in value["checks"]:
        marker = "OK" if check["ok"] else "FAIL"
        print(f"[{marker}] {check['name']}: {check['detail']}")
    print("doctor: " + ("healthy" if value["ok"] else "attention required"))


def _acquire_slot(value: str) -> int | str:
    if value == "any":
        return value
    try:
        return int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("slot must be 1, 2, 3 or any") from exc


def parser() -> argparse.ArgumentParser:
    result = argparse.ArgumentParser(
        prog="slotctl",
        description="ADR-008 shared three-slot Lean controller",
    )
    result.add_argument("--inventory", type=Path, help="versioned slot inventory JSON")
    commands = result.add_subparsers(dest="command", required=True)

    doctor = commands.add_parser(
        "doctor", help="audit worktrees, leases, epochs, config, and endpoints"
    )
    doctor.add_argument("--json", action="store_true", dest="as_json")

    status = commands.add_parser("status", help="show global slot state")
    status.add_argument("--json", action="store_true", dest="as_json")

    acquire = commands.add_parser("acquire", help="atomically lease a clean slot")
    acquire.add_argument("--slot", type=_acquire_slot, required=True,
                         help="numbered slot (1–3), or any compatible free slot")
    acquire.add_argument("--team", help="stable swarm label (or LEAN_SLOT_TEAM)")
    acquire.add_argument("--wait-seconds", type=float,
                         help="bounded admission wait; default 300 for --slot any")
    acquire.add_argument("--request-id", help="unique waiting request identity")
    acquire.add_argument("--repo-role")
    acquire.add_argument("--client", choices=("codex", "claude"), required=True)
    acquire.add_argument("--base-ref", required=True)
    acquire.add_argument("--allow-pinned", action="store_true",
                         help="explicitly permit a verified local snapshot when upstream refresh is deferred")

    freshness = commands.add_parser("freshness", help="check upstream and optionally refresh clean idle primaries")
    freshness.add_argument("--refresh", action="store_true")
    freshness.add_argument("--force-fetch", action="store_true")
    freshness.add_argument("--align-published", action="store_true",
                           help="align even equivalent published heads at a guarded idle refresh")
    freshness.add_argument("--quiet", action="store_true", help="suppress unchanged periodic receipts; local receipt remains complete")
    freshness.add_argument("--launch-agent", action="store_true",
                           help="emit a launchd one-shot periodic refresh plist; do not install")
    freshness.add_argument("--interval-seconds", type=int, default=600)

    commands.add_parser("pending", help="list retained results outside local main")
    for name, help_text in (
        ("handback", "retain a committed proof and return the slot"),
        ("prepare", "reset and rewarm an acquired slot"),
        ("ready", "freeze a clean committed slot for handback"),
        ("heartbeat", "refresh an active lease heartbeat"),
        ("absorb", "rebase, fast-forward, build, rewarm, and release"),
        ("release", "release a clean no-change slot"),
        ("reclaim", "audit and reclaim a slot whose owner is gone"),
    ):
        command = commands.add_parser(name, help=help_text)
        command.add_argument("--slot", type=int, required=True)
        if name == "ready":
            command.add_argument("--local-integration", action="store_true",
                                 help="explicitly participate in a local absorption batch")
        if name == "reclaim":
            command.add_argument("--confirm-owner-gone", action="store_true")

    commands.add_parser(
        "build", help="run the serialized authoritative build and publish an epoch"
    )

    config = commands.add_parser(
        "config", help="render or inspect generated client configuration"
    )
    config_commands = config.add_subparsers(dest="config_command", required=True)
    render = config_commands.add_parser(
        "render", help="render gitignored client configuration"
    )
    render.add_argument("--client", choices=("codex", "claude"), default="codex")
    render.add_argument(
        "--scope", choices=("repo", "workspace", "both"), default="repo"
    )
    render.add_argument("--force", action="store_true")
    render.add_argument("--rotate-token", action="store_true")
    render.add_argument(
        "--rollback",
        action="store_true",
        help="claude only: restore the pre-activation mcpServers snapshot",
    )

    session = commands.add_parser(
        "session", help="emit optional client-auth and shared-state environment"
    )
    session_commands = session.add_subparsers(dest="session_command", required=True)
    environment = session_commands.add_parser(
        "env", help="print shell exports required by the selected client-auth mode"
    )
    environment.add_argument("--client", choices=("codex", "claude"), required=True)
    environment.add_argument("--rotate-token", action="store_true")

    lifecycle = commands.add_parser("lifecycle", help="manage the selected paired on-demand runtime")
    lifecycle.add_argument("action", choices=("start", "status", "stop"))
    lifecycle.add_argument("--json", action="store_true", dest="as_json")

    supervisor = commands.add_parser(
        "supervisor", help="manage the three fixed-root endpoints"
    )
    supervisor.add_argument("action", choices=("start", "stop", "status", "probe"))
    supervisor.add_argument("--slot", type=int)
    supervisor.add_argument("--json", action="store_true", dest="as_json")

    dispatch_check = commands.add_parser(
        "dispatch-check", help="read-only check of an exact public Codex dispatch packet"
    )
    dispatch_check.add_argument("--slot", required=True, type=int, choices=(1, 2, 3))
    dispatch_check.add_argument("--packet", required=True, type=Path)
    dispatch = commands.add_parser(
        "dispatch", help="check an exact public packet before launching Codex"
    )
    dispatch.add_argument("--packet", required=True, type=Path)
    dispatch.add_argument("--task", required=True, type=Path)
    dispatch.add_argument("--launch-root", required=True, type=Path)
    dispatch.add_argument(
        "--write-worktree", action="store_true",
        help="opt in to writes only when launching from the assigned worktree",
    )

    runtime = commands.add_parser("_runtime", help=argparse.SUPPRESS)
    runtime.add_argument("--nonce", required=True)

    internal = commands.add_parser("_proxy", help=argparse.SUPPRESS)
    internal.add_argument("--slot", type=int, required=True)
    return result


def _freshness_boundary(controller: Controller) -> None:
    if not managed_workspace(controller):
        return
    try:
        value = check_freshness(controller, refresh=True)
        if value["disposition"] not in {"current", "source-equivalent-pinned", "refreshed"}:
            print(f"slotctl: freshness boundary deferred: "
                  f"{value.get('reason', value['disposition'])}", file=sys.stderr)
    except (SlotError, OSError, ValueError) as exc:
        # Integration/release already completed. Report the separate refresh
        # outcome without misrepresenting owner handback as a failure.
        print(f"slotctl: freshness boundary unavailable: {exc}", file=sys.stderr)


def _validate_admission(args, inventory: Inventory) -> None:
    if args.slot != "any":
        inventory.slot(args.slot)
    args.team = args.team or os.environ.get("LEAN_SLOT_TEAM")
    if args.team:
        args.team = label(args.team, "team")
    if args.slot == "any" and args.wait_seconds is None:
        args.wait_seconds = 300.0
    if args.wait_seconds is not None:
        if not args.team:
            raise SlotError("waiting admission requires --team or LEAN_SLOT_TEAM")
        if not math.isfinite(args.wait_seconds) or not 0 < args.wait_seconds <= MAX_WAIT:
            raise SlotError(f"admission wait must be within (0, {MAX_WAIT}] seconds")
        if args.request_id is not None:
            label(args.request_id, "request identity")
    elif args.request_id is not None:
        raise SlotError("--request-id requires waiting admission")


def main(argv: list[str] | None = None) -> int:
    args = parser().parse_args(argv)
    try:
        inventory = Inventory.load(args.inventory)
        if args.command == "dispatch-check":
            packet = load_packet(args.packet)
            if packet["slot"] != args.slot:
                raise SlotError("stale or mismatched dispatch packet: assigned slot")
            validate_packet(inventory, packet)
            print("dispatch packet matches the active public Codex lease")
            return 0

        controller = Controller(inventory, create_state=args.command not in {
            "lifecycle", "dispatch", "_runtime", "status", "pending",
        })
        if args.command == "_proxy":
            serve(inventory, args.slot)
            return 0
        if args.command == "_runtime":
            Runtime(inventory).run(args.nonce)
            return 0
        if args.command == "lifecycle":
            value = getattr(Runtime(inventory), args.action)()
            if args.as_json:
                _json(value)
            else:
                print(f"paired Lean runtime: {value['state']}; "
                      f"{value['active_leases']}/{value['shared_slots']} shared slots leased")
            return 0
        is_managed = managed_workspace(controller)
        on_demand = Runtime.enabled(controller)
        if on_demand and args.command == "supervisor" and args.action in {"start", "stop"}:
            if args.slot is not None:
                raise SlotError("selected managed start/stop applies to the whole paired runtime")
            getattr(Runtime(inventory), args.action)()
            # Retain the familiar role-specific supervisor output.
            args.action = "status"
            return _execute(args, inventory, controller)
        if args.command == "acquire":
            # Reject malformed requests before waking a dormant workspace.
            _validate_admission(args, inventory)
            if args.repo_role and args.repo_role != inventory.repo_role:
                raise SlotError(f"inventory role is {inventory.repo_role!r}, not {args.repo_role!r}")
            if is_managed and args.base_ref != "main":
                raise SlotError("managed freshness admission requires canonical --base-ref main")
        controlled = args.command in {
            "acquire", "prepare", "ready", "heartbeat", "handback", "absorb", "release",
            "reclaim", "build", "dispatch", "config", "session", "freshness",
        } or (args.command == "supervisor" and args.action == "probe")
        if args.command == "freshness" and args.launch_agent:
            controlled = False  # Read-only legacy migration receipt.
        activity = (Runtime(inventory).activity(wake=args.command == "acquire")
                    if on_demand and controlled else nullcontext())
        with activity:
            return _execute(args, inventory, controller)
    except (SlotError, OSError, ValueError, subprocess.TimeoutExpired) as exc:
        print(f"slotctl: {exc}", file=sys.stderr)
        return 2


def _execute(args, inventory: Inventory, controller: Controller) -> int:
    if args.command == "dispatch":
        return launch(
            inventory, args.packet, args.task, args.launch_root,
            write_worktree=args.write_worktree,
        )
    if args.command == "status":
        value = controller.status()
        _json(value) if args.as_json else _status_human(value)
    elif args.command == "doctor":
        value = controller.doctor()
        _json(value) if args.as_json else _doctor_human(value)
        return 0 if value["ok"] else 1
    elif args.command == "freshness":
        if args.launch_agent:
            if args.refresh or args.force_fetch or args.align_published:
                raise SlotError("launch-agent generation cannot also refresh")
            print(launch_agent(controller, interval_seconds=args.interval_seconds).decode(), end="")
            return 0
        value = check_freshness(controller, refresh=args.refresh, force_fetch=args.force_fetch,
                                **({"align_published": True} if args.align_published else {}))
        ok = value["disposition"] in {"current", "source-equivalent-pinned", "refreshed"}
        if not args.quiet:
            _json(value)
        elif value["builds"] or not ok:
            print(f"slotctl freshness: {value['disposition']}; "
                  f"{value.get('reason', 'authoritative epoch updated')}")
        return 0 if ok else 1
    elif args.command == "acquire":
        if args.repo_role and args.repo_role != inventory.repo_role:
            raise SlotError(
                f"inventory role is {inventory.repo_role!r}, not {args.repo_role!r}"
            )
        if args.wait_seconds is None:
            lease = controller.acquire(
                args.slot, client=args.client, base_ref=args.base_ref,
                allow_pinned=args.allow_pinned, team=args.team,
            )
        else:
            slots = SLOTS if args.slot == "any" else (args.slot,)
            lease = controller.acquire_wait(
                client=args.client, base_ref=args.base_ref, team=args.team,
                slots=slots, wait_seconds=args.wait_seconds,
                request_id=args.request_id, allow_pinned=args.allow_pinned,
            )
        _json(lease)
    elif args.command == "prepare":
        _json(controller.prepare(args.slot))
    elif args.command == "ready":
        _json(controller.ready(args.slot, local_integration=args.local_integration))
    elif args.command == "heartbeat":
        _json(controller.heartbeat(args.slot))
    elif args.command == "pending":
        _json(controller.pending())
    elif args.command == "handback":
        _json(controller.handback(args.slot))
    elif args.command == "absorb":
        _json(controller.absorb(args.slot))
        _freshness_boundary(controller)
    elif args.command == "release":
        controller.release(args.slot)
        print(f"wt{args.slot}: FREE")
        _freshness_boundary(controller)
    elif args.command == "reclaim":
        controller.reclaim(args.slot, confirm_owner_gone=args.confirm_owner_gone)
        print(f"wt{args.slot}: FREE")
    elif args.command == "build":
        _json(controller.build())
    elif args.command == "config":
        if args.client == "claude":
            if args.rotate_token:
                raise SlotError(
                    "trusted-local Claude endpoints carry no token to rotate"
                )
            paths = controller.render_claude_config(rollback=args.rollback)
        else:
            if args.rollback:
                raise SlotError("--rollback applies to --client claude only")
            paths = controller.render_config(
                scope=args.scope,
                force=args.force,
                rotate_token=args.rotate_token,
            )
        for path in paths:
            print(path)
    elif args.command == "session":
        print(
            controller.session_environment(
                client=args.client,
                rotate_token=args.rotate_token,
            )
        )
    elif args.command == "supervisor":
        supervisor = Supervisor(inventory)
        if args.action == "probe":
            if args.slot is None:
                raise SlotError("supervisor probe requires --slot")
            value = supervisor.probe(args.slot)
            _json(value)
            return 0
        authorization = Gate(inventory).authorize("wake") if args.action == "start" else nullcontext()
        with authorization:
            value = getattr(supervisor, args.action)()
        if args.as_json:
            _json(value)
        else:
            for item in value["slots"]:
                print(
                    f"wt{item['slot']}: proxy={item['proxy_running']} "
                    f"backend={item['backend_running']}"
                )
    else:  # pragma: no cover - argparse enforces command selection
        raise SlotError(f"unsupported command: {args.command}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
