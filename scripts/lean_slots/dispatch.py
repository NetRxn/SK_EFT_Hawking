"""Read-only ADR-008 packet validation and the checked Codex CLI dispatch."""

from __future__ import annotations

import hashlib
import json
import os
import re
import select
import shutil
import subprocess
import time
import tomllib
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


def _registrations(executable, root, env, options=()):
    result = subprocess.run(
        [executable, "mcp", "list", "--json", *options], cwd=root, env=env,
        stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30,
    )
    if result.returncode:
        raise SlotError("cannot read native Codex MCP registrations")
    entries = json.loads(result.stdout, object_pairs_hook=_unique_fields)
    if not isinstance(entries, list):
        raise SlotError("invalid native Codex MCP registrations")
    servers = {}
    for entry in entries:
        name = entry.get("name") if isinstance(entry, dict) else None
        if (not isinstance(name, str) or not re.fullmatch(r"[a-zA-Z0-9_-]+", name)
                or name in servers or type(entry.get("enabled")) is not bool):
            raise SlotError("invalid or ambiguous native Codex MCP registration")
        servers[name] = entry
    return servers


def _check_endpoint(servers, name, url):
    entry = servers.get(name, {})
    transport = entry.get("transport")
    if (entry.get("enabled") is not True or not isinstance(transport, dict)
            or transport.get("type") != "streamable_http" or transport.get("url") != url):
        raise SlotError("Codex launch root lacks the assigned enabled public Lean endpoint")


def _worker_policy(packet):
    """Read both files from the prepared commit and reject local substitutions."""
    primary = Path(packet["primary"])
    base = packet["base_sha"]
    slot = packet["slot"]

    def source(relative):
        path = primary / relative
        tracked = subprocess.run(
            ["git", "--no-replace-objects", "cat-file", "blob", f"{base}:{relative}"],
            cwd=primary, stdin=subprocess.DEVNULL, capture_output=True, timeout=10,
        )
        if (tracked.returncode or path.resolve(strict=True) != path
                or path.read_bytes() != tracked.stdout):
            raise SlotError("worker profile or policy differs from the prepared base")
        return tracked.stdout

    profile = tomllib.loads(source(f".codex/agents/lean-wt{slot}-worker.toml").decode())
    digest = hashlib.sha256(source(".codex/hooks/pre_tool_use_policy.py")).hexdigest()
    try:
        group, = profile["hooks"]["PreToolUse"]
        handler, = group["hooks"]
        command = handler["command"]
        matcher = group["matcher"]
        if (profile["name"] != f"lean_wt{slot}_worker" or handler["type"] != "command"
                or not all(re.fullmatch(matcher, tool) for tool in (
                    "Bash", "exec_command", f"mcp__{packet['endpoint']}__lean_build"))
                or f'hashlib.sha256(source).hexdigest() != "{digest}"' not in command):
            raise SlotError("worker profile does not pin the assigned policy")
        return matcher, command, profile["developer_instructions"]
    except (KeyError, TypeError, ValueError, re.error) as exc:
        raise SlotError("invalid worker profile") from exc


def _native_hooks(executable, worktree, env, options):
    """Inspect hook trust in the actual worker context. Never start a model turn."""
    requests = [
        {"id": 1, "method": "initialize", "params": {
            "clientInfo": {"name": "slotctl", "version": "1"},
            "capabilities": {"experimentalApi": True}}},
        {"method": "initialized", "params": {}},
        {"id": 2, "method": "hooks/list", "params": {"cwds": [str(worktree)]}},
    ]
    with subprocess.Popen(
        [executable, "app-server", "--listen", "stdio://", "--strict-config", *options],
        cwd=worktree, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
    ) as proc:
        try:
            deadline = time.monotonic() + 30
            buffer = b""
            for request in requests:
                proc.stdin.write(json.dumps(request).encode() + b"\n")
                proc.stdin.flush()
                if "id" not in request:
                    continue
                while True:
                    while b"\n" not in buffer:
                        remaining = deadline - time.monotonic()
                        if remaining <= 0 or not select.select([proc.stdout], [], [], remaining)[0]:
                            raise SlotError("timed out checking worker hook trust")
                        block = os.read(proc.stdout.fileno(), 65536)
                        if not block or len(buffer) > 4_000_000:
                            raise SlotError("cannot establish native worker hook trust")
                        buffer += block
                    line, buffer = buffer.split(b"\n", 1)
                    reply = json.loads(line)
                    if isinstance(reply, dict) and reply.get("id") == request["id"]:
                        if "error" in reply or "result" not in reply:
                            raise SlotError("native worker hook inspection failed")
                        break
            proc.stdin.close()
            if proc.wait(timeout=10):
                raise SlotError("native worker hook inspection failed")
            record, = reply["result"]["data"]
            if record["cwd"] != str(worktree) or record["errors"] or record["warnings"]:
                raise SlotError("unqualified native worker hook context")
            return record["hooks"]
        except (KeyError, TypeError, ValueError) as exc:
            raise SlotError("invalid native worker hook metadata") from exc
        finally:
            if proc.poll() is None:
                proc.kill()


def _qualify_worker(executable, packet, env, options, policy):
    worktree = Path(packet["worktree"])
    matcher, command, _ = policy
    inherited = _native_hooks(executable, worktree, env, [])
    hooks = _native_hooks(executable, worktree, env, options)
    for old in inherited:
        if not old.get("enabled"):
            continue
        if (not old.get("key") or not old.get("currentHash")
                or not any(new.get("enabled") and all(new.get(k) == old.get(k)
                            for k in ("key", "currentHash", "trustStatus")) for new in hooks)):
            raise SlotError("worker configuration changes an inherited hook")
    if not isinstance(hooks, list) or not any(
        isinstance(h, dict) and h.get("eventName") == "preToolUse"
        and h.get("handlerType") == "command" and h.get("command") == command
        and h.get("matcher") == matcher and h.get("enabled") is True
        and h.get("async") is False and h.get("trustStatus") in {"trusted", "managed"}
        for h in hooks
    ):
        raise SlotError("assigned worker guard is absent, disabled or untrusted")
    # This is hook input only. No controller command is executed.
    payload = {"tool_name": "exec_command", "tool_input": {
        "cmd": f".venv/bin/python scripts/slotctl.py handback --slot {packet['slot']}"}}
    probe = subprocess.run(["/bin/sh", "-c", command], cwd=worktree, env=env,
                           input=json.dumps(payload), capture_output=True, text=True, timeout=10)
    if probe.returncode or not probe.stdout:
        raise SlotError("worker guard unavailable in assigned worktree")
    response = json.loads(probe.stdout)
    decision = response.get("hookSpecificOutput") if isinstance(response, dict) else None
    if not isinstance(decision, dict) or decision.get("permissionDecision") != "deny":
        raise SlotError("worker guard failed the controller denial check")


def _slot_server(key, entry):
    # Built-in stdio services have no transport definition in settings.
    # An override for one of them can invalidate the entire Codex config.
    # Cover every slot name and local HTTP alias, including other families.
    from urllib.parse import urlsplit
    transport = entry.get("transport")
    if not isinstance(transport, dict):
        raise SlotError("unknown worker transport")
    url = transport.get("url", "")
    return (bool(re.search(r"(?:^|_)wt[123]$", key, re.I))
            or (transport.get("type") == "streamable_http"
                and urlsplit(url).hostname in {"127.0.0.1", "::1", "localhost"}))


def _worker_options(inventory, packet, launch_root, executable, env, policy):
    worktree = Path(packet["worktree"])
    name = packet["endpoint"]
    url = f"http://127.0.0.1:{inventory.slot(packet['slot'])['proxy_port']}/mcp?client=codex"
    _check_endpoint(_registrations(executable, launch_root, env), name, url)
    servers = _registrations(executable, worktree, env)
    if name in servers:
        _check_endpoint(servers, name, url)
    # Keep exactly one Lean endpoint, preserving unrelated client services.
    matcher, command, _ = policy
    settings = [
        f'mcp_servers.{name}.url="{url}"',
        f'mcp_servers.{name}.enabled=true',
        f'mcp_servers.{name}.disabled_tools=["lean_build"]',
        "sandbox_workspace_write.writable_roots=[]",
        "sandbox_workspace_write.exclude_tmpdir_env_var=true",
        "sandbox_workspace_write.exclude_slash_tmp=true",
        "features.multi_agent=false",
        "hooks.PreToolUse=[{matcher=" + json.dumps(matcher)
        + ',hooks=[{type="command",timeout=10,command=' + json.dumps(command) + "}]}]",
    ]
    settings.extend(f"mcp_servers.{other}.enabled=false" for other in sorted(servers)
                    if other != name and _slot_server(other, servers[other]))
    options = [arg for setting in settings for arg in ("-c", setting)]
    effective = _registrations(executable, worktree, env, options)
    _check_endpoint(effective, name, url)
    if any(entry["enabled"] and _slot_server(key, entry)
           for key, entry in effective.items() if key != name):
        raise SlotError("unexpected enabled MCP server in assigned worktree")
    _qualify_worker(executable, packet, env, options, policy)
    return options


def _executable():
    path = shutil.which("codex")
    if not path:
        raise SlotError("native Codex executable not available")
    binary = Path(path).resolve(strict=True)
    with binary.open("rb") as stream:
        return str(binary), hashlib.file_digest(stream, "sha256").digest()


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
    worker_env = os.environ.copy()
    for name in ("LEAN_SLOT_OWNER_SESSION", "LEAN_SLOT_OWNER_PID", "CODEX_THREAD_ID",
                 "CLAUDE_CODE_SESSION_ID"):
        worker_env.pop(name, None)
    worktree = Path(packet["worktree"])
    executable, digest = _executable()
    help_text = subprocess.run(
        [executable, "exec", "--help"], cwd=worktree, env=worker_env, stdin=subprocess.DEVNULL,
        capture_output=True, text=True, timeout=15,
    )
    if help_text.returncode or not all(flag in help_text.stdout for flag in (
        "--strict-config", "--sandbox", "--config",
    )):
        raise SlotError("native Codex lacks required worker controls")
    policy = _worker_policy(packet)
    options = _worker_options(inventory, packet, launch_root, executable, worker_env, policy)
    if load_packet(packet_path) != packet:
        raise _mismatch("packet changed during check")
    validate_packet(inventory, packet, require_owner=True)
    if _worker_policy(packet) != policy or _executable() != (executable, digest):
        raise SlotError("worker policy or Codex executable changed during qualification")
    scope = "workspace-write" if write_worktree else "read-only"
    prompt = (
        f"{policy[2]}\nThis is a leased ADR-008 proof task. Before any Lean call or edit, "
        f"run the assigned primary's .venv/bin/python -B scripts/slotctl.py dispatch-check "
        f"with --slot {packet['slot']} and --packet pointing to {json.dumps(str(packet_path))}, "
        "from the assigned primary. "
        "Use only the stated endpoint and assigned worktree. Stop on any failure.\n"
        f"Assignment: {json.dumps(packet, sort_keys=True)}\n\n{task}"
    )
    return subprocess.run(
        [executable, "exec", "--strict-config", "--sandbox", scope, *options, "--", prompt],
        cwd=worktree, env=worker_env, stdin=subprocess.DEVNULL, check=False,
    ).returncode
