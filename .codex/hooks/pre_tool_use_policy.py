"""Defense-in-depth Codex guard for ADR-008 build/integration authority.

The MCP proxy removes ``lean_build`` server-side. This hook additionally blocks
raw shell spellings so the only supported build/integration path is ``slotctl``.
Hooks are not the lease authority and are intentionally not treated as a
complete security boundary.
"""
from __future__ import annotations

from fnmatch import fnmatchcase
import json
import os
from pathlib import Path
import re
import sys


_FORBIDDEN = re.compile(
    r"(?:^|[;&|()\n]\s*|\s+)"
    r"(?:"
    r"lake\s+(?:build|clean|update)\b|"
    r"lake\s+exe\s+cache\s+get\b|"
    r"git\s+(?:merge|rebase|cherry-pick|reset|pull|push|fetch|switch|checkout|"
    r"clean|restore|worktree|update-ref|symbolic-ref|branch)\b|"
    r"""(?:\S*/)?slotctl\.py['"]?(?=\s|$)(?![ \t]+(?:status|doctor|dispatch-check)(?:\s|$))|"""
    r"(?:rm|cp|mv)\b[^\n;&|]*\.lake(?:/|\b)"
    r")",
    re.IGNORECASE,
)


def decision(payload: dict) -> dict | None:
    tool_name = str(payload.get("tool_name", ""))
    if tool_name.endswith("__lean_build"):
        reason = "ADR-008: Lean workers cannot call lean_build; use orchestrator slotctl build/absorb."
    elif tool_name in {"Bash", "exec_command"}:
        tool_input = payload.get("tool_input") or {}
        command = str(tool_input.get("command") or tool_input.get("cmd") or "")
        if not _FORBIDDEN.search(command):
            return None
        reason = (
            "ADR-008: raw build/cache/integration commands are disabled for Codex. "
            "Use the primary orchestrator's scripts/slotctl.py command."
        )
    else:
        return None
    return {
        "hookSpecificOutput": {
            "hookEventName": "PreToolUse",
            "permissionDecision": "deny",
            "permissionDecisionReason": reason,
        }
    }


def _worker_runtime(*, selected_pass: bool) -> None:
    """Use the role's registered interpreter and policy, without syncing packages."""
    here = Path(__file__).resolve()
    root = here.parents[2]
    series = f"{sys.version_info.major}.{sys.version_info.minor}"
    if ((root / ".python-version").read_text().strip() != series
            or not sys.flags.isolated
            or Path(sys.prefix).resolve() != root / ".venv"):
        raise RuntimeError("expected the isolated project environment")
    registry = next((p / ".lean-coordinators" for p in root.parents
                     if os.path.lexists(p / ".lean-coordinators")), None)
    if registry is None:
        if selected_pass:
            raise RuntimeError("lost coordinator")
        return  # Standalone checkout using its own project environment.
    marker = json.loads((registry / "public-primary.json").read_text())
    name, pin = marker["coordinator"], marker["toolchain"]
    if (registry.is_symlink() or not isinstance(name, str) or not name
            or name in {".", ".."} or Path(name).name != name
            or not isinstance(pin, str) or not pin.startswith("leanprover/lean4:v")):
        raise RuntimeError("invalid coordinator")
    patterns = json.loads((registry / "live-checkouts.json").read_text())["checkouts"]
    selected = registry / name / "SK_EFT_Hawking"
    if not isinstance(patterns, list) or not all(isinstance(p, str) for p in patterns):
        raise RuntimeError("invalid registration")
    if not any(len(parts := Path(pattern).parts) == 3
               and parts[0] == registry.name and fnmatchcase(name, parts[1])
               and parts[2] == selected.name for pattern in patterns):
        raise RuntimeError("unregistered primary")
    hook = selected / ".codex/hooks/pre_tool_use_policy.py"
    env = selected / ".venv"
    inventory = selected / "config/lean-slots.public.json"
    info = json.loads(inventory.read_text())
    if (any(p.resolve() != p for p in (selected, hook, env, inventory, selected / ".python-version"))
            or (inventory.parent / info["repo_root"]).resolve() != selected
            or not (env / "pyvenv.cfg").is_file()
            or (selected / "lean/lean-toolchain").read_text().strip() != pin
            or info["repo_role"] != "public"
            or here.read_bytes() != hook.read_bytes()):
        raise RuntimeError("selected worker policy or pin mismatch")
    if selected != root:
        if selected_pass:
            raise RuntimeError("coordinator changed")
        python = str(env / "bin/python")
        os.execv(python, [python, "-I", "-B", "-S", str(hook), "--selected-worker"])


def main() -> int:
    try:
        payload = json.load(sys.stdin)
    except (ValueError, OSError):
        return 2
    if not isinstance(payload, dict) or not isinstance(payload.get("tool_input"), dict):
        return 2
    if payload.get("tool_name") in {"Bash", "exec_command"}:
        data = payload["tool_input"]
        if not isinstance(data.get("cmd") or data.get("command"), str):
            return 2
    result = decision(payload)
    if result is not None:
        print(json.dumps(result))
    return 0


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] in {"--worker", "--selected-worker"}:
        _worker_runtime(selected_pass=sys.argv[1] == "--selected-worker")
    raise SystemExit(main())
