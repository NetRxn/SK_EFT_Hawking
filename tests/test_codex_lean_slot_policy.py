"""Defense-in-depth and public-boundary tests for Codex Lean workers."""

from __future__ import annotations

import importlib.util
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
POLICY_PATH = ROOT / ".codex" / "hooks" / "pre_tool_use_policy.py"
spec = importlib.util.spec_from_file_location("pre_tool_use_policy", POLICY_PATH)
assert spec and spec.loader
policy = importlib.util.module_from_spec(spec)
spec.loader.exec_module(policy)


@pytest.mark.parametrize(
    "command",
    [
        "lake build",
        "cd lean && lake clean",
        "lake exe cache get",
        "git merge worker",
        "git rebase main",
        "git cherry-pick deadbeef",
        "rm -rf lean/.lake",
        "cp -R /tmp/cache lean/.lake",
        "python3 scripts/slotctl.py build",
        "python3 scripts/slotctl.py absorb --slot 2",
        "python3 scripts/slotctl.py supervisor stop",
        "python3 scripts/slotctl.py dispatch --packet assigned.json",
    ],
)
def test_worker_shell_policy_denies_build_cache_and_integration(command: str) -> None:
    result = policy.decision({"tool_name": "Bash", "tool_input": {"command": command}})
    assert result["hookSpecificOutput"]["permissionDecision"] == "deny"


def test_worker_policy_allows_normal_editing_commands() -> None:
    assert (
        policy.decision(
            {"tool_name": "Bash", "tool_input": {"command": "git status --short"}}
        )
        is None
    )
    assert (
        policy.decision(
            {"tool_name": "Bash", "tool_input": {"command": "git commit -m proof"}}
        )
        is None
    )


def test_native_profiles_call_read_only_dispatch_check() -> None:
    for n in (1, 2, 3):
        path = ROOT / ".codex" / "agents" / f"lean-wt{n}-worker.toml"
        content = tomllib.loads(path.read_text())["developer_instructions"]
        assert "Before any Lean call or edit" in content
        assert f"dispatch-check --slot {n} --packet PATH" in content
        assert f"assigned wt{n}" in content
    assert (
        policy.decision(
            {
                "tool_name": "Bash",
                "tool_input": {
                    "command": ".venv/bin/python -B scripts/slotctl.py dispatch-check --slot 2 --packet task.json"
                },
            }
        )
        is None
    )


def test_worker_policy_denies_mcp_lean_build() -> None:
    result = policy.decision(
        {"tool_name": "mcp__skeft_wt2__lean_build", "tool_input": {}}
    )
    assert result["hookSpecificOutput"]["permissionDecision"] == "deny"


def test_public_inventory_has_three_fixed_no_build_no_repl_endpoints() -> None:
    inventory = json.loads((ROOT / "config" / "lean-slots.public.json").read_text())
    assert inventory["max_active_slots"] == 3
    assert inventory["server"]["client_auth"] == "trusted-local"
    assert inventory["server"]["host"] == "127.0.0.1"
    assert set(inventory["slots"]) == {"1", "2", "3"}
    assert inventory["server"]["disabled_tools"] == ["lean_build"]
    assert "--repl" not in inventory["server"]["command"]
    assert len({slot["proxy_port"] for slot in inventory["slots"].values()}) == 3
    assert len({slot["backend_port"] for slot in inventory["slots"].values()}) == 3


def test_public_inventory_is_role_and_path_neutral() -> None:
    inventory = json.loads((ROOT / "config" / "lean-slots.public.json").read_text())
    assert inventory["repo_role"] == "public"
    assert not Path(inventory["repo_root"]).is_absolute()
    for slot in inventory["slots"].values():
        assert not Path(slot["worktree"]).is_absolute()
        assert slot["endpoint_name"].startswith("skeft_wt")


def test_trusted_local_worker_profiles_have_no_token_dependency() -> None:
    for agent in (ROOT / ".codex" / "agents").glob("*.toml"):
        content = agent.read_text()
        assert "bearer_token_env_var" not in content
        assert "?client=codex" in content

@pytest.mark.parametrize("slot", [1, 2, 3])
def test_worker_hook_launches_from_managed_roots(tmp_path, slot):
    """Run the profile command. Tool inputs are data only, never executed."""
    profile = tomllib.loads((ROOT / ".codex/agents" / f"lean-wt{slot}-worker.toml").read_text())
    entry, = profile["hooks"]["PreToolUse"]
    assert all(re.fullmatch(entry["matcher"], name) for name in ("Bash", "exec_command"))
    command = entry["hooks"][0]["command"]
    assert "python3" not in command
    workspace = tmp_path.resolve() / "workspace with spaces"
    registry = workspace / ".lean-coordinators"
    launch = workspace / "SK_EFT_Hawking"
    primary = registry / "current" / "SK_EFT_Hawking"
    worktree = primary / ".claude/worktrees" / f"wt{slot}"
    worktree.mkdir(parents=True)
    pin = "leanprover/lean4:v99.1.2"
    marker = registry / "public-primary.json"
    marker.write_text(json.dumps({"coordinator": "current", "toolchain": pin}))
    registration = registry / "live-checkouts.json"
    registration.write_text(json.dumps({"checkouts": [".lean-coordinators/current/SK_EFT_Hawking"]}))
    relative = Path(".codex/hooks/pre_tool_use_policy.py")
    interpreter = Path(sys.executable).resolve()
    for root in (launch, primary):
        env = root / ".venv"
        (env / "bin").mkdir(parents=True)
        (root / ".python-version").write_text(f"{sys.version_info.major}.{sys.version_info.minor}")
        (env / "pyvenv.cfg").write_text(f"home = {interpreter.parent}\n")
        (env / "bin/python").symlink_to(interpreter)
        (root / relative).parent.mkdir(parents=True)
        (root / relative).write_bytes((ROOT / relative).read_bytes())
        (root / "config").mkdir()
        (root / "config/lean-slots.public.json").write_text('{"repo_role": "public", "repo_root": ".."}')
        (root / "lean").mkdir()
        (root / "lean/lean-toolchain").write_text(pin + "\n")

    def run(cwd, cmd="lake build"):
        return subprocess.run(
            ["/bin/sh", "-c", command], cwd=cwd, env={"PATH": "/missing", "PYTHONHOME": "/missing"},
            input=json.dumps({"tool_name": "exec_command", "tool_input": {"cmd": cmd}}),
            text=True, capture_output=True, timeout=10,
        )

    for cwd in (workspace, launch, primary, worktree):
        denied = run(cwd)
        assert denied.returncode == 0, denied.stderr
        assert json.loads(denied.stdout)["hookSpecificOutput"]["permissionDecision"] == "deny"
    for action in ("lifecycle stop", "freshness --refresh", "--inventory other build",
                   f"ready --slot {slot}", f"handback --slot {slot}"):
        blocked = run(worktree, f".venv/bin/python scripts/slotctl.py {action}")
        assert json.loads(blocked.stdout)["hookSpecificOutput"]["permissionDecision"] == "deny"
    allowed = run(worktree, ".venv/bin/python scripts/slotctl.py status --json")
    assert allowed.returncode == 0 and not allowed.stdout
    allowed = run(worktree, "git status --short")
    assert allowed.returncode == 0 and not allowed.stdout
    for path, bad in (
        (primary / ".python-version", "0.0"),
        (primary / "lean/lean-toolchain", pin + "-wrong"),
        (primary / relative, "# stale policy"),
        (launch / relative, "raise SystemExit(0)"),
        (primary / "config/lean-slots.public.json", '{"repo_role": "public", "repo_root": "."}'),
        (primary / "config/lean-slots.public.json", '{"repo_role": "wrong"}'),
        (registration, '{"checkouts": []}'),
        (marker, "invalid"),
    ):
        old = path.read_bytes()
        path.write_text(bad)
        assert run(worktree).returncode == 2
        path.write_bytes(old)
    (primary / ".venv/bin/python").unlink()
    assert run(worktree).returncode == 2


def test_controller_guidance_uses_managed_environment_and_resolved_pins():
    for name in ("AGENTS.md", "CLAUDE.md", "docs/dev-loops/LEAN_SLOT_OPERATOR_GUIDE.md"):
        text = (ROOT / name).read_text()
        assert "lean/lean-toolchain" in text and "lean/lake-manifest.json" in text
        assert not re.search(r"(?<!\.venv/bin/)\bpython3?\s+scripts/slotctl\.py", text)
        assert "leanprover/lean4:v" not in text
        if name in {"AGENTS.md", "CLAUDE.md"}:
            assert text.index("slotctl ready --slot N") < text.index("slotctl handback --slot N")
            assert "slotctl pending" in text and "HANDING_BACK" in text


def test_unsupported_python_explains_recovery_before_controller_imports():
    result = subprocess.run(
        [sys.executable, "-I", "-B", "-S", "-c",
         "import sys, runpy; sys.version_info = (3, 9, 6); runpy.run_path(sys.argv[1])",
         str(ROOT / "scripts/slotctl.py")],
        capture_output=True, text=True, timeout=10,
    )
    assert result.returncode != 0
    assert ".venv/bin/python scripts/slotctl.py" in result.stderr
    assert "Traceback" not in result.stderr
