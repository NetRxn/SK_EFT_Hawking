"""Public fixed Claude role and active dispatch source checks (not native acceptance)."""
from pathlib import Path

import pytest

PLUGIN = Path(__file__).resolve().parents[1]
ROOT = PLUGIN.parents[2]


@pytest.mark.parametrize("slot", [1, 2, 3])
def test_fixed_slot_role(slot):
    text = (PLUGIN / "agents" / f"lean-worker-wt{slot}.md").read_text()
    meta = text.split("---", 2)[1]
    assert f"name: lean-worker-wt{slot}\n" in meta
    assert f'tools: [Read, Edit, Write, Glob, Grep, "mcp__skeft_wt{slot}__*"]' in meta
    assert f'disallowedTools: [Bash, Skill, Agent, "mcp__skeft_wt{slot}__lean_build"]' in meta
    assert "isolation:" not in meta
    assert "ACTIVE public lease" in text and "prepared_epoch" in text
    assert "The toolchain is not a lease field" in text and "epoch_id" in text
    assert "fingerprint commit_sha" in text and "lean/lean-toolchain" in text
    assert "registration evidence, not a lease field" in text
    assert f".lean-slots/leases/wt{slot}.json" in text
    assert f"mcp__skeft_wt{slot}__*" in text
    assert "Do not stage or commit" in text
    for other in {1, 2, 3} - {slot}:
        assert f"mcp__skeft_wt{other}__" not in text


def test_retired_generic_role_and_active_dispatch_references():
    stale = (PLUGIN / "agents" / "lean-worker.md").read_text()
    assert "tools: [Read]" in stale.split("---", 2)[1]
    assert "generic role is retired" in stale
    for path in (
        PLUGIN / "skills/goal-dev/SKILL.md",
        PLUGIN / "skills/goal-dev/references/parallel-worktrees.md",
        PLUGIN / "skills/goal-dev/references/lean-dev.md",
        ROOT / "docs/dev-loops/HARNESS_GUIDE.md",
        ROOT / "scripts/orchestrate.py",
    ):
        assert 'skeft-qa:lean-worker"' not in path.read_text(), path
    for relative in ("SKILL.md", "references/parallel-worktrees.md"):
        text = (PLUGIN / "skills/goal-dev" / relative).read_text()
        assert text.index("slotctl ready --slot N") < text.index("slotctl handback --slot N")
        assert "slotctl pending" in text and ".venv/bin/python scripts/slotctl.py" in text
        assert "slotctl absorb --slot N" not in text


def test_no_session_trim_and_no_extra_managed_worktree():
    text = (ROOT / "CLAUDE.md").read_text()
    startup = text.split("## Session start on shared machines", 1)[1].split("## Architecture", 1)[0]
    assert "Never trim or terminate" in startup
    assert "kill $pids" not in startup and "grep -v SK_EFT_Hawking" not in startup
    assert "no extra provider worktree" in startup


def test_managed_harness_launch_is_not_generic_cwd_or_unconditional_restart():
    text = (ROOT / "docs/dev-loops/HARNESS_GUIDE.md").read_text()
    assert "Managed Lean roles are different" in text
    assert "actually verified native launch folder" in text
    assert "skill path does not establish native MCP registration or a lease" in text
    assert "Run `supervisor stop && supervisor start` after any such edit" not in text
    assert "Never restart from a worker" in text.replace("Never\nrestart", "Never restart")
