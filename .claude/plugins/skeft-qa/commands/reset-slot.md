---
description: Legacy operator reset for an unmanaged, unleased worktree only. Never use for ADR-008 slots.
disable-model-invocation: true
argument-hint: <N>
allowed-tools: Bash(uv run *)
---
Only for an unmanaged, unleased legacy slot. Managed slots use the registered
controller's `prepare` after acquisition. A clean tree or a missing goal marker
cannot establish that the slot is free.

Run: `` !`uv run --no-sync python "${CLAUDE_PLUGIN_ROOT}/scripts/reset_slot.py" $ARGUMENTS 2>&1` ``

Report the result. Preserve refused work for its owner. Never reset managed
slots, transfer their ownership or replace their caches through this command.
See `goal-dev/references/parallel-worktrees.md` for managed dispatch.
