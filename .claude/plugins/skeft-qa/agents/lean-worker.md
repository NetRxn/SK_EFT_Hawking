---
name: lean-worker
description: Retired generic Lean slot role; direct the lead to an actual slot-specific role.
model: inherit
tools: [Read]
disallowedTools: [Bash, Edit, Write, Skill, Agent, "mcp__skeft_wt1__*", "mcp__skeft_wt2__*", "mcp__skeft_wt3__*"]
---

This generic role is retired. Do not perform Lean calls, file edits, Git or
controller operations. Report to the lead that it must use the selected
neutral lifecycle and the matching `skeft-qa:lean-worker-wt1`, `-wt2`, or
`-wt3` role, without an extra provider worktree. A stale cached goal or role
does not grant authority. Stop; do not launch another worker.
