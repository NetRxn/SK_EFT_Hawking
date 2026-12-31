# Parallel Lean development — persistent worktree slots (per-worker LSP)

Loaded on demand when a `/goal` proof program **branches into independent sub-chains** and the `lead`
wants to fan bricks out. (A tightly-coupled single-file chain stays **solo** with one fast MCP — fan out
only when the DAG has genuinely branched.)

Ordinary non-Lean workers use the provider's ordinary isolated Git worktree
or another explicitly assigned research checkout when appropriate. The lead
verifies its actual absolute root, base and file scope. A worktree name or an
Agent call does not establish isolation. Ordinary worktrees are not Lean
slots: no independent Lean service, scratch Lean cache copy or numbered slot.

For managed public Lean proof work there are exactly three persistent physical
slots, shared under ADR-008. A lead checks the selected primary and actual
inventory, current base/toolchain/epoch, leases, locks, role-native client and
matching endpoint. No extra provider worktree wrapping a leased slot.
Do not treat a plan's slot candidate or a connected MCP registration as authority.

| Slot | Native Claude role | Matching endpoint |
|---|---|---|
| wt1 | `skeft-qa:lean-worker-wt1` | `mcp__skeft_wt1__*` |
| wt2 | `skeft-qa:lean-worker-wt2` | `mcp__skeft_wt2__*` |
| wt3 | `skeft-qa:lean-worker-wt3` | `mcp__skeft_wt3__*` |

The existing operator guide owns setup, selected roots, predicates and command
syntax. Use the reviewed installed plugin from the actual native launch
folder, not a stale cached role. A host operator must authorize local native
commissioning; in a hosted environment do not assume laptop endpoints or
leases are available.

## Lead's flow (per independent sub-chain)

1. From the registered primary use `.venv/bin/python scripts/slotctl.py`
   (shortened to `slotctl` below). Check `status --json`, `doctor --json` and
   `pending` at startup. Immediately before dispatch, acquire a slot for the
   actual client, stable team and real session owner. Prefer `--slot any` when
   flexible. Prepare the granted number. Check the ACTIVE lease, role/client, owner, exact path,
   branch and base SHA, toolchain, successful-build epoch and endpoint. Never
   reset a dirty, foreign-owned, stale or quarantined slot or copy caches by hand.
2. Select the fixed slot-specific native worker role above. Supply the absolute
   assigned worktree, slot, live lease file path and status receipt, owner evidence,
   base and prepared epoch, actual epoch file/fingerprint and assigned worktree
   toolchain file as separate pin evidence, endpoint name plus actual registered
   URL/client receipt, owned paths, references and acceptance.
   No provider worktree isolation around the leased slot. Verify actual native
   tool registration; a wrong root, missing tool or stale lease stops dispatch.
   The worker reads the live lease and compares the assignment before any proof
   or edit. It has no Bash, Git, Skill, Agent, other-slot or `lean_build` tools.
3. The lead owns heartbeat during the assignment. The worker verifies its
   assigned proof via matching MCP tools, returns changed paths and evidence,
   and never stages or commits. The lead verifies the diff and scoped paths,
   then commits under the ACTIVE lease. Release clean no-change work directly.
4. Use clean linear proof commits adding or editing regular `lean/**/*.lean`
   files. Exclude hidden paths and lakefiles. Only the owner runs
   `slotctl ready --slot N` then `slotctl handback --slot N`. Record the
   full receipt and evidence on the owning issue. The controller verifies retention and
   restores the original slot and cache before releasing the number. It leaves
   `main`, peer work, remote refs and build epochs unchanged. Other eligible
   work can proceed during review.
5. Check `slotctl pending` before publication for retained refs outside local
   `main`. The lead owns the clean candidate, scoped gate, independent review,
   authoritative build and guarded publication. Preserve the exact result
   ref and SHA through integration. Verify published containment
   and guarded refresh. For an explicit handoff record the issue, exact refs,
   verification scope and next action.

If `HANDING_BACK` is interrupted, the same owner retries `slotctl handback --slot N`.
If ownership is lost, follow the operator guide for verified stale recovery.
Preserve holds, quarantines and unexpected state. Local `absorb` is exceptional
and may be held by conflicting live peers. No raw Git integration or replacement instance.

The lead's controller and endpoint admission, role tool allowlist, and source
scope review are distinct controls. A file-tool allowlist is not an OS sandbox.
Before authorized native production work, prove a no-change positive and adverse
canary at the actual launch root: wrong/extra worktree, absent or wrong client
lease, incorrect role/endpoint and denied shell/build/controller/other-slot
tools; successful bounded assigned diagnostics, then clean owner handback and
post-release refusal. Do not test against another owner's lease. The current
operator guide governs the exact controller commands and qualification.

## ⛔ Build concurrency: the LEAD owns `lake build`. Workers do not. (binding)

Slot isolation is about **correctness** — each slot has its own `.lake`, so a slot build can't corrupt
main's. It buys you nothing on **contention**: Lake defaults to one job per core, so every slot that
builds tries to take the whole machine.

Measured 2026-07-28 on a 16-core box: three workers building concurrently pushed the lead's pre-commit
hook — ~15 s solo, ~90 % user-CPU — past **10 minutes**, and the lead started backgrounding its commits
to keep moving. Nothing was broken; the machine was oversubscribed, and the cost landed squarely on the
serialized process that gates everyone. It also reads exactly like a broken toolchain, so it burns
diagnosis time before anyone suspects load.

**The contract:**
- **Workers run no builds.** Their gate is `lean_diagnostic_messages` + `lean_goal` + `lean_verify` —
  per-file, near-free, and sufficient for "does this elaborate / close / stay kernel-pure". This is
  written into the fixed slot worker profiles as a binding rule; **say it again in the dispatch brief** if a
  worker is likely to add a module.
- **The lead runs the authoritative gate through the selected controller and existing verification lane**, which publishes the epoch the next preparation installs. That is the run that counts; a slot's green build
  proves nothing about `main`.
- **A worker that needs a NEW module importable reports the module name; the lead builds it.** There is
  no worker-side build, capped or otherwise.

  ⚠️ **Lake has no job cap.** There is no `-j`, `--jobs`, `--threads`, `-K` key or lakefile
  field for parallelism, and Lake has no scheduler of its own: it spawns build jobs onto the
  Lean task-manager pool, sized by `get_lean_num_threads()` — one per logical core by default.
  A single-module build is far cheaper than the bare target but is still unbounded, which is why
  it is not delegable.

  `LEAN_NUM_THREADS` is the only lever, and it is soft, not a `make -j`: a blocked pooled
  worker raises the ceiling, `Task.Priority.dedicated` bypasses the pool, and Lake does not
  override it for child processes, so it bounds Lake's pool and each child `lean`'s pool.
  Measure before relying on it.

  **One build at a time, run by the lead, is the stronger guarantee and the primary control.**

**Layered enforcement, not prose alone:** `lean_build` is absent from the endpoint's tool list
server-side; a `PreToolUse(Bash)` guard denies `lake build|clean|update`, cache mutation and
integration commands including `slotctl handback` to subagents (never to the lead).
Controller locks serialize integration. A cross-client test
asserts both deny the same command set.

> **Maintainer caveat (do not regress):** a worker's slot commit depends on `scripts/pre-commit-sync.sh`
> detecting a worktree (`git rev-parse --git-dir` ≠ `--git-common-dir`, env-resolved so it survives the shared
> hook's `cd` to main) and **skipping** the main-oriented sync gate — the pure-bash leak-guard still runs. Do
> **not** make that gate always-run: in a worktree it stitches a cloned dependency's top-level `.github/*`
> blobs (absent from SK's object store) into the slot's commit tree → `invalid object … Error building trees`,
> blocking every slot commit.
