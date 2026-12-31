# Lean-slot operator guide

[ADR-008](../adrs/ADR-008-shared-lean-slot-control-plane.md) defines the normative design.
This guide is the operator's copy for the shared three-slot control plane, which **Codex and
Claude Code both use**. A slot may be driven by either client, never by two writers at once.

Follow the host's current authorization first. In a managed workspace,
resolve the public primary via `.lean-coordinators/public-primary.json` and
`live-checkouts.json`. Run the examples there with that project's managed
Python 3.14 or newer. Never sync an environment during a lease.
Read `lean/lean-toolchain`, `lean/lakefile.toml` and `lean/lake-manifest.json`
in the selected primary. Verify the marker and resolved Mathlib, PhysLib and REPL
revisions as one qualified set. The REPL tag can differ from the Lean release.
After a profile or hook change, verify that launch and selected copies agree.
Regenerate configuration at an approved idle boundary and check the effective
role and tools in the actual client. Stop on a mismatched profile, failed
required check or refusal. Leave trust and permissions unchanged.

In native Codex, a named worker can inherit the lead's MCP catalog. Seeing
other numbers confers no assignment. Require the correct role, ACTIVE lease,
absolute worktree, assigned packet, successful dispatch check and a real
diagnostic on the matching endpoint before editing. Use only that endpoint.
Do not test access to a sibling. The worker must follow all command restrictions
whether or not the client applies an additional shell guard. Record observed
hook delivery separately from a policy replay. The checked CLI below has its
own mandatory preflight.

---

## Controller verification

For either client or standalone operation, use `uv run python scripts/verify_scope.py`
for local edits and `--merge-gate --since origin/main` on the clean integrated
candidate. Review `--plan` first. Both select required scenarios by changed path.
Routine controller feedback targets 30 seconds and has a hard ceiling of
60 seconds. Measure elapsed time from startup through teardown, including
required retries. A run over 60 seconds misses the budget even if tests pass.
Investigate overruns without skipping required checks. Report explicit extended
qualification and merge checks separately.

For a controller regression, test the decision at its source. Use the
temporary inventory for configuration and endpoint policy. Reserve linked
worktrees for behavior that depends on Git. Test role identity at the
boundary where it is read or persisted. Avoid multiplying independent
faults by role aliases. Use actual lead sessions for deployment acceptance.

Put ordinary command regressions in `test_lean_slot_admission_cli.py`.
Keep managed publication and pin checks in `test_lean_slot_admission_freshness.py`.
Changes to a large test module give partial feedback during iteration and
require that module at merge. Only changes to `tests/lean_slot_fixtures.py`
require all controller consumers. Compiler, checkout and provider tests
remain separately selected and are included in the full slots profile.
This can take many minutes. Review `--merge-gate --since origin/main --plan`
and add `--qualify-slot-fixtures` to execute that gate when indicated.
Without the flag the expanded gate stops before running any command.

For changes to the interaction of admission, handback and publication, also
exercise repeated mixed waves in disposable repositories from the candidate.

```bash
uv run python -m pytest -q -m '' -p scripts.merge_pytest tests/test_lean_slot_handback_waves.py
```

Use `uv run python scripts/verify_scope.py --profile slots` for the complete
controller matrix, including those waves. On a managed host, the slots profile,
edits to `tests/test_public_primary_guard.py` and merge or full gates accept
`--workspace /absolute/path/to/workspace` to supply read-only context to
the live MCP classification test. It validates the registration and inventory.
A standalone run missing the live configuration leaves that check unmeasured
and cannot pass complete qualification. Expand coverage for new behavior,
uncertain impact or regressions under ADR-018. Live acceptance and deployment
remain separate.

## Host requirements — read this before a full swarm

A slot swarm is bounded by kernel resources, not only by the heavy-backend semaphore. Each
Lean server memory-maps thousands of `.olean` files across Mathlib and its dependencies, and a
full swarm does that in three slots simultaneously. Exhausting the host's file/vnode table
produces `ENFILE` ("Too many open files in system"), which halts unrelated work and reads
exactly like a broken toolchain — the failure this control plane's lifecycle rules exist to
prevent.

`slotctl doctor` reports the declared limits for the platform it is running on:

```bash
.venv/bin/python scripts/slotctl.py doctor
```

A shortfall is reported with the exact command to run, e.g. on macOS:

```bash
sudo sysctl -w kern.maxvnodes=1048576
```

### Why this needs a boot-time job, not just the command above

`sysctl -w` writes to the **running kernel only**. It does not persist: the next reboot
silently restores the platform default, which was adequate for one slot and is not for three.
Nothing warns you — the swarm simply starts failing at a moment you did not choose.

⚠️ **`/etc/sysctl.conf` is not reliably honored on modern macOS.** Do not use it. The
supported mechanism is a `LaunchDaemon`, which runs as root at boot:

```bash
sudo tee /Library/LaunchDaemons/local.leanslots.maxvnodes.plist >/dev/null <<'PLIST'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
  <key>Label</key><string>local.leanslots.maxvnodes</string>
  <key>ProgramArguments</key>
  <array>
    <string>/usr/sbin/sysctl</string>
    <string>-w</string>
    <string>kern.maxvnodes=1048576</string>
  </array>
  <key>RunAtLoad</key><true/>
</dict>
</plist>
PLIST
```

Then set ownership and load it:

```bash
sudo chown root:wheel /Library/LaunchDaemons/local.leanslots.maxvnodes.plist && sudo chmod 644 /Library/LaunchDaemons/local.leanslots.maxvnodes.plist && sudo launchctl load -w /Library/LaunchDaemons/local.leanslots.maxvnodes.plist
```

**Why the ownership and mode matter.** `launchd` runs daemons in `/Library/LaunchDaemons` as
**root**. It therefore refuses to load a plist that any non-root user could modify — otherwise
an unprivileged edit would become root-privileged execution at boot. `root:wheel` with mode
`644` means only root can write it, while anyone may read it. A plist owned by your user
account, or group/world-writable, is rejected, and the usual symptom is that it silently never
runs. `-w` marks it enabled persistently.

Verify after the next reboot:

```bash
sysctl -n kern.maxvnodes
```

To remove it: `sudo launchctl unload -w /Library/LaunchDaemons/local.leanslots.maxvnodes.plist`
and delete the file.

### Other machines, other platforms

**This is a public repository, and the value above is right for one workstation, not for
every host.** The requirement is declared data, not code, in `config/lean-slots.public.json`:

```json
"host_limits": [
  {"platform": "Darwin", "sysctl": "kern.maxvnodes", "minimum": 1048576,
   "why": "...", "remedy": "sudo sysctl -w kern.maxvnodes=1048576"}
]
```

How it adapts:

| situation | behavior |
|---|---|
| Platform has **no** declared entry (e.g. a Linux VM) | **Passes.** Linux has no vnode ceiling; a macOS requirement must never fail a clone elsewhere. |
| Knob is declared but the running kernel does not expose it | **Passes.** Absent is not misconfigured. |
| You want a different value | Edit `minimum`. The remedy command is rederived from it, so the two cannot drift — a hand-written `remedy` naming a stale value is discarded rather than printed. |
| You want no host check at all | Export `LEAN_SLOT_SKIP_HOST_LIMITS=1`. Opting a machine out needs **no repository diff**. |

Entries are keyed by `platform.system()` (`Darwin`, `Linux`, …), so a Linux host is configured
by adding a `Linux` entry. There the analogous pressure is on file descriptors rather than
vnodes — `fs.file-max` system-wide, plus the per-process `RLIMIT_NOFILE` that `ulimit -n`
reports, which a LaunchDaemon equivalent (a `systemd` unit or `/etc/security/limits.d` entry)
would set. Measure on the target host before declaring a number; do not copy this one.

Scale the value with **concurrent slots**, not with repository size: the load is per live Lean
server, and the semaphore caps that at three.

### Lean version check

`scripts/lean_version_check.py` compares every live checkout with the Lean version pinned on
`origin/main`, as last fetched in the primary. It looks at each `lean-toolchain`, the version
stamped in all of the checkout's own compiled files and in one file from each package, and the
Lean servers, processes and slot ports in the workspace. It reads only, and never fetches or
builds.

`.lean-coordinators/live-checkouts.json` lists the live checkouts as glob patterns relative to
the workspace. Add a checkout when it comes into use and remove it when it is retired. A pattern
that matches nothing fails, and a checkout that is not listed is not checked. Exit 1 means drift
or something that could not be read. Exit 2 means the workspace records themselves are missing or
invalid. An installed plugin that differs from `origin/main` is a warning.

Merge gates run it after any build step. There only the candidate can fail, judged by its own
pin, so a toolchain change can be verified before it lands. A candidate on another version, and
drift in any other checkout, are warnings. Missing or invalid workspace records still stop a gate.

---

## One-time activation

From the primary `SK_EFT_Hawking` checkout — **always the primary**, never a worktree.
`slotctl` resolves its inventory, state root and lease directory from the checkout that holds the
script, so running a slot's copy addresses a different control plane and reports every
slot `FREE`.

In a managed workspace (a parent folder contains `.lean-coordinators/`), the primary is the
checkout named by `.lean-coordinators/public-primary.json`:

```json
{"coordinator": "<folder under .lean-coordinators>", "toolchain": "<lean-toolchain text>"}
```

From any other checkout, or from the primary when its `lean-toolchain` differs from that file,
`slotctl` refuses every command that changes slots, supervisors, sessions, client configuration
or dispatches a worker, including authoritative `build`. An inventory or state directory that
belongs to another checkout is refused too. Matching the toolchain does not authorize a sibling
checkout to build or run a merge gate there. `status`, `doctor`, `dispatch-check` and `supervisor status` are inspection paths.
Managed runtime start/stop (including the legacy supervisor start/stop spelling) must use the selected primary. If the file is missing or invalid, changes are refused in
every checkout of that workspace. An independently prepared standalone environment without a
managed-workspace registry retains its ordinary ADR-008 workflow; it is not a second primary of
the managed workspace.

For a toolchain change, qualify the candidate before changing any selector.
Follow the host's coordinated upgrade procedure. Drain leases, fence publication,
validate the paired transition and preserve rollback evidence. Only the designated
operator may change selectors as part of that procedure. The primary accepts no changes in between.

```bash
.venv/bin/python scripts/slotctl.py config render --scope both          # Codex
.venv/bin/python scripts/slotctl.py config render --client claude       # Claude
.venv/bin/python scripts/slotctl.py lifecycle status  # managed workspace; passive
# A managed acquire wakes the pair; optional start for commissioning:
.venv/bin/python scripts/slotctl.py lifecycle start
.venv/bin/python scripts/slotctl.py doctor
```

The active workstation inventory uses `server.client_auth = "trusted-local"`: the MCP front
doors bind only to `127.0.0.1`, so a normal launch of either client needs no token or shell
bootstrap. Lease state, repository/worktree/endpoint identity, the no-build policy, and the
global backend limit remain enforced.

**Claude** entries are written into the workspace `.mcp.json` as a named block: the renderer
adds `skeft_wt{1,2,3}` (HTTP), removes the legacy per-slot stdio servers, and leaves every
other project's servers untouched in their original order. The pre-activation block is
snapshotted **once** and restored by `config render --client claude --rollback`, which is the
supported way back to the legacy stdio path.

**Codex** configuration is gitignored. The renderer targets this repository
and, for workspace scope, its immediate parent. Check the actual destinations.
A nested primary does not update the native launch folder automatically. `config render` refuses to overwrite a locally modified generated file unless `--force`
is explicit.

Bearer authentication is banked for a future shared-user deployment. To use it, select
`server.client_auth = "bearer"` in that deployment's inventory, render configuration, and run
`eval "$(.venv/bin/python scripts/slotctl.py session env --client codex --rotate-token)"` in the
launching shell. Token rotation is invalid in trusted-local mode and must never occur while
leases are active.

Changing `server.client_auth` — **or editing `scripts/slotctl.py` or anything under `scripts/lean_slots/`** — requires
a front-door restart at a verified idle boundary so the proxies and runtime load the new code:
`lifecycle stop`, then `lifecycle start` in a managed workspace (standalone: `supervisor stop`, then `supervisor start`). The supervisor fingerprints the loaded proxy implementation and inventory,
so a plain `supervisor start` fails closed rather than silently reusing stale policy.

⚠️ A proxy running stale code is reported by `doctor` as `proxy=False` **while its port is
still open and serving**. If a `prepare` fails with an unhealthy proxy, restart the supervisor
before investigating anything else.

**Restart the client after the first render** so the endpoints attach — MCP servers are
attached at session start, and for Claude the plugin cache is a content-hashed snapshot, so a
restart is what activates both.

---

## Per-task orchestrator flow

**The lease lifecycle is drivable from inside a live orchestrator session.** Acquire,
prepare, dispatch, handback, absorb and release require no per-task model-session restart once the front
doors were attached. In a dormant managed workspace `slotctl acquire` first wakes the pair;
launch the actual MCP worker after acquisition/prepare. An already-running client that failed
to attach while the endpoint was dormant may need to reconnect or start its worker after wake.
There is deliberately no resident listener to wake a dormant raw HTTP/MCP request.

This was not always true, and the history is worth one line because the fix generalises. Until
2026-08-15 the front door answered `initialize` without minting an `Mcp-Session-Id`, so a client
that attached to an idle slot held no session any later backend had issued, and every call
returned `MCP error -32602` for the life of that session. The guide used to tell you to acquire
and prepare *before* starting the client. That was a workaround for our own defect written up as
an operating rule; [ADR-008 S-Q](../adrs/ADR-008-shared-lean-slot-control-plane.md) fixed the
proxy instead, and the rule is retired. **Do not reinstate it.**

Changing *which endpoints exist* by adding or removing a slot in `.mcp.json` via
`config render` still requires client reconnect/restart. So does a client that cannot restore
an attachment after a runtime-dormant interval. If the orchestrator itself cannot launch
with dormant MCP ports configured, drive acquisition from the independent neutral CLI first,
then launch the actual worker. Never assume a provider reconnects automatically without a live check.

⚠️ **The port trap, which produced two independent wrong diagnoses in one session.** The client
config points at the **proxy** (`127.0.0.1:876N`); the lean-lsp backend listens on `1876N`.
Probing the backend directly returns `401 invalid_token`, which reads like a lease rejection and
is only the backend refusing a direct connection. Diagnose against the proxy port, and include
the `?client=<name>` query hint — under `trusted-local` auth that hint *is* the client identity,
so a probe without it is unauthenticated by construction.

Use the actual authorized client, team and session identity. The endpoints are **lease-gated**: every
tool call is rejected unless the slot holds an `ACTIVE` lease whose `client` matches the one in
the endpoint URL. A dispatch without a lease yields a connected server whose every call fails
closed.

```bash
# Acquire and prepare IMMEDIATELY before dispatching this slot's worker, per task,
# never as a batch up front — a slot prepared early goes stale when main advances.
.venv/bin/python scripts/slotctl.py acquire --slot 2 --client codex --team codex --base-ref main --wait-seconds 60
.venv/bin/python scripts/slotctl.py prepare --slot 2

# Dispatch skeft-qa:lean-worker-wt2 (Claude) or lean_wt2_worker (Codex),
# without additional provider worktree isolation, using mcp__skeft_wt2__*.
# Native Claude worker returns scoped changes; the authorized lead commits.
# Ordinary provider worktrees are separate, never additional Lean instances.
# with its exact absolute worktree path and one bounded task.
# A worker running longer than the lease timeout (900s in the shipped inventory)
# needs its heartbeat refreshed by the LEAD — workers do not touch the controller:
.venv/bin/python scripts/slotctl.py heartbeat --slot 2

# After the worker commits and reports success:
.venv/bin/python scripts/slotctl.py ready  --slot 2
.venv/bin/python scripts/slotctl.py handback --slot 2
.venv/bin/python scripts/slotctl.py pending
```

`prepare` fast-forwards a clean ancestral worktree to the base. It refuses
to overwrite ignored files on incoming paths. Keep lead notebooks and
research inputs at their original locations. Resolve the exact sources
before dispatch and pass read-only references to the worker. An absent
ignored file in a worker checkout does not establish that it is missing
from the original research checkout. Preparation installs a `.lake` matching the published
successful-build epoch — a stronger freshness predicate than the HEAD stamp it replaced.

Reserve `absorb` for explicit local integration. Each member of a same-role
local batch must use `ready --slot N --local-integration`. Never mix a
rolling READY result into such a batch. It performs ancestry audit, orchestrator-only rebase when
required, fast-forward, authoritative build, epoch publication, cache rewarm, and release. It
never cherry-picks, and it quarantines rather than discards work on any unexpected state.

For a no-change task, use `release` after confirming the worktree is clean with no unabsorbed
commits:

```bash
.venv/bin/python scripts/slotctl.py release --slot 2
```

On managed hosts, an unrelated preparation can briefly hold the lifecycle
lock during clean return. A successful release still frees the number.
The existing runtime retries retirement of an owned surplus backend on its
next observation after contention clears. It rechecks the lease under lock.
Check status before any recovery and never stop a process manually.

An explicitly resolved quarantine may also be released by its owning session once the worktree
is clean and its HEAD is contained in the base. The controller never resets or deletes
quarantined work.

A fixed number is immediate by default. The example uses a bounded
`--wait-seconds 60` for ordinary contention. `--slot any` defaults to 300
seconds and the maximum wait is 900. Waiting requires `--team` or
`LEAN_SLOT_TEAM`. Use one stable label per authorized team and the real
session owner for each lease. A flexible request can rematch another eligible number on a known
local refusal before mutation. Global holds still stop it. Recheck status, doctor, ownership and eligibility before a bounded
retry on a verified number. Never retry through a hold or quarantine.

For a policy change, update the SHA-256 of the hook in all three profile
commands together. A mismatched launch copy must stop before executing policy.

Before advancing a shared dependency, check for active dependent work.
Coordinate handback order so dependent results can be verified against
their original pin. An unpublished primary may hold further admissions
even after a successful build. Preserve existing leases and checkpoints.

### Concurrent preparation

Distinct owners can acquire free slots independently. The shared endpoint lifecycle
serializes `prepare` through successful `ACTIVE` publication; the authoritative-build
lock protects the primary cache while it is copied, and the integration lock prevents
`absorb` from advancing primary during preparation. An `absorb` denied by the
integration lock before mutation remains `READY_TO_ABSORB` for owner retry. If `prepare` reports
`already locked` and `remains ACQUIRED`, the same lease owner retries `prepare`
when the lock is released, rather than releasing or reacquiring the lease. A
retry rechecks owner, clean contained worktree, base, paired dependency and build
epoch. Do not dispatch until `ACTIVE`; the controller does not remove a competing
lock, even when its owner metadata is not yet visible. A failure after admission
and mutation remains fail-closed, not a contention retry.

### Resource-scoped holds and gate parallelism

A lead deferring its own tests during a merge gate is not a reservation of the
whole host or of otherwise eligible slots. A hold names the actual resource
(e.g., a slot pair, shared mutation lock or build cache, timing-sensitive gate,
or measured CPU/memory pressure), its owner, reason and release condition.
An explicit coordinated transition fence still applies to every operation
within its scope. A free slot alone is not evidence of safe admission.

Before dispatch, the lead checks the current selected controller, lease and
lock state, pinned base/dependency and matching successful epoch, and actual
host headroom and gate isolation. When an independent slot is eligible, use
normal controller admission and a bounded matching MCP proof check even if
a separate gate is running, provided the check does not consume reserved
resources or compromise the gate's correctness. A gate requiring exclusive
host resources or timing measurements may genuinely require serialization.
Do not start a competing heavy build or full gate, force freshness or restart
shared services under an active conflicting hold. The existing controller
exclusions and gate requirements are unchanged.

If contention is real, preserve owned leases and pinned work, continue
independent work and recheck promptly at the actual release or with a short
bounded retry if that signal is unavailable. Avoid arbitrary 30-minute
sleeps, duplicate timers and peer acknowledgement as prerequisites for
independently safe work. Recheck live state before admission; no stale
announcement or elapsed timer grants authority to bypass a lock or fence.

### Dispatch preflight: confirm the live slot, not cached descriptions

From the **assigned public primary checkout**, use its Python 3.14 environment,
not the system `python3`:

```bash
primary="$(pwd -P)"   # run from the primary path supplied by the orchestrator
test "$(git rev-parse --show-toplevel)" = "$primary" || exit 1
py="$primary/.venv/bin/python"
"$py" -c 'import sys, tomllib; sys.exit(sys.version_info < (3, 14))' || exit 1
"$py" scripts/slotctl.py status --json || exit 1
"$py" scripts/slotctl.py doctor --json
```

Use the same deterministic packet check that the checked launcher uses:

```bash
"$py" -B scripts/slotctl.py dispatch-check --slot "$slot" --packet "$packet"
```

A public Codex dispatch packet is an exact JSON object with these fields; save
one packet per assignment using the **returned** ACTIVE lease from `prepare`,
not a remembered checkout or a regenerated packet at worker startup.

| Field | Source |
| --- | --- |
| `schema_version` | Integer `1` |
| `slot`, `repo_role`, `client` | Lease values: slot 1–3, public, Codex |
| `primary` | Absolute assigned primary Git root |
| `worktree`, `base_ref`, `base_sha`, `endpoint`, `prepared_at` | Exact ACTIVE lease fields of the same name |
| `epoch` | Lease's `prepared_epoch` |
| `toolchain` | Pinned Lean toolchain read from the assigned worktree |

The checker verifies the packet, live lease, Git base/branch, worktree toolchain,
published epoch without modifying the lease, doing a build or running a proof.
The launcher additionally verifies owned processes and healthy ports before
starting Codex. The read-only worker check does not require host process
inspection; its first real Lean diagnostic on the named endpoint must succeed
before editing. Do not use MCP initialization or cached descriptions as proof
of backend health.

### Checked Codex CLI dispatch

From the assigned primary, after the lead acquires and prepares the slot, use
the checked launcher instead of calling `codex exec` directly:

```bash
"$py" -B scripts/slotctl.py dispatch --packet "$packet" --task "$task_file" \
  --launch-root "$existing_codex_launch_root" > "$SCRATCH/codex_$slug.md"
```

The assigned worktree is the child working directory. The launcher must
verify the assigned worker policy and effective endpoint isolation, including
any additional endpoint families visible from a composed launch. Refuse
missing or untrusted policy without editing trust or running raw exec.
The launch root must already load the matching public MCP registration; it can
be the existing trusted public checkout even when the assigned controller
primary is elsewhere. The launcher never changes trust and closes stdin for
the child. The task file is a single task prompt, not a shell command. Read-only
is the default; `--write-worktree` is allowed only if the assigned worktree is
itself already a usable Codex launch root so the writable current directory is
not a primary checkout. The native worker profile also calls `dispatch-check`
before its first Lean call or edit. A direct Desktop or third-party spawn
bypasses the launcher's deterministic admission; use the checked CLI path
when that admission is required. Neither preflight is atomic with subsequent
calls: the lead retains lease ownership, the worker stops on changed state,
and the live MCP lease gate still governs dispatch.

A raw transcript is 1–2 MB and must never be read into the lead's context;
harvest the deliverable mechanically with `scripts/codex_dossier.py harvest`,
per the codex-dossier protocol.

The endpoints are identical for both clients — only `?client=` and the lease's `client` field
differ. A Codex worker on a slot leased to Claude is refused at dispatch, and vice versa.

---

## Recovery and diagnostics

```bash
.venv/bin/python scripts/slotctl.py status
.venv/bin/python scripts/slotctl.py status --json
.venv/bin/python scripts/slotctl.py doctor
.venv/bin/python scripts/slotctl.py reclaim --slot 2
.venv/bin/python scripts/slotctl.py supervisor status
```

Heartbeat expiry or a dead owner never authorizes deleting work. Verified
stale reclaim can complete only an already recorded HANDING_BACK intent
under the original retention and pin checks. Unavailable process evidence
requires stopping. Outside that recovery, Dirty files or unabsorbed
commits move the slot to `QUARANTINED`; resolve them deliberately in the named worktree and
rerun diagnostics.

Leases are owned by the driving **session**, not by the shell that ran `acquire` — resolved
from `LEAN_SLOT_OWNER_SESSION` if set, else the client's own session variable, else a verified
parent PID. Reclaiming a stale session-owned lease requires `--confirm-owner-gone` after the
operator verifies that session has ended, and the heartbeat threshold still applies.

⚠️ **A slot number is workspace-wide capacity, not per-client.** A slot held by another
repository against the same number — including a downstream/private overlay — is unavailable
here, and the public controller refuses to reclaim it on repository-role mismatch. That is
correct: quarantine is fail-closed by design. Capacity returns when its owner resolves it.

The shared runtime state defaults to `<workspace>/.lean-slots/` and may be overridden for tests
or alternate layouts with `LEAN_SLOT_STATE_DIR`.

## Cross-checkout heavy operations

Participating heavy operations under the same OS user on a host contend on
`/var/tmp/skeft-lean-heavy-<uid>.lock` independently of checkout or inventory.
The authoritative build, prepare/cache replacement, handback with cache
restoration, absorb, actual freshness
refresh, dependency extraction, independent generated graph parity extraction,
direct validation build and AxiomAudit take admission automatically at their
heavy subprocess boundaries. The independent cold/warm extraction regression
and small-project compile/extract tests take it per actual subprocess as well,
not around pytest.
For a scratch raw build or assembly that has no automatic admission, from its
intended working directory run, for example:

```sh
/path/to/checkout/.venv/bin/python /path/to/checkout/scripts/lean_heavy.py -- lake build
```

Use this only for a known foreground command. Every unfinished descendant must
stay in the runner's original POSIX process group, **or** the foreground command
must wait until all work in other groups or sessions has stopped before returning.
The runner observes its original group, not the process tree, the session, or the
host. `setpgid` can create another group in the same session; `setsid` creates a
different session. Neither is observed by the original-group check. An ordinary
exit releases admission only when the original group is gone; direct or
shell-translated signal exits, timeouts, surviving original groups or uncertain
group observations retain it. This is a cooperative contract, not enforcement
against arbitrary scripts. Do not wrap
`slotctl build`, `slotctl handback`, `slotctl absorb`, `slotctl freshness`, the dependency extractor,
`verify_generated.py --graph`, direct validation build/AxiomAudit, or an entire
`verify_scope` or pytest command: guarded child operations would reacquire
and fail. Unwrapped raw Lake/assembly, direct extractor Lean invocations, old
checkouts and pre-commit hooks are **not** intercepted. This admission is not a
worker lease, and it does not grant workers or non-selected managed checkouts permission to start
builds. It does not replace project locks, primary selection, verification, or the existing
managed-host idle check.

The configured public build (`lake build SKEFTHawking.ExtractDeps`), cache copy
(`cp -c -R`), and actual extraction (`lake env lean --run SKEFTHawking/ExtractDeps.lean`)
are direct foreground argv, not background shell dispatch. The historical upstream
[Lean v4.36.0 process API](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/System/IO.lean)
defaults `SpawnArgs.setsid` to false; Lake's
[env and build handlers](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Main.lean)
wait for the command/build, and its
[standard process helper](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Util/Proc.lean)
uses the blocking output API. These prior checks do not establish the current 4.37.1 pin,
workstation binary, external compiler, custom package scripts or arbitrary
scratch assembly. Verify the actual command before admitting it.
The separate generated graph parity extraction in `verify_generated.py --graph`
still uses its independent scratch `lake env`/exec path. The heavy admission
guards the actual fresh extraction; a busy/uncertain attempt cannot substitute
the stored graph. The direct validation build and AxiomAudit also guard their
launches independently; contention/interruption is an unmeasured failure, not
an optional-toolchain skip or a cacheable PASS. The unchanged commit hook and
other unwrapped commands still require explicit coordination or a reviewed
compatible foreground wrapper; do not assume starting a verification scope
makes all its subprocesses participate.

Busy returns promptly and non-green; retry the same authorized operation after
the holder releases. No automatic takeover, including a missing owner record.
For a stranded lock, an operator must inspect its owner metadata, verify the
owner and all children are quiescent, and exclude concurrent acquisitions before
removing the metadata and then the directory. Never remove a foreign/live lock.
A SIGKILL or interrupted command may leave the lock deliberately. Do not use
`LEAN_SLOT_STATE_DIR` to share project locks across independent clones.

## Upstream freshness at admission and integration (ADR-008)

`slotctl freshness` reports the selected primary and any registered downstream
sibling's fetched upstream commit, check time, ahead/behind counts, changed
paths, matching build epoch, and disposition. `slotctl freshness --refresh`
attempts the same guarded operation used at managed-workspace admission and
after release/integration. The shared receipt coalesces observations for sixty
seconds; `--force-fetch` requests a fresh upstream observation. A receipt
identifies a frozen fetched snapshot, not a promise of a stationary remote.

- New managed `main` admissions check freshness automatically. Use
  `acquire --allow-pinned` only to explicitly work on a known, locally built
  snapshot when upstream is unavailable or an active lease prevents refresh.
  This is not a current-upstream claim. `prepare` still enforces the exact
  acquired commit and dependency fingerprint. Existing lease operations and
  heartbeats never fetch.
- Fast-forward only behind-only clean main primaries at a shared idle boundary.
  The controller takes its existing integration, per-slot, supervisor, and
  authoritative-build locks, and rechecks every paired inventory before
  mutation. If any live lease, lock, dirty or divergent branch, or unaccounted
  backend prevents the operation, defer without taking over another slot.
  Managed refresh also defers if a host Lean build or cache-copy process is
  observed, or the process check is unavailable.
  Public and downstream roots share one refresh operation and build lock.
- A behind-only delta consisting entirely of documentation, papers, or
  experiment records does not invalidate an otherwise matching exact local
  build epoch. Report the frozen source-equivalent snapshot; do not rewrite
  an epoch or repeatedly build merely to chase these changes. The next real
  build-affecting refresh includes those commits. Other paths are conservative.
- Controller/inventory and toolchain changes require an explicit operator
  transition, not automatic self-replacement. An offline probe reports unknown;
  a failed build reports failure and cannot publish a successful epoch for its
  target. Once safe, a subsequent request retries the current mismatch.
- The operation uses the existing authoritative build and never resets a
  worktree or copies caches from another candidate. Any external build or cache
  copy into the selected primary must take the shared authoritative-build lock;
  uncoordinated manual changes are outside the controller contract.

An admission is frozen to its observed primary SHA, matching epoch and paired
dependency at the controller authority, including direct controller calls.
The exact observed upstream refs and local epochs for the whole registered pair
are revalidated before making a current or source-equivalent claim.
Only canonical `main` is accepted in a managed workspace. Before lease
publication the controller takes integration, slot and build exclusions and
revalidates that exact snapshot. A concurrent primary or epoch change retries
without creating a lease. Explicit pinned admission records no invented
upstream SHA. Both selected coordinator markers and toolchains must agree, and direct
primary basenames must match the existing live-checkouts registration (a
static basename, not a wildcard or discovered backup).

Before absorbing a ready lease, fetch the current upstream parent. If that
parent has incoming commits, has diverged, or cannot be verified, preserve the clean READY lease and its
branch instead of integrating onto stale local main. The owner must reconcile
the branch through reviewed remote integration/rebase, using a coordinated safe
boundary for primary advancement; do not reset or reclaim the unresolved
worktree. This is an explicit handoff, not automatic divergence repair. An
ahead-only local main created by an earlier successful absorption (exact
current local epoch, known upstream ancestor) is not divergent; already-ready
parallel owners may continue normal serial absorption. New ordinary
admissions wait for publication of accepted local results through the existing
authorized Git integration path, or explicitly request a validated pinned
snapshot. The controller never pushes. Even documentation-only upstream
movement requires reconciliation before local absorption, to avoid creating a
divergent branch or dropping published documents.

**Legacy local integration with an exact identical-tree public parent.** The same READY owner may retry
ordinary `slotctl absorb --slot N` when the acquired clean public main is an
ancestor of freshly fetched upstream main with a byte-identical Git tree.
This is not the looser documentation-only source equivalence. The controller
takes the existing integration/freshness/build/host-heavy exclusions and all
three shared slot locks. The public path may begin with other independently
owned, exact clean READY_TO_ABSORB leases from the same qualified public
base, epoch, and identical-tree upstream observation only when all members
were admitted as source-equivalent-pinned, each reviewed READY commit is a
direct child of that base, and their exact file/path deltas are disjoint; ACTIVE,
ACQUIRED, downstream, unverified, changed, overlapping, merge-history or in-progress peer
leases defer handback. It advances only the invoking owner’s slot and primary,
never a peer record or worktree. Each remaining lease is handed back by its own authenticated owner through the
ordinary ahead-only serial absorption path. Each source-equivalent-pinned
public rebase whose original public upstream is a strict identical-tree descendant
first verifies a merge-tree preview preserves both exact raw
blob/mode/path deltas, then checks the actual rebased tree equals that preview
before advancing primary. A mismatch fails closed, preserving the original READY
commit identity. A known identical-tree parent
with an existing READY owner defers additional ordinary public admission to
let the outstanding batch finish. The downstream exception remains single-owner.
It retains the original READY commit and actual upstream as the two parents of
an integration commit whose tree is exactly the READY tree, recording that
identity in the existing lease before either ref moves. Refuse changed or
unknown parents, an unexpected acquired base, dirty work, or foreign ownership.
Only the original owner can retry an interrupted handback with the very same
recorded parents/tree and exact permissible branch states; the usual build,
epoch, cache and release path still qualifies the integrated commit. Never
manually clear the lease or edit its record. The isolated downstream exception additionally accepts a clean exact ancestor
whose only incoming changes are regular-file additions/updates under
experiments/ (not Git control files). A disjoint READY proof and archive delta
must have the acquired commit as the unique merge base, no path or prefix
collision, and a conflict-free Git merge-tree output whose two parent-relative
raw blob/mode/path deltas match exactly. Its full tree (including unchanged
files and directories) must also have distinct strict UTF-8 paths under
Unicode canonical normalization and case folding; incoming Git control
names are rejected case-insensitively. This is a conservative alias check,
not a general guarantee of portability across every possible filesystem. The existing durable plan records the
merged tree and exact public dependency; both actual upstreams and clean pinned
public epoch are rechecked before advancing either ref. Only this rare path
performs the extra paired remote checks. Other behind or divergent parents
retain the existing handoff rule. This controls participating host-heavy
operations via the existing shared lock, not arbitrary external Git or
unwrapped processes. This is a controller source change, not a method for
installing a new controller into an unresolved live workspace.

## Managed on-demand runtime

Both selected roles have three numbered slots **shared across the pair**, not six
independent leases. Their six fixed proxy front doors are started together when
the first legitimate `slotctl acquire` requests work or when the operator starts
them explicitly. The actual lease admission, SHA/epoch, ownership and heavy-build
checks remain unchanged. Standalone checkouts without a managed registry retain
the ordinary role-local `supervisor start/status/stop` workflow.

From either **selected** primary, use its existing native wrapper (no model or
API service is needed):

```bash
.venv/bin/python scripts/slotctl.py lifecycle status
.venv/bin/python scripts/slotctl.py lifecycle start
.venv/bin/python scripts/slotctl.py lifecycle stop
```

`status` is passive; `start` is idempotent; `stop` refuses active or pending
commands, leases, backend activity, or held controller/heavy locks. The legacy
`supervisor start` and `supervisor stop` spelling on a selected managed
primary routes to the same paired action; `supervisor status` retains the
role-specific inspection output. Do not try to start or stop only one side.
The selected inventories must use leased backend policy and each selected role
must have its own `.venv/bin/python`; the shared public controller is loaded
by the downstream role's native wrapper as before.

Warm wake reuses the cached tool surface without machine-heavy admission. The
existing cold tool harvest may briefly borrow a backend; that cold role startup
uses the existing host-heavy lock before mutation and fails closed if tools cannot
be harvested. Existing host-idle/build checks are not imposed on cached warm wake.

The short startup lock serializes concurrent first callers. A shared kernel
activity lock remains held throughout a cooperating controlled command,
including a pending acquisition; unrelated shared operations can run
concurrently subject to their existing narrower locks. Idle shutdown takes
the exclusive side and cannot pass a pending or admitted operation. A
generation receipt accounts for even brief work between observations.
**Do not unlink either persistent flock inode.** Kernel locks release on
exit or reboot; existing lease, freshness, integration, supervisor and
machine-heavy locks retain their fail-closed rules.

While active, the single paired daemon checks freshness at the existing
ten-minute cadence only while its loaded source and selected inventories still
match. A stale runtime defers rather than mutating through old code; restart at
an idle boundary. A no-demand idle grace does not continually fetch.
After two continuous hours without activity, it stops the selected known
proxies and exits, retaining caches, worktrees, epochs and state. Idle
observation is conservative to the next tick. It does not reclaim an old
lease or signal an unknown listener. A daemon loss with outstanding leases
is an abnormal recovery case, not dormancy; prove owner handback using
the existing recovery flow before restarting. The lifecycle protects
cooperating CLI operations; direct ad hoc controller calls and unwrapped
host commands are not a second operational admission path.

### Migration and rollback (operator action at a verified idle boundary)

Before activating this implementation, verify all three shared slots FREE,
both selected roles' source/epoch exact, no heavy work pending, and stop the
existing paired front doors using the previously qualified tools. Retire the
old always-on login supervisor if installed, and the old freshness
LaunchAgent. In the macOS operator's user domain, the historical freshness
label is `local.leanslots.freshness`; inspect it, then at the approved
boundary boot it out and archive the plist outside the LaunchAgents directory
so login cannot restart it. Confirm the label is absent. The old
`freshness --launch-agent` generator remains for historical rollback and is
**not installed** in on-demand mode; it does not install anything itself.
Do not alter unrelated host tuning jobs.

After reviewed exact source activation, test passive dormant status, one
native acquire/prepare/release from each selected role, concurrent demand,
idle expiry and wake again with no model service, and inspect actual CPU/RAM,
ports and processes after shutdown. Do not declare host commissioning green
without proving these on the target workstation. To roll back at a verified
idle boundary, stop the paired runtime, restore the previous reviewed source,
then restore only the archived operator-owned legacy job if needed; never run
both timers or both controller implementations.

## Managed paired-upgrade local maintenance boundary (draft)

Normal managed local mutation paths use an existing-controller-compatible
shared flock on a one-time, owner-installed `upgrade-local.lock` and durable
`upgrade-local.json` containing explicit phase, owner and generation. Missing
or malformed registration fails closed. Standalone repositories not under the
managed registry retain their existing behavior. This source performs **zero
network round trips**. Queue polling only reads the local phase; heartbeat,
prepare, ready, release and existing packet validation retain local lease checks.
Actual acquire/publication of lease, source/build/refresh/absorb/reclaim and
runtime cold wake/repair hold a shared local maintenance lock; ordinary
existing internal source/integration locks still control their respective
mutation boundaries.

The transition owner must coordinate the remote publication authority and this
local phase using exclusive maintenance arbitration. During DRAIN ordinary
new local work refuses, existing authenticated leases finish. FENCED only
explicit transition orchestration may mutate; VALIDATING only registered
owner can use controlled validation leases. Phase changes use existing runtime
exclusive activity boundary when required and nonblocking lock order; no
preemption or scheduler. A local file is not remote publication authority:
remote cooperating landers and fresh cloud dispatch must use the separately
commissioned remote exact-pair authority. Arbitrary external administrator
writes are not intercepted.

This staged source is not an activation; actual isolated host locking,
transition/rollback, normal workflow and provider acknowledgement must pass.
Do not merge or install until those gates are qualified.


For the managed downstream role, a clean registered stale public peer that is
an ancestor of the exact qualified published public main can be normalized
during the ordinary private acquire/prepare, without a second public lease
or backend. The stale-only reservation binds the peer HEAD and public epoch;
the existing prepare guards revalidate the paired published snapshot, idle
public backend and cache, clone the authoritative public cache, then
fast-forward the ancestor before ordinary private preparation. Copy precedes
the peer fast-forward so failure cannot leave a false current pin. ACTIVE
still requires exact paired pins, matching epochs and the usual private
activation. A pre-mutation failure preserves the ACQUIRED reservation for
retry/cancellation (or ordinary dead-owner reclaim if untouched); a failure after PREPARING uses the existing guarded
quarantine/recovery. No private preparation claims a new remote snapshot on
status: the downstream free-slot `peer=preparable` advisory (JSON
`paired_dependency_advisory`) describes a locally qualified ancestor, not a
lease or a proof of remote stability. `peer=pinned` means the already-current
path; `peer=unavailable` is refused. Actual stale preparation checks upstream
again under the existing admission and lifecycle guards.

## Continuous work and publication

Use the same queue, locks and roles across all leads. A flexible waiting
request can skip a typed slot-local refusal on a cleanly observed alternate
before mutation, preserving queue position and deadline. A fixed request
never substitutes a number. Global uncertainty and partial changes still stop
the request. After a committed result prefer `ready` then `handback` for
continuous work. Inspect `pending` at startup and before publication. A
retained result still needs independent verification and guarded integration.
See ADR-008, Continuous handback across independent leads.

1. Inspect `pending` from the selected primary. Agree on the issue, owner,
   scope and base. Keep long review and publication work outside leases.
2. For rolling proof work use clean linear commits adding or editing regular
   Lean source files under `lean/`, excluding hidden paths and lakefiles.
   Keep infrastructure and generated changes separate. After reviewing the
   assignment, run `ready` then `handback` on the assigned number. Record the
   returned ref, base, head, epoch, dependency and tests on the owning issue.
   The command stops the backend, restores the base and frees the number.
   A public return always restores the cache before exposing its pin. For a
   downstream return with both backend policies set to `leased`, the idle
   downstream cache is unqualified until the next prepare replaces it. An
   interrupted return or an idle backend policy requires immediate restoration.
   No handback pushes or builds.
3. Retry interrupted `HANDING_BACK` with the same owner and number. A retained
   ref alone does not prove the slot is free. Check the lease first. If the
   owner has ended, verified stale reclaim can finish the same recorded return.
   A drain permits completion. A fence or mismatch requires preserving the
   lease and evidence until the documented recovery conditions hold.
4. The returning lead owns publication or records a named handoff. Fetch
   the exact returned ref into the clean authorized integration checkout.
   Verify its head against the receipt. Incorporate current main and preserve
   result ancestry. Run the applicable authoritative build and scoped merge
   checks on the exact candidate, obtain independent review and land with
   the configured guarded merge command. Repeat verification on head, base or dependency
   movement. Preserve private material in its owning repository.
5. After landing, verify upstream containment. Run
   `freshness --refresh --force-fetch` at the safe boundary and check both
   primaries and epochs. Other owners can return results against their own
   pins during a deferral. Normal acquisition also checks freshness.
   `pending` lists results outside **local main**. It does not certify a
   remote merge, approval or a successful build. Squashes do not establish
   ancestry. Preserve and investigate any unresolved receipt.

## Publication of retained results

The worker returns scoped changes, evidence and remaining assumptions to
the lead that dispatched it, with a commit only where the worker protocol
permits. A native Claude worker returns edits. Its lead verifies and commits
them while ACTIVE. The lead checks correctness, file scope, base and pins,
runs ready and handback, and verifies the retained ref and FREE state.
The lead owns integration, independent review, the authoritative
build, PR, guarded merge and verification on main. For a combined candidate,
name one writer and record each handoff on the owning issue with exact
refs, evidence and next action. Other contributors verify their results
through containment.

A clean handback releases a number. It does not finish a research goal.
Keep related work together, heartbeat on schedule and use the shared pool
again for the next eligible task without waiting for an operator release.
While a prerequisite is in review, advance an independent part of the goal.
Do not reserve a number while waiting for review or publication.

Review and prepare candidates while other leads work. For an independently
qualified standalone or hosted **primary**, fetch the exact result from
its owning repository. A local retained ref must first be shared through
an authorized branch for remote work. From the clean candidate primary use
the owning remote and reviewed ref, for example

```bash
git fetch --no-tags "$result_source" "$result_ref"
test "$(git rev-parse FETCH_HEAD)" = "$receipt_head" || exit 1
git merge --ff-only --no-overwrite-ignore "$receipt_head"
git merge-base --is-ancestor "$receipt_head" HEAD || exit 1
```

This example assumes a fresh candidate based on the recorded main.
If main advanced or several results need combining, prepare a separate
reviewed merge preserving every parent. Recheck each retained delta, exact
base, paired dependency and tree. Never switch the managed primary, build
in an ordinary worktree or copy a cache there. Use the repository's native
build and scoped merge gate with the correct project environment, real
dependency pins and current main. A local ref, fixture build or worker
diagnostic is insufficient.

When the qualification checkout changes, check the inputs required by its
selected gate there. For citation checks, resolve `src.core.workspace.lit_search_dir()`
from that checkout and verify the cited sources are present. The controller
`--workspace` test option does not supply a literature corpus. Keep source
texts outside Git and preserve the original notebook and writer.

For a managed-only integration, first assemble and review the exact
candidate outside the slots. At the next agreed idle boundary a lead
acquires and prepares one ordinary lease against that exact base, verifies
the pins, and fast-forwards **only that leased worktree** to the reviewed
candidate with the same ancestry checks. Run `ready --slot N --local-integration`
then `absorb --slot N` and the required gates from the selected primary.
This explicit local-first choice holds new admissions until publication.
Use it only when the qualified independent build route is unavailable.
Keep all checks, the publication owner and the exact recovery record.

### Remote publication and local alignment

Once the exact candidate has passed its gates and independent review,
the owning lead runs the reviewed publication procedure. Standalone
collaborators follow their own repository's route. Keep replenishing
eligible work throughout review and qualification. Time source merges
near natural returns if a long alignment delay would strand capacity.

1. On a shared deployment use the native merge command with the local
   admission interlock where installed. It defers before claiming a write
   if a grant is being prepared or a slot is still ACQUIRED. Let the
   owner finish preparation normally. After a definite pre-claim refusal,
   recheck the candidate and retry on the next eligible opportunity.
   On older deployments without this interlock, coordinate directly with
   other leads for the actual write. Account for outstanding requests
   and let preparations finish before landing. A dependency change during
   peer preparation can quarantine that slot.
2. In ordinary OPEN operation the lead invokes the guarded merge for one
   exact candidate at a time. No peer release is required with the interlock.
   Active workers keep proving on their original pins. Owners can heartbeat,
   commit and return rolling proofs in either order. A handback that finds
   the integration lock busy can retry under the same owner after checking
   its state. Never move a live pin, transfer a lease or advance a managed
   primary during proof work. Preserve explicit local integration and
   upgrade restrictions. Requalify any candidate whose head, target base
   or qualified dependency changes. On an uncertain write preserve the
   intent and reconcile before retrying. Keep new grants deferred until
   the outcome and current upstream refs are verified. Never clear a
   pending publication by hand or assume a timeout means failure.
3. Verify the published tree and ancestry of each retained commit. Run
   `slotctl freshness --force-fetch` after landing on the managed host.
   A cached result can predate the merge. Inspect the disposition.
   `refresh-needed` (exit 1) can mean a successful remote merge awaits
   local alignment. Do not repeat the merge. New admissions can defer.
   Keep useful independent work moving. Never routinely override freshness.
4. At the next verified idle boundary, with all numbers free, clean eligible
   checkouts and no competing heavy operations, run the selected primary's
   `slotctl freshness --refresh --force-fetch --align-published` through its
   project interpreter. Check both current heads, the exact dependency,
   epochs, retained result containment and remaining pending work.
   Align a successful landing even if a second candidate is delayed.
   Return to ordinary eligible acquisition as soon as verification passes.
