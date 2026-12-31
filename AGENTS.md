# Codex guidance — SK_EFT_Hawking

Read `CLAUDE.md` and `docs/WAVE_EXECUTION_PIPELINE.md` before changing the
repository. Project correctness and verification rules in those files apply to
Codex as well as Claude Code.

## Codex instruction scope and autonomy

Apply the shared scientific, review and documentation contracts in CLAUDE.md. Its Claude-specific session trimming, slash commands, plugin lifecycle and Stop-hook behavior are not Codex procedures. Codex runtime and slot authority follow this file and ADR-008; do not stop shared processes based on legacy session instructions. Claude migration remains Claude-owned.

Carry authorized work through implementation, appropriate verification and its stated acceptance boundary. Resolve routine choices using the current task and repository evidence; request input only when it materially changes the outcome or authorization. Do not infer a new approval requirement from an ambiguous guideline. Continue independent work while a genuine decision is pending.

Use the existing planner for finding-driven work. Delegate coherent independent packages when allowed by the active runtime and useful for quality or elapsed time; the lead chooses the execution graph within current capacity and ownership limits. No repository instruction expands runtime permissions or agent capacity.

Run the checks required for the actual change. Broaden or repeat them when the diff, failures or unresolved concerns warrant it. Keep independent review and the scientific correctness requirements for the candidate.

## Research requests

Before any external research search or fetch, including a worker's, remove local
paths and private identifiers. From this checkout run
`.venv/bin/python scripts/egress_policy.py check search` with the exact query on
stdin, or `check fetch` with the HTTPS URL on the first line and any prompt on
subsequent lines. Check each request separately and recheck changes. Send only
on exit 0. Exit 1 denies the request. On other errors or an unavailable check,
keep the request local. The committed baseline cannot know operator identifiers
without the local denylist described in CLAUDE.md.

This is a trusted agent procedure. It sends nothing and cannot intercept native
or hosted tools. A grant requires a public rationale and review of the scope
under [the egress policy in §1.5](docs/architecture/QA_QI_INFRASTRUCTURE_MAP.md).

## Ordinary isolation and ADR-008 Lean slots

Ordinary research/implementation workers are not Lean slots. The lead explicitly
assigns and verifies an absolute Git checkout or provider worktree, base revision,
owned paths and handback; do not assume a native subagent created or inherited
isolation. Use ordinary provider isolation where appropriate without creating a
Lean service, copying a Lean cache or entering a numbered slot. For leased Lean
work, use the existing absolute managed slot, never wrap it in another provider
worktree. See the operator guide for the dispatch and commissioning contract.


- `wt1`, `wt2`, and `wt3` are the only parallel Lean capacity slots. Do not
  create Codex-only `wt4`–`wt6` worktrees.
- The authorized lead resolves the registered public primary in a managed
  workspace. Read `lean/lean-toolchain`, `lean/lakefile.toml` and `lean/lake-manifest.json`
  in the selected primary. Verify the marker and resolved Mathlib, PhysLib and REPL
  revisions as one qualified set. The REPL tag can differ from the Lean release.
  From that primary run `.venv/bin/python scripts/slotctl.py status --json`
  and `doctor --json`. Inspect `slotctl pending` at startup and before publication
  for retained results outside local `main`. Use `acquire --slot any` for
  flexible work with the actual client, stable team and real session owner.
  Prepare the granted number immediately before dispatch. In Desktop assign
  the native `lean_wtN_worker`. It must run `slotctl dispatch-check` with the
  assigned packet before its first Lean call or edit. Verify a real diagnostic
  on the assigned endpoint before editing. A shared tool catalog is normal.
  Access only the assigned number and follow the command restrictions below
  even when a client does not load a role-specific hook. For a separate CLI
  launch use the checked `slotctl dispatch` path. Stop that launch if its
  checks fail. Never use raw exec to bypass the checks.
- A worker edits only its assigned worktree, uses only its matching
  `skeft_wtN` MCP server, commits its assigned paths, and reports the commit.
- Workers never run `lake build`, `lake clean`, `lean_build`, dependency/cache
  repair, controller mutations, integration commands, or raw Git plumbing.
- Only the owning lead heartbeats and returns the lease. For a clean linear
  series adding or editing regular `lean/**/*.lean` proof files (excluding
  hidden paths and lakefiles), run `slotctl ready --slot N`
  then `slotctl handback --slot N`. This retains a local Git ref and restores
  the public slot and its cache to the original base. It leaves `main`, remote refs
  and build epochs unchanged. Release clean no-change work directly.
- Retry interrupted `HANDING_BACK` with the same owner and command. For a
  lost owner use the guide's verified stale recovery. Preserve holds and
  quarantine. Local `absorb` is exceptional and can conflict with peer work.
- The lead records the full receipt and evidence on the owning issue, preserves
  the exact result ref and SHA through integration, and owns independent review,
  guarded integration, authoritative build and publication through verified
  containment or explicit handoff. Other eligible work can proceed meanwhile.
- Never reset or reclaim a dirty slot. A controller quarantine is a stop signal,
  not permission to clean the worktree.
- The operator workflow and activation commands are in
  `docs/dev-loops/LEAN_SLOT_OPERATOR_GUIDE.md`; the normative design is ADR-008.

## Validation

Start local iteration with `uv run python scripts/verify_scope.py`. Add `--plan`
to inspect the selected commands. The default reads working-tree and staged changes,
including untracked files. On a clean feature branch it compares against the local
integration ref. For review use `--since origin/main` to include the whole branch
and local edits. Explicit `--profile NAME` choices can be combined.

| Work | Feedback |
|---|---|
| Routine Lean source edit | `--profile lean` runs source integrity and import reachability. Read proof diagnostics in the editor or leased Lean server for the same revision. |
| Terminal-only Lean, toolchain, generated graph | Prepare matching dependencies. Run `--profile lean-deep` from the clean candidate primary for the authoritative build, closure and freshness checks. A linked slot reports diagnostics to its lead. |
| Papers, notebooks, dashboard, ratchets | `--profile papers`, `notebooks`, `frontend`, or `ratchets`. The frontend route requires working Playwright and Chromium. Paper reference checks need the matching literature workspace and pinned Physlib sources. The notebook corpus needs its local Monte Carlo inputs in `data/vestigial_mc/`. |
| Python and plugin harness | `--profile python` or `--profile plugin`. A direct pytest invocation retains its configured collection roots and marker defaults. |
| Merge candidate | Fetch and include the current target base, then run `--merge-gate --since origin/main` from the clean candidate primary for a PR targeting `main`. Record the verified head and base with independent review. |

Add `--plan` to preview the selected commands. Resolve any uncovered path with an
explicit review and targeted verification before merging. Use `--full-gate` for
optional repository-wide verification. [ADR-018](docs/adrs/ADR-018-workflow-test-selection.md)
defines the merge checks. The wave pipeline governs wave close and submission.

Regenerating the proof graph, atlas and counts after a Lean proof change keeps
data integrity, export, dashboard and parity checks without launching Chromium.
Browser tests follow changes to interactive views and their producers. In
`src/core/constants.py`, appended literal no-go records, edits inside existing
tracked-hypothesis records and a tighter compiler-trust ceiling select
proof-specific checks. Other shared constants keep broad coverage.
Keep seeded manuscript checks and browser fixtures in separate runs because
they share the mutation journal.

During drafting and merge verification, measured publication-readiness findings
appear as warnings. Check their details before preparing a submission. Scientific
checks, broken assets and required measurements still block. Preview staged paper
feedback with `uv run --no-sync python scripts/paper_precommit.py`. Newly added or
edited TeX lines with prose em dashes block a commit. The figure warning estimates
source text size at full width. For submission use
`uv run python scripts/gate_precheck.py submission`.

In a prepared terminal checkout outside a leased worker, `lake env lean FILE.lean`
from `lean/` provides single-file diagnostics when its compiled imports are current.
Coordinated dependency edits require a dependency-aware build. The source profile
works on a Python-equipped checkout before Lean packages are available.

See [test-suite evaluation](docs/audits/2026-12-11-test-selection.md) for measured costs and environment assumptions.

For ADR-008 infrastructure changes run the normal change selector and inspect
the selected controller cases. Include the clean scoped merge gate before landing.

```bash
uv run python scripts/verify_scope.py
git diff --check
```

Use `--profile slots` for full controller qualification, adding `--workspace PATH`
for read-only managed context. If the scoped merge plan lists heavy fixture
qualification, review the affected modules and add `--qualify-slot-fixtures`
to that gate. The operator guide covers mixed waves and standalone evidence.

Apply the relevant Lean and dependency checks to the merge candidate. For wave
close and publication, follow the gates in `docs/WAVE_EXECUTION_PIPELINE.md`.

## Dispatch and recovery continuity

Use [the Codex continuity contract](docs/dev-loops/CODEX_CONTINUITY.md) before dispatch and after interruption or compaction. Each assignment names its task/parent, scope, primary-checkout notebook path and writer, roadmap, candidate state and acceptance evidence. Workers read notebooks and report; they do not write the lead's notebook. A handoff snapshot never grants a lease or certifies completion. Reconcile changed source or authority before continuing. Use the existing remediation planner; do not create a second routing ledger.

## Lean dependency artifact

The tracked dependency graph is `lean/lean_deps_shards/` and its separate
`lean/lean_deps.json.hash` source fingerprint. Run
`uv run python scripts/extract_lean_deps.py` to regenerate; stage the shard
directory and source hash as a unit. To obtain legacy array bytes for external
consumers, run `.venv/bin/python scripts/extract_lean_deps.py --materialize /tmp/lean_deps.json`.
In-tree Python consumers use the snapshot reader, not the legacy file path.
A materialized file is not a freshness receipt and should never be committed.
