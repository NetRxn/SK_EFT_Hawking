# ADR-018 · Test selection for iteration and merge

Tracking issues [269](https://github.com/NetRxn/SK_EFT_Hawking/issues/269) and
[276](https://github.com/NetRxn/SK_EFT_Hawking/issues/276).

## Context

On the measured baseline, a template or browser-test edit selected the default Python suite. That suite excluded every real browser case. A Lean module edit ran publication-chain validation and census freshness on every iteration. A changed review ceiling had no route. The [evaluation](../audits/2026-12-11-test-selection.md) records the probes and their environments.

## Decisions

1. Extend the existing path selector in `scripts/verify_scope.py`. Keep raw pytest discovery reproducible for direct invocations, reports and counts. Make the selector the documented local entry point. Inspect the plan without running tests and expose each deeper workflow explicitly.
2. During proof editing, check source integrity and import reachability with Python. Use Lean diagnostics from the matching editor or leased language server for the proof itself. Terminal-only users need a prepared toolchain and a dependency-aware build to obtain proof evidence. The quick command cannot discover whether a particular editor has elaborated unsaved text. Dependency, generated graph and build changes require deeper verification.
3. Derive the union of routes from changed inputs, including removals and both sides of moves. Choose browser tests for frontend inputs, production validators for papers and notebooks, and ratchet guards for their data and implementations. Show uncovered changes. The wave pipeline continues to govern wave close and submission.
4. Require selected checks to execute and measure their subjects. Honor validation coverage floors, required tools and measurement failures. During iteration and merge verification, report measured publication-readiness findings as warnings. Preserve the underlying result for wave audits and strict submission. A runner that could not resolve its Git input, or a partial test collection, cannot establish coverage.
5. Retain shared-corpus mutation isolation. Share identical read-only measurements within a pytest session where the consumer cannot mutate the result. Each seeded test continues to measure its own changed input.

6. Use `uv run python scripts/verify_scope.py --merge-gate [--since REF] [--plan]` for pull requests. Verify a clean candidate that includes the current fetched target base. Record the exact head and base, the results of the selected checks and independent review against the candidate. If either revision changes, establish the evidence for the updated pair. `--plan` displays the commands and any scope gaps for review.
7. Select the union of checks required by the candidate diff. For a change to graph or atlas content, exercise the affected consumers with focused checks. For generated-only metadata changes, verify parity for the affected artifacts using their derivation rules. Source and toolchain changes still select their own checks. An unknown or uncovered path requires explicit review and targeted evidence. Route coverage and any missing required measurements must be resolved before merge.
8. Keep `--full-gate` available for optional repository-wide qualification and regression investigation. The proposed backstop is a periodic run of `--full-gate` on an exact integration revision by an integration maintainer. On failure, the maintainer should record the revision, failed checks and required inputs, then reproduce the failure with a targeted diagnostic. Use a fix or revert PR for a confirmed regression, and add narrow route coverage when a gap allowed it through. A backstop result can inform review of affected changes. The periodic run is a proposal for integration maintenance.

## What the scoped gate measures

- [Controller feedback](../dev-loops/LEAN_SLOT_OPERATOR_GUIDE.md#controller-verification)
  ([#1195](https://github.com/NetRxn/SK_EFT_Hawking/issues/1195)) combines
  fast policy checks and representative real Git, process, ownership and
  recovery scenarios. Local and merge selection use the same required
  controller targets, including a successful CLI handback and reuse for
  admission and return changes. Run changed small test modules in full.
  The CLI contract covers acquisition, publication refusal, return and
  reuse. Keep admission decisions and refusal handling together. Keep
  setup in `tests/lean_slot_fixtures.py`. A large test module selects
  representative cases for iteration and its own cases at merge. Changes
  to shared setup select its controller consumers at merge. Host,
  compiler and provider policy checks follow their own inputs. Review
  the merge plan and supply `--qualify-slot-fixtures` to execute an expanded
  gate. The flag cannot reduce the selection.
  Check the collected census and rendered counts directly for large controller
  fixture edits on an unchanged graph. Use the existing read-only merge parity
  command so checkout timestamps cannot trigger regeneration. Preserve mixed
  proof routes and architecture and module checks for script edits. Unclassified scope requires review. Keep the
  complete slots profile and full gate available independently.

  Use a temporary inventory without a Git repository for configuration,
  discovery, cache and host policy checks. Use real linked worktrees for
  state transitions that read or move Git refs. Exercise both supported
  downstream identities at registration, admission, preparation and
  durable state boundaries. Run role-independent fault permutations once
  against the deployed role when the same production branch handles both.
  Preserve both return orders and the live operator acceptance exercise.

- The graph check compares a cold candidate extraction with the tracked graph after the controller build. An unchanged graph path means those bytes also match the base. A hash change alone cannot prove parity. Budget minutes for this step. Extractor changes additionally exercise the cold and warm cache regression, which currently makes its own cold traversal.
- A regenerated graph or atlas selects export, integrity, dashboard and parity tests. Data alone does not launch Chromium. Graph and atlas code changes and extraction changes with new graph data exercise the interactive tabs. Dashboard inputs select the browser directory. The runner requires evidence for each test file even when the directory is selected once. For changes confined to graph extraction function bodies, the separate synthetic database writer test does not run. Changes to the writer, shared state or its tests retain that requirement.
- Proof merges enforce the live compiler-trust ceiling at zero headroom. For `src/core/constants.py` the selector compares syntax between Git revisions without executing the module. Appended literal no-go entries, edits inside existing tracked-hypothesis records and a tightened nonnegative integer trust ceiling qualify for the narrower route, separately or together. A hypothesis edit also runs the substrate gates. Every merge that changes this file runs the hypothesis ledger and rendered-document checks, so a new hypothesis cannot merge with an outdated document. It also runs `chain_backing_targets_resolve`, which fails when a claims review still cites a hypothesis marked `eliminated`. Adding, removing or renaming a hypothesis key stays broad, because paper references resolve against those keys. Setting `status` to `eliminated` keeps the key and the narrower route but removes the graph node, which is why the citation check runs. A `dependent_theorems` edit can block a paper's AssumptionDisclosure gate. That is publication readiness: `readiness_submission_gate` fails it at submission and it does not block a merge. Local selection also checks intermediate HEAD and index contents. Broad merge routes and all narrower routes keep read-only count parity before readers, inventory and native trust checks. Appended records and hypothesis edits also exercise registry validation, generated Lean alias parity and graph consumers. A Lean merge checks registered backing theorems even when the registry itself has not changed. Ambiguous edits, no-go registry rewrites and other constant changes retain the broad workflows. Any additional changed path adds its own requirements.
- Every merge changing `src/core/formulas.py` or `src/core/constants.py` measures existing `existential_witness_disclosure`, because a formula citation or `ARISTOTLE_THEOREMS` can newly sell a theorem whose proof entered on a separate earlier revision. The check uses the current tracked dependency snapshot and actual citation/registry population; the `lean-deep` route retains it and overlapping routes deduplicate it. This adds no Lean build for formula/registry-only changes and never relaxes the broad route.
- Keep tests that seed manuscripts and browser fixtures in one serial pytest invocation or isolated checkouts. Both monitor the shared mutation journal. Running them as concurrent shards in a single checkout can invalidate restoration evidence even when the files differ.
- Count changes compare the actual collected census, JSON and rendered TeX and check the paper mapping row. The count timestamp is preserved. Collection requires a fresh graph. It does not run test bodies.
- A missing dependency or skipped selected case requires resolution. The command fails on unmeasured targets, branch drift, shared infrastructure without a narrow route and unknown scope. Review the affected inputs and record the targeted evidence for that revision before integration.

## Alternatives and consequences

An autouse pytest selector keyed on the working tree would make census and candidate collection depend on uncommitted changes. Test markers alone cannot route non-pytest checks such as notebook execution and the Lean build. Re-elaborating every edited file buys terminal diagnostics on warm imports, but can read stale dependency interfaces after coordinated module edits. The selector therefore exposes depth explicitly and documents the environment for each claim. ADR-008 owns authoritative builds and slot leases; ADR-009 owns validation registration and coverage floors.
