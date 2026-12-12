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

- The graph check compares a cold candidate extraction with the tracked graph after the controller build. An unchanged graph path means those bytes also match the base. A hash change alone cannot prove parity. Budget minutes for this step. Extractor changes additionally exercise the cold and warm cache regression, which currently makes its own cold traversal.
- A graph or atlas delta adds graph and Lean browser tabs, export, integrity and dashboard tests. Dashboard inputs select the browser directory. The runner requires evidence for each test file even when the directory is selected once. For changes confined to graph extraction function bodies, the separate synthetic database writer test does not run. Changes to the writer, shared state or its tests retain that requirement.
- Count changes compare the actual collected census, JSON and rendered TeX and check the paper mapping row. The count timestamp is preserved. Collection requires a fresh graph. It does not run test bodies.
- A missing dependency or skipped selected case requires resolution. The command fails on unmeasured targets, branch drift, shared infrastructure without a narrow route and unknown scope. Review the affected inputs and record the targeted evidence for that revision before integration.

## Alternatives and consequences

An autouse pytest selector keyed on the working tree would make census and candidate collection depend on uncommitted changes. Test markers alone cannot route non-pytest checks such as notebook execution and the Lean build. Re-elaborating every edited file buys terminal diagnostics on warm imports, but can read stale dependency interfaces after coordinated module edits. The selector therefore exposes depth explicitly and documents the environment for each claim. ADR-008 owns authoritative builds and slot leases; ADR-009 owns validation registration and coverage floors.
