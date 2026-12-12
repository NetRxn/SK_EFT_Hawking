# ADR-018 · Test selection for local iteration

Status: proposed. Tracking issue [269](https://github.com/NetRxn/SK_EFT_Hawking/issues/269).

## Context

On the measured baseline, a template or browser-test edit selected the default Python suite. That suite excluded every real browser case. A Lean module edit ran publication-chain validation and census freshness on every iteration. A changed review ceiling had no route. The [evaluation](../audits/2026-12-11-test-selection.md) records the probes and their environments.

## Decisions

1. Extend the existing path selector in `scripts/verify_scope.py`. Keep raw pytest discovery reproducible for direct invocations, reports and counts. Make the selector the documented local entry point. Inspect the plan without running tests and expose each deeper workflow explicitly.
2. During proof editing, check source integrity and import reachability with Python. Use Lean diagnostics from the matching editor or leased language server for the proof itself. Terminal-only users need a prepared toolchain and a dependency-aware build to obtain proof evidence. The quick command cannot discover whether a particular editor has elaborated unsaved text. Dependency, generated graph and build changes require deeper verification.
3. Derive the union of routes from changed inputs, including removals and both sides of moves. Choose browser tests for frontend inputs, production validators for papers and notebooks, and ratchet guards for their data and implementations. Show uncovered changes. Keep the existing wave, publication and merge acceptance boundaries.
4. Require selected checks to execute and measure their subjects. Honor validation coverage floors, required tools and measurement failures. During iteration and merge verification, report measured publication-readiness findings as warnings. Preserve the underlying result for wave audits and strict submission. A runner that could not resolve its Git input, or a partial test collection, cannot establish coverage.
5. Retain shared-corpus mutation isolation. Share identical read-only measurements within a pytest session where the consumer cannot mutate the result. Each seeded test continues to measure its own changed input.

## Alternatives and consequences

An autouse pytest selector keyed on the working tree would make census and candidate collection depend on uncommitted changes. Test markers alone cannot route non-pytest checks such as notebook execution and the Lean build. Re-elaborating every edited file buys terminal diagnostics on warm imports, but can read stale dependency interfaces after coordinated module edits. The selector therefore exposes depth explicitly and documents the environment for each claim. ADR-008 owns authoritative builds and slot leases; ADR-009 owns validation registration and coverage floors.
