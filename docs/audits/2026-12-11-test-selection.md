# Test-suite evaluation · 11 December 2026

[Issue 269](https://github.com/NetRxn/SK_EFT_Hawking/issues/269) tracks implementation and acceptance. The baseline is `8c2f7068c`. Timings are wall clock on macOS arm64, Python 3.14.8, pytest 9.0.3 and Lean 4.32.0. Several probes overlapped. They establish orders of magnitude and workflow behavior, rather than universal timing limits.

## What the existing defaults observed

| Input | Baseline behavior | Consequence |
|---|---|---|
| Ordinary Lean module | Census freshness, publication-chain resolver, Lean build and substrate validators | The fresh chain resolver alone took 10.32 s. Seventy of the last hundred non-merge commits touched only Lean source. |
| Dashboard template or browser test | General repository pytest with the default markers | All 49 Chromium cases were excluded, including the edited test. |
| Review ceiling in docs | No route | A change to the checked threshold could pass the local selector with no measurement. |
| Notebook or shared source | Notebook path activates execution. Shared Python inputs only activate the general suite. | The execution cache already fingerprints the source tree. Selection had failed to reach its owner. |
| Renames, untracked directories and invalid refs | Porcelain text was split by line. A failed Git command was treated as empty. | A real Git fixture moving a file from docs to a space-containing notebook path and adding an untracked browser test lost both workflows. An invalid base printed that nothing had changed. |
| Tests under scripts/tests | Outside both pytest roots | Running the eight System-2 tests yielded six passes and two failures caused by obsolete promotion setup. |
| Rust | Selector described manual exercise | The extension requires a candidate rebuild. The repository has a numerical keystone driver in scripts/verify_rhmc_correctness.py. |
| Candidate | The runner used the validator's printed substrate banner as its verdict | An actual coverage-floor failure could be accepted. A fully green validator had no failure banner to match. |

## Measurements

| Baseline probe | Result |
|---|---|
| Complete configured pytest collection | 7,305 nodes from 225 modules, including 190 plugin and 49 browser nodes. Warm collection took 2.23 s. The default collection selected 7,212 nodes. Module-level optional imports affected collection. |
| Default pytest execution in an isolated linked checkout | 7,178 passed, 28 failed and 11 skipped, with 93 deselected. Wall time 965.08 s. Pytest counts collection-time skips separately from selected nodes. |
| Real browser, explicit tests/e2e with the e2e marker | 49 passed in 365.33 s on a disposable dashboard and Chromium. The slowest bundle interactions took 30–33 s each. |
| Production LaTeX compile check | 49.04 s cold and 5.65 s warm. All 21 bundles and 32 of 43 legacy drafts compiled. The 11 recorded legacy failures met their existing ceiling. |
| Notebook kernel execution | Phase1_Stakeholder.ipynb took 1.97 s. Forcing execution of all 91 notebooks with the genuine Monte Carlo data took 90.98 s, with all 91 passing. On a fresh clone without that dataset, 90 executed successfully and Phase5b_Synthesis_Technical failed at the missing input. |
| Source checks without a project Lake cache | Five runs took 1.02, 0.97, 0.99, 0.99 and 0.97 s. Combined median 0.99 s before CLI overhead. |
| Direct file elaboration with prepared dependencies | Basic took 4.15 s; MaxwellExterior took 9.72 s on the prepared Maxwell checkout at `5dc3f7073`. Concurrent single-file probes. |
| Unpatched readiness aggregation | 9.30 and 9.59 s on successive calls with identical results across 21 bundles. Independent seeded reads still need independent measurement. |

The default suite's largest recorded fixture was template population setup (53.70 s). Graph memo equivalence took 35.92 s and the flag/ratchet setup took 31.31 s. These checks establish distinct contracts. Route them to their consumers and share pure reads. Parallelizing production-seeded tests in a common checkout would undermine their isolation.

A syntax-tree comparison found five groups with identical multi-statement test bodies before considering decorators or fixtures. The chiral involution has two identical unparameterized numerical checks. Three chirality-margin tests import the same constant and assert the same arithmetic. These are small cleanup candidates. Removing them alone would have little effect on the measured edit loop. Preserve any independent parameter grid or theorem correspondence when consolidating.

## Environment and negative controls

The fast source checks detected a seeded placeholder and a new unreachable module. They passed an ill-typed proof. In a separate two-module Lean control, a dependent file still elaborated after its imported theorem had been renamed in source. Rebuilding the dependency exposed the unknown name. A checkout with the compiler and no Mathlib failed at the import. This is why the local command reports a source result, why the slot/editor supplies proof feedback, and why candidate acceptance needs a dependency-aware build.

The isolated default run lacked the sibling literature corpus. With a disposable copy of that corpus, the citation/anchor and prose-reference subset produced 63 passes and one failure. The remaining test saw 94 unresolved legacy references against a ceiling of 90. Supplying the pinned Physlib sources brought that same measurement back to 90. The four shifted classifications use short-name fallback, including one scoped non-claim; that comparison demonstrates a dependency on the package, not a declaration identity proof. A paper ratchet depends on the source material it resolves. Keep its prerequisite visible and its ceiling intact.

The notebook hook selected staged names but executed working-tree bytes and reran a failing kernel for diagnostics. The refactor exercises the staged notebook, keeps its relative working directory, and captures first-run diagnostics. The input source tree still comes from the checkout.

The repository has no scheduled CI test runner. Git hooks, explicit local selection, the merge candidate command, Stage 13 and submission are separate entry points. Keep raw pytest discovery stable, use the path selector during iteration, and exercise the full candidate before integration. The operator commands are in [AGENTS.md](../../AGENTS.md).


## Candidate checks

The implemented Lean profile completed in 1.48 s end-to-end on the baseline host without a project Lake cache. Syntax-only success, measured proof diagnostics and the authoritative build are reported at their respective depths.

Moving optional imports to execution made a fixed snapshot collect the same 7,320 ordered scientific test IDs in a CPU environment without optional backends, a numba environment, and an environment with PyTorch, MLX and numba. Sixteen backend-independent driver cases now run on the plain CPU setup. Eight representative accelerator cases passed with their backends present. These measurements apply to the snapshot; the published case count is regenerated from the completed candidate.

The count writer now rejects unsuccessful or incomplete collection before updating either publication artifact. Counting actual pytest cases corrected parameterized paper macros that previously counted Python function definitions. Ignoring shell test filters for selector-owned runs prevents a claimed full gate from being narrowed to a single passing test.

## End-to-end workflow costs

On the prepared arm64 checkout at `a2d9c46b0`, the following commands ran through the same selector that operators use. The full pytest run and profile benchmarks overlapped on this host.

| Workflow | Wall time | Evidence |
|---|---:|---|
| `--profile lean` | 1.22–1.48 s | The independent review and the feature checkout both exercised the source checks. |
| `--profile ratchets` | 2 min 32 s | 53 pytest cases and the live Stage 13 consistency check passed. |
| `--profile lean-deep` | 9 min 50 s | Warm authoritative build 29.31 s, snapshot 0.12 s, 28 tests 356.02 s, import reachability 0.50 s and six fresh validators 203.82 s. The process tree used 537.10 s user CPU and 39.32 s system CPU. |
| `--profile papers` | 2 min 22 s | 131 test cases passed. The profile surfaced the existing abstract-length, prose punctuation and reader-facing voice findings. |
| Full pytest with browser and slow markers | 41 min 18 s | 7,395 passed and 130 skipped at this revision. The complete candidate also builds Lean and runs the validator registry. |

The slow pytest coverage-floor test executes the real registry. The candidate command measures the registry again with fresh verdicts. This overlap is outside the ordinary Lean loop and contributes several minutes to deep qualification. The explicit notebook profile timed during qualification also exposed a shared editable install resolving `src` from a sibling checkout. Both notebook validators and the staged hook now pass the selected checkout first on the kernel import path. Regression tests use a competing checkout and retain each notebook's own working directory.
