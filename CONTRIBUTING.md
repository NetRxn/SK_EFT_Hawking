# Contributing to SK-EFT Hawking

You can contribute with a Lean editor, the command line, or an agent-assisted
workflow. Start with a specific theorem, computation, or manuscript claim so
reviewers can trace what the change affects.

Discuss substantial changes in an [issue](https://github.com/NetRxn/SK_EFT_Hawking/issues)
before you invest much time, so maintainers can point to related work.

## Set up Lean

Follow [Check one theorem](README.md#check-one-theorem) in the README. It installs
the prebuilt Mathlib files and builds a single module. Then open the `lean/` folder
in a Lean-enabled editor. Elan selects the version in
[`lean/lean-toolchain`](lean/lean-toolchain); package revisions are recorded in
[`lean/lake-manifest.json`](lean/lake-manifest.json).

To work on a module, build that module first:
`lake build SKEFTHawking.<Module>`. You rarely need the whole library. A full
`lake build` compiles thousands of files, takes well over an hour on four cores, and
can run out of memory on a 16 GB machine.

If you plan to send changes, clone without `--depth 1`, or run
`git fetch --unshallow` later. The checks compare your branch with the history
of `main`.

## Choose a contribution

| If you want to work on | Start here |
| :--- | :--- |
| Lean proofs | Use the [proof atlas](docs/ATLAS_HEATMAP.md#open-frontier-by-track-separate-areas) to find open assumptions and the [negative frontier](docs/adrs/ADR-007-kernel-nogo-ledger-and-negative-frontier.md) to understand routes that have already been ruled out. |
| Numerical work | Start with the [module census](docs/MODULE_CENSUS.md) and the relevant [notebook](notebooks/). Trace inputs and outputs in the [provenance graph](docs/KNOWLEDGE_GRAPH.md). |
| Manuscripts and evidence | Pick a draft from the [paper index](papers/README.md) and check the [readiness page](docs/PUBLICATION_READINESS.md). Give the exact draft location and backing evidence in any proposed correction. |

The open assumptions in the atlas are mostly hard. A correction, a clearer
statement or a missing lemma is just as welcome.

## What a proof needs

- It is complete: no `sorry`.
- `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. If a
  proof needs `native_decide`, explain why; the
  [policy](docs/adrs/ADR-002-native-decide-policy.md) says when that is accepted.
- It adds no `axiom`. New axioms need a maintainer's agreement first.
- It doesn't raise `maxHeartbeats` in a proof. Split the proof into smaller lemmas.
- The statement says something: no hypothesis that can never hold, and no
  conclusion that is true by definition.
- A new file goes under `lean/SKEFTHawking/` and is imported in
  [`lean/SKEFTHawking.lean`](lean/SKEFTHawking.lean).

## Check your change

| Change | Run |
| :--- | :--- |
| Lean proof | `lake build` on the modules you changed, from `lean/`. Then `uv run python scripts/verify_scope.py --profile lean` from the repository root. |
| Python | `uv run python scripts/verify_scope.py` selects the checks for your change. Add `--plan` to see them first. |
| Documentation | Read it as rendered Markdown and follow the links. |

No checks run automatically on pull requests. Maintainers run the wider checks,
including those that need sources or data outside the repository.

In the pull request, name the declaration, check or source location, and say what
you ran and what it printed.

## Working files you may meet

[`AGENTS.md`](AGENTS.md) and [`CLAUDE.md`](CLAUDE.md) are instructions for coding
agents. The [wave execution pipeline](docs/WAVE_EXECUTION_PIPELINE.md) is the
maintainers' own procedure for research and papers. You don't need them for a
single proof or correction.
