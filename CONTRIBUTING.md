# Contributing to SK-EFT Hawking

Thanks for your interest. This project is set up for work from any toolchain: a
person with an editor, Claude Code with the in-repo harness, or your own agent setup.
What decides is the Lean build and the validation checks, not the tool that produced
the proof.

New here? Start with the [quickstart](docs/onboarding/QUICKSTART.md). It takes you from
`git clone` to checking a theorem yourself. The
[toolchain guide](docs/onboarding/BYO_TOOLCHAIN.md) covers editors and agents, and
[NetRxn.com](https://netrxn.com) is the program's home.

## What we can accept today

The terms for outside code are not set yet, so we can't merge code, proofs or text from
outside contributors for now. [ATTRIBUTION.md](ATTRIBUTION.md) has the current licence notes.

Issues are welcome: corrections, wrong or unclear statements, missing sources, failed
routes, and questions. If you have a proof or a fix, describe it in an issue first, and we
will tell you there when code can be taken. The rest of this guide explains how that will
work.

## Choose a contribution

| If you want to work on | Start here |
| :--- | :--- |
| Lean proofs | Use the [proof atlas](docs/ATLAS_HEATMAP.md#open-frontier-by-track-separate-areas) to find open assumptions and the [negative frontier](docs/adrs/ADR-007-kernel-nogo-ledger-and-negative-frontier.md) to understand routes that have already been ruled out. |
| Numerical work | Start with the [module census](docs/MODULE_CENSUS.md) and the relevant [notebook](notebooks/). Trace inputs and outputs in the [provenance graph](docs/KNOWLEDGE_GRAPH.md). |
| Manuscripts and evidence | Pick an entry in the [bundle summary](docs/PAPER_STRATEGY.md#6-summary-table) and check the [readiness matrix](README.md#publication-readiness). Give the exact draft location and backing evidence in any proposed correction. |

The open assumptions in the atlas are mostly hard, and their difficulty tags are
honest. A correction, a clearer statement or a missing lemma is just as welcome.

## How the proof atlas works

The atlas is derived from the dependency graph of the library
([ADR-005](docs/adrs/ADR-005-derived-proof-atlas.md)).

- [`docs/ATLAS_HEATMAP.md`](docs/ATLAS_HEATMAP.md) is the readable version. It ranks the
  open assumptions by how much depends on each one. The
  [tracked hypotheses](docs/PERMANENT_TRACKED_HYPOTHESES.md) explain what they say.
- [`lean/atlas_view.json`](lean/atlas_view.json) is the full machine-readable view, if you
  want to build your own tools over it.
- Some routes are already known to fail. Refuted statements are the entries in the
  `obstructions` list of `atlas_view.json` that have a `false_statement`. Other settled
  routes are in [`SETTLED_FORKS.md`](docs/dev-loops/SETTLED_FORKS.md). Look at both before
  you spend a weekend on a route.

**Claiming work.** Open an [issue](https://github.com/NetRxn/SK_EFT_Hawking/issues) that
names the assumption you are taking. Claims are first come, and you work at your own pace.
If someone else has an open claim, pick another or coordinate with them. Please discuss a
substantial change in an issue before you invest much time in it.

**Sending it, once outside code can be taken.** Fork the repository on GitHub, push a
branch to your fork and open a pull request against `main`.

## What a proof needs

Work at the Lean version in [`lean/lean-toolchain`](lean/lean-toolchain) and the package
revisions in [`lean/lake-manifest.json`](lean/lake-manifest.json).

1. **It is complete.** No `sorry`.
2. **It rests on the standard axioms.** `#print axioms <your_theorem>` lists only
   `propext`, `Classical.choice` and `Quot.sound`. Prefer `decide` or `norm_num`. If the
   proof really needs `native_decide`, explain why
   ([ADR-002](docs/adrs/ADR-002-native-decide-policy.md)).
3. **It doesn't raise `maxHeartbeats` or `synthInstance.maxHeartbeats`.** If a proof hits
   the limit, split it into `have` steps or smaller lemmas.
4. **It adds no `axiom`** without a maintainer's agreement first. The library has none
   of its own today.
5. **The statement carries weight.** No tautologies, no hypothesis that can never hold,
   and no bundle of redundant conjuncts.
6. **The build and checks pass.** See the next section.

A proof needs only the `.lean` files and the checks here. If it settles an assumption
from the atlas, say so in one line of the pull request so the registry can be updated.
The [wave execution pipeline](docs/WAVE_EXECUTION_PIPELINE.md) is the maintainers' own
procedure for research and papers, and [`CLAUDE.md`](CLAUDE.md) and
[`AGENTS.md`](AGENTS.md) are written for the maintainers' coding agents. You don't need
any of them for a single proof or correction.

## Check your change

| Change | Run |
| :--- | :--- |
| Lean proof | `lake build SKEFTHawking.<Module>` from `lean/`, for each module you changed. Then `uv run python scripts/verify_scope.py --profile lean` from the repository root. If you have only Lean installed, run the build and say so in the pull request, and a maintainer will run the script. |
| Python | `uv run python -m pytest -q <test files>` for the code you changed. `uv run python scripts/verify_scope.py --plan` lists every check for your change. Run the ones you can. |
| Documentation | Read it as rendered Markdown and follow the links. |

Some checks can't pass outside the maintainers' machines, because they need source papers,
simulation data, LaTeX or a browser. An edit to a shared file such as
`src/core/constants.py` selects many of these. Say in the pull request which ones you
skipped, and a maintainer will run them.

The checks compare your branch with the history of `main`, so use a full clone. After a
shallow one, run `git fetch --unshallow` first.

Pull requests get an automated security scan but not the Lean or Python checks. A
maintainer runs those before merging, so tell us what you ran and what it printed.

## Lean habits that will save you time

- Don't use `ring` or `ring_nf` on the non-commutative ring types (`Uqsl2Aff`, `Uqsl3`
  and the Clifford algebras). Use `noncomm_ring` or explicit rewrites.
- On types built from `RingQuot`, use `erw` when `rw` says it did not find the pattern.
- A new module goes in `lean/SKEFTHawking/<Module>.lean`, with an `import` line in
  [`lean/SKEFTHawking.lean`](lean/SKEFTHawking.lean).
- Match the docstrings and names around your code.

## Credit

Contributors are acknowledged in the repository and in the acknowledgments of the paper
their work supports. There is no formal credit policy yet. Until there is one, significant
contributions are settled case by case in the pull request, following normal academic
practice.

## Questions

Open an [issue](https://github.com/NetRxn/SK_EFT_Hawking/issues), or reach the program
through [NetRxn.com](https://netrxn.com).
