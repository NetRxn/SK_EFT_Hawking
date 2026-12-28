# SK-EFT Hawking

SK-EFT Hawking is an open research project on analog horizons, effective field
theory, and the mathematics that connects condensed matter, gravity, and quantum
information. It began with Schwinger–Keldysh effective field theory (SK-EFT) for
dissipative corrections to analog Hawking radiation. It now includes a Lean 4
library, numerical models, and a set of working papers.

The research asks which features of a microscopic model survive in an effective
description and where that description breaks down.

## Where to start

| If you want to | Go to |
| :--- | :--- |
| Check a theorem yourself | [Check one theorem](#check-one-theorem), below |
| Read the physics and mathematics | [Research areas](#research-areas), then the [papers by title](papers/README.md) |
| Read an introduction without the technical detail | [Educational Companion Guide](docs/stakeholder/companion_guide.md) |
| Contribute a proof, a calculation or a correction | [Contributor guide](CONTRIBUTING.md) |
| Find a document | [Guide to `docs/`](docs/README.md) |

## Check one theorem

You need `git`, [Elan](https://github.com/leanprover/elan) (the Lean version
manager) and about 10 GB of free disk space.

```sh
git clone --depth 1 https://github.com/NetRxn/SK_EFT_Hawking.git
cd SK_EFT_Hawking/lean
lake exe cache get                                    # prebuilt Mathlib; don't skip this
lake build SKEFTHawking.DKMBootstrap.ReceiverKernel   # one module, not the whole library
```

Save this as `Scratch.lean` in the `lean/` folder, then run
`lake env lean Scratch.lean`:

```lean
import SKEFTHawking.DKMBootstrap.ReceiverKernel

#check SKEFTHawking.DKMBootstrap.receiverKernel_integral
#print axioms SKEFTHawking.DKMBootstrap.receiverKernel_integral
```

Lean prints the statement, that the receiver kernel integrates to 1, and the
axioms the proof uses. Here they are Lean's three standard ones: `propext`,
`Classical.choice` and `Quot.sound`.

## What "checked" means here

Lean checks each theorem against its stated hypotheses. The library adds no
axioms of its own and contains no unfinished proofs (`sorry`). Some results also
rely on Lean's compiler through `native_decide`; the
[policy](docs/adrs/ADR-002-native-decide-policy.md) explains where and why. The
current totals are in [`docs/counts.json`](docs/counts.json).

A checked theorem is not a checked claim about nature. Assumptions that are still
open are listed as [tracked hypotheses](docs/PERMANENT_TRACKED_HYPOTHESES.md).
Physical modeling, experimental identification, and manuscript review have their
own evidence requirements. Python and Rust support the numerical work.

## Research areas

| Area | Where to look |
| :--- | :--- |
| Analog horizons and transport | [E1](papers/E1/) and [E2](papers/E2/) cover analog-horizon predictions and detector models. The [transport study](docs/roadmaps/Phase6v/Wave_6v.10_Roadmap.md#scope-of-the-operator-and-transport-results) is a worked example of checking where an effective model applies. |
| Emergent gravity and field theory | [Research map by claim chain](docs/RESEARCH_STATUS_OVERVIEW.md#how-to-read-this-document) and the [predictive scope](docs/ARCHITECTURE_SCOPE.md) trace the proposed mechanisms, conditional results, and obstructions. |
| Topological phases and quantum computation | [D4](papers/D4/), [D6](papers/D6/), [D7](papers/D7/), and [D8](papers/D8/) cover related work on topological quantum computation, fault tolerance, classical simulability, and gate synthesis. |
| Formal methods and reproducibility | The [Lean library](lean/SKEFTHawking/), [tracked hypotheses](docs/PERMANENT_TRACKED_HYPOTHESES.md), and [provenance graph](docs/KNOWLEDGE_GRAPH.md) connect formal statements, code, sources, and draft claims. |

Papers are filed under short codes such as `D4`. The
[paper index](papers/README.md) lists them by title, and the
[bundle summary](docs/PAPER_STRATEGY.md#6-summary-table) gives the scope of each.

## Publication readiness

The papers are working drafts, and none has been submitted. The
[readiness page](docs/PUBLICATION_READINESS.md) shows which internal checks each
one passes. Publication also requires manuscript review and human sign-off.

## Work with the Python code

Use Python 3.14 or later with [`uv`](https://docs.astral.sh/uv/). A Rust toolchain
is also needed, because `uv sync` builds a small Monte Carlo extension.

```sh
uv sync
uv run python scripts/verify_scope.py --profile lean   # source checks, no Lean build needed
uv run python scripts/verify_scope.py --plan           # show the checks your change needs
uv run python scripts/verify_scope.py                  # run them
```

Some paper, notebook and browser checks need sources or data that are not in the
repository. The [contributor guide](CONTRIBUTING.md) says what to run for each kind
of change.

See also the [module census](docs/MODULE_CENSUS.md) for what each Python module
does, the [research roadmaps](docs/roadmaps/), and [attribution](ATTRIBUTION.md).
