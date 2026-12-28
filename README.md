# SK-EFT Hawking

> **[NetRxn.com](https://netrxn.com) is the program's home.** This repository is the
> research itself: the Lean library, the numerical code and the working papers.

SK-EFT Hawking is an open research project on analog horizons, effective field
theory, and the mathematics that connects condensed matter, gravity, and quantum
information. It began with Schwinger–Keldysh effective field theory for
dissipative corrections to analog Hawking radiation. It now includes a Lean 4
library, numerical models, and a portfolio of working papers.

The research asks which features of a microscopic model survive in an effective
description and where that description breaks down. Lean checks each formal
theorem against its stated hypotheses. Python and Rust support numerical and
computational work. Physical modeling, experimental identification, and
manuscript review have their own evidence requirements.

## Where to start, depending on who you are

| If you are a… | Start here |
| :--- | :--- |
| Curious visitor, journalist or non-specialist | The plain-language [Educational Companion Guide](docs/stakeholder/companion_guide.md). It assumes no physics or formal-methods background. |
| Physicist interested in analog-horizon experiments | [E1](papers/E1/) on polaritons and [E2](papers/E2/) on graphene, then [D1](papers/D1/) on all three analog platforms. |
| Particle physicist | [D2](papers/D2/) on what anomalies require of the Standard Model's particle content, and [what is proved, assumed and refuted](docs/SIXTEEN_CONVERGENCE_STATUS.md) about the recurring number 16. |
| Gravity or cosmology researcher | [D3](papers/D3/) on emergent gravity and [D5](papers/D5/) on the dark sector. The [predictive scope](docs/ARCHITECTURE_SCOPE.md) says what the program does not cover. |
| Quantum computing researcher | [D8](papers/D8/) on gate synthesis, [D6](papers/D6/) on fault tolerance and [D4](papers/D4/) on topological quantum computation. |
| Quantum information or networks researcher | [D9](papers/D9/) on certified bounds for networks and devices. |
| Chemistry or materials researcher | [D10](papers/D10/) on the molecular Hamiltonian and open systems, and [D11](papers/D11/) on band theory and metamaterials. |
| Lean or formal-methods researcher | [What "checked" means here](#what-checked-means-here), the [quickstart](docs/onboarding/QUICKSTART.md) and the [Lean library](lean/SKEFTHawking/). |
| Contributor who wants to prove something this weekend | The [quickstart](docs/onboarding/QUICKSTART.md), the [contributor guide](CONTRIBUTING.md) and the [ranked open assumptions](docs/ATLAS_HEATMAP.md). |

## What "checked" means here

The library adds no axioms of its own and contains no unfinished proofs (`sorry`). Nearly
all of it rests only on Lean's three standard axioms, `propext`, `Classical.choice` and
`Quot.sound`. A small set of results also trusts Lean's compiler through `native_decide`.
That set is capped, and a check fails if it grows
([policy](docs/adrs/ADR-002-native-decide-policy.md)). Current totals are in
[`docs/counts.json`](docs/counts.json).

You don't have to take this on trust. The [quickstart](docs/onboarding/QUICKSTART.md)
shows how to check one theorem and list its axioms from a fresh clone, without building
the whole library.

When a result needs an assumption that is not yet proved, the assumption is written into
the theorem's statement and [tracked](docs/PERMANENT_TRACKED_HYPOTHESES.md). When Lean can
prove that a proposed route is false, we aim to keep that refutation as a theorem too.
Other abandoned routes are recorded in [settled forks](docs/dev-loops/SETTLED_FORKS.md).

## Research areas

| Area | Where to look |
| :--- | :--- |
| Analog horizons and transport | [E1](papers/E1/) and [E2](papers/E2/) cover analog-horizon predictions and detector models. The [transport study](docs/roadmaps/Phase6v/Wave_6v.10_Roadmap.md#scope-of-the-operator-and-transport-results) is a worked example of checking where an effective model applies. |
| Emergent gravity and field theory | [Research map by claim chain](docs/RESEARCH_STATUS_OVERVIEW.md#how-to-read-this-document) and the [predictive scope](docs/ARCHITECTURE_SCOPE.md) trace the proposed mechanisms, conditional results, and obstructions. |
| Topological phases and quantum computation | [D4](papers/D4/), [D6](papers/D6/), [D7](papers/D7/), and [D8](papers/D8/) cover related work on topological quantum computation, fault tolerance, classical simulability, and gate synthesis. |
| Formal methods and reproducibility | The [Lean library](lean/SKEFTHawking/), [tracked hypotheses](docs/PERMANENT_TRACKED_HYPOTHESES.md), and [provenance graph](docs/KNOWLEDGE_GRAPH.md) connect formal statements, code, sources, and draft claims. |

For the full paper roster and scope of each bundle, see the
[bundle summary](docs/PAPER_STRATEGY.md#6-summary-table).

## Publication readiness

Each row is a working manuscript bundle. The cells report the repository's
[readiness evaluator](scripts/readiness_gates.py), whose categories and criteria
are documented in [Readiness Gates](docs/READINESS_GATES.md). Publication also
requires manuscript review and human sign-off.

**🟢 Passed · 🔴 Blocked · 🟡 Open or in review · 🟡 ↻ Needs recheck · ⚪ Unmeasured**

Snapshot evaluated on 2026-11-26 from [`9b5556b7`](https://github.com/NetRxn/SK_EFT_Hawking/commit/9b5556b7df2efb04c2c124b0929f213ae916c2a7).

| Bundle | Citations | Consistency | Parameters | Computation | Lean proofs | Assumptions | Narrative | Run health | Freshness | First claims | Fixes |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| [F](papers/F/) | 🟢 | 🟢 | 🟡 | 🟡 | 🔴 | 🟢 | 🟢 | 🟢 | 🟡 ↻ | 🟢 | 🔴 |
| [D1](papers/D1/) | 🟢 | 🟢 | 🟡 | 🟡 | 🔴 | 🟢 | 🟢 | 🟢 | 🟡 ↻ | 🟢 | 🔴 |
| [D2](papers/D2/) | 🔴 | 🟢 | 🟢 | 🟡 | 🔴 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🔴 |
| [D3](papers/D3/) | 🟢 | 🟢 | 🟢 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🔴 |
| [D4](papers/D4/) | 🟢 | 🟢 | 🟡 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟡 ↻ | 🟢 | 🔴 |
| [D5](papers/D5/) | 🟢 | 🟡 ↻ | 🟡 | 🟡 | 🔴 | 🟢 | 🔴 | 🟢 | 🟡 ↻ | 🟡 ↻ | 🔴 |
| [D6](papers/D6/) | 🟢 | 🟢 | 🟡 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟡 ↻ | 🟢 | 🟢 |
| [D7](papers/D7/) | 🟢 | 🟢 | 🟢 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟡 ↻ |
| [D8](papers/D8/) | 🟡 | 🟢 | 🟢 | 🟡 | 🔴 | 🟢 | 🔴 | 🟢 | 🟢 | 🟡 ↻ | 🔴 |
| [D9](papers/D9/) | 🟢 | 🟡 ↻ | 🟡 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟡 ↻ | 🟢 | 🟢 |
| [D10](papers/D10/) | 🟡 | 🟢 | 🟢 | 🟡 | 🟢 | 🟢 | 🔴 | 🟢 | 🟢 | 🟡 ↻ | 🟡 ↻ |
| [D11](papers/D11/) | 🟢 | 🟢 | 🟢 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟡 ↻ |
| [D12](papers/D12/) | 🟢 | 🟢 | 🔴 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🔴 |
| [L1](papers/L1/) | 🟢 | 🟢 | 🟡 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟡 ↻ | 🟢 | 🔴 |
| [L2](papers/L2/) | 🟢 | 🟢 | 🟢 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🔴 |
| [L3](papers/L3/) | 🟢 | 🟢 | 🟢 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🔴 |
| [I1](papers/I1/) | 🟢 | 🟢 | 🟢 | 🟡 | 🔴 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🔴 |
| [I2](papers/I2/) | 🟢 | 🟢 | 🟢 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟡 ↻ |
| [I3](papers/I3/) | 🟢 | 🟢 | 🟢 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟡 ↻ |
| [E1](papers/E1/) | 🟢 | 🟢 | 🟢 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🟢 | 🔴 |
| [E2](papers/E2/) | 🟢 | 🟢 | 🟡 | 🟡 | 🟢 | 🟢 | 🟢 | 🟢 | 🟡 ↻ | 🟢 | 🟡 ↻ |

I3 is retired as a paper ([issue 429](https://github.com/NetRxn/SK_EFT_Hawking/issues/429)); its Lean modules remain.
The table is a commit-pinned snapshot. For current gate evidence and blockers,
run the [provenance dashboard](docs/architecture/DASHBOARD.md#quick-start) and open
[Readiness](http://localhost:8050/?tab=readiness) on your local instance.
The [Stage 13 review heatmap](docs/BUNDLE_READINESS_HEATMAP.md) tracks
review findings. The [gate topology](docs/architecture/VALIDATION_GATE_TOPOLOGY.md)
explains what the readiness checks measure.

<details>
<summary>Regenerate the snapshot from a clean checkout</summary>

Set up the repository and its source corpus as described in the
[dashboard guide](docs/architecture/DASHBOARD.md#quick-start). The commands below print a
replacement snapshot using the current bundle roster and gate evaluator.
A stale Lean declaration map stops the refresh.

```sh
uv run python -B scripts/extract_lean_deps.py --check &&
PYTHONPATH=scripts uv run python -B - <<'PYTHON'
from datetime import date
from itertools import product
from subprocess import check_output

from build_graph import extract_readiness_gate_nodes
from bundle_registry import BUNDLE_CODES, bundle_sort_key
from readiness_gates import GATES

bundles = sorted(BUNDLE_CODES, key=bundle_sort_key)
gates = [name for name, _, _ in GATES]
labels = {
    "CitationIntegrity": "Citations", "CrossPaperConsistency": "Consistency",
    "ParameterProvenance": "Parameters", "ComputationCorrectness": "Computation",
    "LeanProofSubstance": "Lean proofs", "AssumptionDisclosure": "Assumptions",
    "NarrativeGrounding": "Narrative", "ProductionRunHealth": "Run health",
    "NumericalFreshness": "Freshness", "FirstClaimVerification": "First claims",
    "FixPropagation": "Fixes",
}
icons = {"passed": "🟢", "blocked": "🔴", "open": "🟡",
         "in-review": "🟡", "needs-recheck": "🟡 ↻"}
cells = {}
for node in extract_readiness_gate_nodes():
    row = node["meta"]
    if row["paper"] not in bundles:
        continue
    key = (row["paper"], row["gate"])
    if key in cells:
        raise ValueError(f"Duplicate readiness cell {key}")
    cells[key] = icons[row["state"]] if row["measured"] else "⚪"

if not bundles or not gates or cells.keys() != set(product(bundles, gates)):
    raise ValueError("Incomplete bundle readiness matrix")

sha = check_output(["git", "rev-parse", "HEAD"], text=True).strip()
print(f"Snapshot evaluated on {date.today()} from "
      f"[`{sha[:8]}`](https://github.com/NetRxn/SK_EFT_Hawking/commit/{sha}).")
print()
print("| Bundle | " + " | ".join(labels.get(gate, gate) for gate in gates) + " |")
print("| :--- | " + " | ".join(":---:" for _ in gates) + " |")
for bundle in bundles:
    print(f"| [{bundle}](papers/{bundle}/) | " +
          " | ".join(cells[bundle, gate] for gate in gates) + " |")
PYTHON
```

</details>

## Work with the repository

Corrections and questions are welcome as issues. Outside code can't be merged yet, because its
terms are not set. The [quickstart](docs/onboarding/QUICKSTART.md)
sets up Lean alone or the full stack, the [contributor guide](CONTRIBUTING.md) says how to
choose work and what a proof needs, and the
[toolchain guide](docs/onboarding/BYO_TOOLCHAIN.md) covers editors and coding agents.

For the Python side, use Python 3.14 or later with `uv`. A Rust toolchain is also needed,
because `uv sync` builds a small Monte Carlo extension.

```sh
uv sync
uv run python scripts/verify_scope.py          # choose checks for this change
uv run python scripts/verify_scope.py --plan   # inspect selection
```

- The maintainers' [wave execution pipeline](docs/WAVE_EXECUTION_PIPELINE.md)
- [Current library and code counts](docs/counts.json) and the [module census](docs/MODULE_CENSUS.md)
- [Research roadmaps](docs/roadmaps/) and [attribution](ATTRIBUTION.md)
