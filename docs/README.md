# Guide to `docs/`

This folder holds both guides for readers and the project's working records. The
records are kept because papers and proofs cite them. Most readers need only the
first table.

## Read first

| Document | What it gives you |
| :--- | :--- |
| [Educational Companion Guide](stakeholder/companion_guide.md) | An introduction without the technical detail |
| [Architecture scope](ARCHITECTURE_SCOPE.md) | What the research program does and does not claim to predict |
| [Research status overview](RESEARCH_STATUS_OVERVIEW.md) | Each line of argument: what is proved, what is open. Its opening counts date from June 2026; [`counts.json`](counts.json) is current. |
| [Tracked hypotheses](PERMANENT_TRACKED_HYPOTHESES.md) | Every assumption that proved results still depend on |
| [Atlas heatmap](ATLAS_HEATMAP.md) | The open problems, ranked by how much depends on them |
| [The number 16](SIXTEEN_CONVERGENCE_STATUS.md) | What is proved, assumed and refuted about one recurring pattern |
| [Paper index](../papers/README.md) and [publication readiness](PUBLICATION_READINESS.md) | The drafts by title, and which checks they pass |
| [AI disclosure](DISCLOSURE_TEXT.md) | How AI tools are used and disclosed |

## Reference

| Document | What it gives you |
| :--- | :--- |
| [`counts.json`](counts.json) | Current totals for the library and code (generated) |
| [Module census](MODULE_CENSUS.md) | One line on each Python module and script (generated) |
| [Provenance graph](KNOWLEDGE_GRAPH.md) | How sources, parameters, code, proofs and claims are linked |
| [`architecture/`](architecture/README.md) | How the checking system works |
| [`adrs/`](adrs/) | Design decisions and their reasons |
| [`references/`](references/) | Technical notes, certificates and records of imported proofs |
| [`third-party/`](third-party/) | Texts that accompany third-party code |
| [`stakeholder/`](stakeholder/) | A summary of implications for each research phase |
| [`analysis/`](analysis/), [`assessments/`](assessments/), [`dark_sector/`](dark_sector/) | Studies of single questions |

## Working records

These are written for the people and agents doing the work. Expect internal
shorthand, and treat dated files as a record of that date.

| Location | What it holds |
| :--- | :--- |
| [`roadmaps/`](roadmaps/) | Plans and progress for each research phase |
| [`audits/`](audits/), [`validation/`](validation/) | Dated reviews |
| [`aristotle_results/`](aristotle_results/) | Output of an automated theorem prover |
| [`dev-loops/`](dev-loops/), [`agents/`](agents/), [`superpowers/`](superpowers/) | Instructions, designs and plans for coding agents |
| [`archive/`](archive/) | Superseded documents |
| [Wave execution pipeline](WAVE_EXECUTION_PIPELINE.md), [paper strategy](PAPER_STRATEGY.md), [readiness gates](READINESS_GATES.md) | The maintainers' procedures for research and papers |

Files not listed here are working records.
