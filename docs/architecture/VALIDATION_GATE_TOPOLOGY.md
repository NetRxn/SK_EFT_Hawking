# Validation gate topology — what runs when, what it blocks, what each gate computes

> **Answers:** **When** does each gate run, what does it block, and what does each gate actually compute?
>
> *(TODO-D8: this line is the required-content contract. `README.md`'s ownership
> table assigns this question to this document; `architecture_inventory_fresh`
> asserts the two agree verbatim, so the assignment cannot drift silently.)*

**Living document.** Start at [`README.md`](README.md). States no counts — the gate and
check rosters are in [`SURFACE_INVENTORY.md`](SURFACE_INVENTORY.md).

**Companions:** [`VALIDATION_ARCHITECTURE.md`](VALIDATION_ARCHITECTURE.md) (how the suite is
built) · [`CHECK_AUTHORING_GUIDE.md`](CHECK_AUTHORING_GUIDE.md) (what a new check owes) ·
[`QA_QI_INFRASTRUCTURE_MAP.md`](QA_QI_INFRASTRUCTURE_MAP.md) (the quality layer's interior) ·
`docs/WAVE_EXECUTION_PIPELINE.md` (the process law).

---

## 1. The tiers

| tier | trigger | what runs | blocks? |
|---|---|---|---|
| **0 — commit** | every `git commit` | leak/IP guard (staged diff) · `pre-commit-notebooks.sh` (**only staged `.ipynb`**) · `pre-commit-sync.sh`: staged paper preflight, then incremental `lake build` if `.lean` staged and a **short named list** of checks | paper preflight blocks new prose em dashes on any branch; existing mechanical soundness blocks only on `main` |
| **0.5 — iteration** | any time, mid-fix | `verify_scope.py` = workflow selection from changed paths; the Lean edit loop runs source integrity and import reachability, plus a printed `NOT CERTIFIED` block naming what it skipped | advisory; it is a claim about the change, never about the tree |
| **1 — reviewer prechecks** | before dispatching an LLM reviewer | `gate_precheck.py s9` · `s10` | yes — do not spend reviewer budget on a stale tree |
| **2 — wave close (paper)** | `/skeft-qa:wave-close` | `sync.py --full`, then `gate_precheck.py s13` = **full suite + `--force-latex`** | yes — no Stage-13 dispatch on a red tree |
| **2 — wave close (Lean)** | same, for a wave that touched no `papers/` | `gate_precheck.py s13-lean` = the **same suite**, exit code scoped to the substrate | yes, on substrate reds only |
| **3 — submission** | before arXiv/journal | `gate_precheck.py submission` = full suite **+ the `--strict` legs** | yes |
| Pull request merge | clean candidate containing current target base | `verify_scope.py --merge-gate`, using checks selected from the exact head and base, with independent review | yes, on required checks or unresolved scope |
| Repository-wide backstop | optional integration maintenance | `verify_scope.py --full-gate` | advisory to routine merge review |

The [workflow-selection decision](../adrs/ADR-018-workflow-test-selection.md)
owns iteration and merge selection. Add `--plan` to inspect the selected
commands and scope gaps. The optional full gate runs every pytest marker,
the validator coverage floor and its explicitly excluded checks, plus the
configured authoritative build and a fresh dependency-snapshot check.

**Tier 0 never runs the full suite.** Without relevant staged paper files the paper
preflight exits silently. With them, it checks the commit index, not unstaged edits:

- New em dashes on added or edited manuscript TeX lines block; inherited untouched
  lines, comments and en dashes do not. Generated bundle count files are excluded.
- An edited abstract or ceiling declaration triggers a warning if the rendered-length
  proxy exceeds the bundle's declared word or character ceiling. Unverified ceilings
  are identified as such. No venue limits are inferred.
- For changed figure assets under a paper's figures directory, registered Plotly
  sources are checked against the existing 8 pt full-width estimate without rendering
  the image. A missing source, missing environment or timed-out estimate is reported
  as unmeasured. This cannot verify staged image bytes or actual placement/scaling.

The figure and abstract checks are advisory at commit time, and the aggregate
submission-readiness gate is not run by the hook. Draft and merge verification
report measured publication-readiness findings as warnings. For example, an
overlong abstract or an undersized figure label can be corrected while drafting.
A broken figure reference, a scientific failure or an unavailable required
measurement still blocks the candidate. Wave audits retain the raw findings and
submission applies the strict checks. To preview staged feedback use
`uv run --no-sync python scripts/paper_precommit.py`. The existing local hook calls
`pre-commit-sync.sh`, which dispatches paper preflight before the linked-worktree
mechanical skip; update the checkout supplying the shared hook dispatch when adopting
this change. Clones without the existing hook must run the preview or use the
project's hook setup; tracking a script alone does not install a Git hook.

## 2. The question this document exists to answer

> *Will a red caused by paper content block routine Lean development?*

**At tier 0: no for a Lean-only commit.** Staged manuscript edits can block on newly introduced em dashes.

**At tier 2: use `s13-lean`.** `gate_precheck s13` runs the *whole* suite, so closing a
**pure-Lean wave** is blocked by paper-corpus state the wave never touched. Whenever any
corpus-wide red is open, plain `s13` cannot pass for **any** wave, Lean or paper.

`s13-lean` runs the **identical** suite and prints the **identical** failures; only the exit
code is scoped, via `validate.py --scope substrate`. Nothing is skipped and nothing is
hidden. Use plain `s13` for a wave that touched `papers/`, and wherever the corpus itself is
the deliverable.

⚠️ **`--scope` is deliberately absent from `submission`.** That gate is scope-blind by
design: nothing ships while any part of the tree is red. And the flag scopes only what
BLOCKS — a flag that scoped what is *measured* would be the defect this suite exists to
catch wearing a convenience label, which is why `test_ci_mode.py::TestScopeSubstrate`
asserts that a substrate failure still blocks and that non-blocking failures are still
reported.

**For the live red set, run the suite.** A list of currently-failing checks in a document is
a snapshot that rots; `uv run python scripts/validate.py` prints it, partitioned into
SUBSTRATE and PAPER CORPUS, which is the same partition this section is about.

## 3. Flags

| flag | effect | who passes it |
|---|---|---|
| `--iteration` / `--candidate` | reports measured publication-readiness findings as warnings | scoped iteration / merge candidate |
| `--audit` | retains the original check verdicts | paper and Lean wave close |
| `--strict` | promotes the submission advisories to hard failures; **implies `--no-memo`** | `gate_precheck submission` only |
| `--scope substrate` | paper-corpus failures still run and print, but do not set the exit code | `gate_precheck s13-lean` |
| `--force-latex` | recompiles every bundle draft, bypassing the per-draft cache | `gate_precheck s13` / `submission` |
| `--no-memo` | re-measures the memoized Lean checks | manual, or implied by `--strict` |
| `--ci` | skips the mtime regenerators + `notebook_exec`; enforces the coverage floor; never archives | full backstop |
| `--force-notebooks` | bypasses the notebook skip-cache | manual, after a kernel/dependency change |

`--strict` is passed only by the submission gate, and the reason is concrete:
`bundle_source_freshness` WARNs whenever a source paper moved after its last bundle lift —
the **normal** state of an in-progress bundle. A strict wave-close gate would go red on
correct work mid-wave, and **a gate that fires on correct work gets switched off.**

⚠️ **No invariant scopes `--strict` suite-wide.** The scoping is a property of
`gate_precheck.py`, which passes `--strict` at `submission` and nowhere else. Pipeline
Invariant #12 mandates `--strict` at the Paper Submission Gate for
`provenance_doi_in_registry` specifically — a rule scoped to that single check, not a global policy.

## 4. What each readiness gate actually computes

The roster and priorities are in [`SURFACE_INVENTORY.md`](SURFACE_INVENTORY.md#readiness-gates).
What matters here is the gap between a gate's *name* and its *computation*.

| gate | P | can block? | what it actually computes |
|---|---|---|---|
| `CitationIntegrity` | 1 | ✅ | `\bibitem{}` keys ⊆ `PrimarySource` nodes. **Registry coverage only** — no DOI/title/author match; `READINESS_GATES.md` says the same and routes each content claim to the check that does verify it |
| `CrossPaperConsistency` | 1 | ✅ | `CONTRADICTS` edges (**no emitter**) + cross-paper `REPORTS` value disagreement |
| `ParameterProvenance` | 1 | ✅ | every `DEPENDS_ON → param:*` has `human_verified_date` |
| `ComputationCorrectness` | 1 | ✅ | grounded formulas have a non-`{bounds,unknown}` `VERIFIES` edge |
| `LeanProofSubstance` | 1 | ✅ | cited theorems ∌ `PlaceholderMarker` |
| `AssumptionDisclosure` | 1 | ✅ | each consumed hypothesis appears as a lowercased substring of the tex (heuristic by design) |
| `NarrativeGrounding` | 1 | ✅ | every `interesting` ProseClaim has ≥1 `SUPPORTS` (**no emitter**) — so it blocks only papers carrying such a claim and passes vacuously for the rest |
| `ProductionRunHealth` | 1 | ✅ | linked runs not failed (**via `PRODUCES`, no emitter**); plus a prose regex for MC evidence, which is the leg that actually fires |
| `NumericalFreshness` | 2 | ❌ | stale `REPORTS`, inline literals, table mtimes → **only ever `needs-recheck`** |
| `FirstClaimVerification` | 2 | ❌ | counts `first-claim` tags; the ledger node type **does not exist** |
| `FixPropagation` | 2→**1** | ✅ | open blocking findings; **self-promotes to P1 when blocking** |

⚠️ **The edge types marked *no emitter* above are queried and never produced**, so
they return verdicts they did not compute. Guarded by
`validate.py --check gate_edge_types_are_emitted`, which derives both populations from the
AST and fails on any dead type not disclosed there.

⚠️ **"can block" here means the mechanized check, not the policy.** `NumericalFreshness`
and `FirstClaimVerification` have `passed` and `needs-recheck` as their only reachable
states, so neither can fail `readiness_submission_gate`, which counts only P1-not-passed
and P2-`blocked`. The submission *policy* in `READINESS_GATES.md` is stricter — it requires
GREEN, which a `needs-recheck` gate withholds — and that stricter rule is enforced by the
operator, not the suite. Both documents state this gap; neither should be read alone.

An evaluator that **raises** records `state='blocked'`, not `open`. This matters because
`open` aggregates to YELLOW: a crashed gate recorded as `open` is indistinguishable from a
mild advisory.

## 5. Enforcement reality — what actually blocks

**The architecture implies far more enforcement than exists.** Three tiers:

**Blocks.** The commit gate runs its short named list and only hard-blocks on `main`; it
exits 0 in a worktree, on missing `uv`, and on any check crash. `.git/hooks/pre-commit` is
local-only and uncommitted, so **a fresh clone has no mechanical gate at all.** The
web-egress guard is the one unambiguously fail-closed control in the system.

**Reports but never blocks.** A small set of checks are advisory *by design*, each with a
stated reason and dispositioned individually in ADR-009 §Deferred. Their population is
frozen by `tests/test_cannot_measure_baseline.py`, which fails in **both** directions — a
new silent PASS, or a converted one left stale in the baseline.

⚠️ **That population is a SYNTACTIC lower bound, not the truth.** It was produced by an AST
scan for a literal `passed=False`; a check can satisfy that scan while being unreachable in
every leg. A semantic-reachability re-measurement has never been run.

**Claimed enforcement, mostly delivered elsewhere.** `docs/AI-DEFECT-DEFENSE-LAYER.md` now
declares itself a **design proposal** and carries a measured **§Coverage** map: neither of its
two named Tier-1 scripts was ever written, and the commit gate that exists
(`pre-commit-sync.sh` + a local uncommitted hook) is a different design. Most of its substance
shipped under other names — `axiom_closure_allowlist` verbatim,
`prose_theorem_reference_coverage` for the Lean-reference arm, `paper_latex_compiles` for the
citation-compile arm, Invariant #10's ratchet for the heartbeat arm.

⚠️ **One item in it is genuinely unguarded and is a soundness item:** `@[csimp]` without a
justification comment. `csimp` appears nowhere in `scripts/` or `tests/`, and the attribute can
smuggle an axiom past the kernel's usual guarantees. If any of that document is built, that is
the piece.

The proposal's invariant is deliberately **unnumbered** — numbers are allocated only in
`WAVE_EXECUTION_PIPELINE.md`, where #15/#16/#17 are axiom sign-off, the tracked-hypothesis
registry and the kernel no-go registry.

**`stage9_status` and `stage10_status` are now read and gated** (ADR-011 Phase 2).
`bundle_reviewer_stage_ordering` fails on a Stage-13 green recorded before either is green, and
`record_review.py` — the writer that transition 2 previously lacked — refuses to write one.

Until 2026-08-08 neither was true: nothing gated on the two fields and nothing wrote `green` to
any `stage*_status`, so every green was a hand edit, which is how a bundle sat at
`stage13_status: green` with `stage9_status: not_started`.

## 6. Field ownership — who writes what

A recurring failure mode is a check telling you to run a script that cannot fix the field.

| field | written by | NOT written by |
|---|---|---|
| `blockers_open`, `advisories_open`, `open_findings`, `blocked_p1_gates`, `readiness` | `bundle_readiness.write_metadata_counts` | — |
| `stage13_status`, `stage9_status`, `stage10_status`, `stage13_review_kind` | **`scripts/record_review.py`** (the Stage-13/9/10 review cycle, `BUNDLE_LIFT_PROCEDURE` §§8–10) | `bundle_readiness.py` |
| `freshness_stale` | `check_bundle_source_freshness.py` | `bundle_readiness.py` (deliberately — two writers made `validate.py` non-idempotent) |
| `apex_theorems` | a human, under ADR-010 §D5a's per-bundle context review | any script |
| `docs/counts.json` / `counts.tex` | `update_counts.py` | — |
| `lean/lean_deps_shards/manifest.json` and shards + source fingerprint | `extract_lean_deps.py` | — |
| `human_verified_date`, `human_verified_notes` in `src/core/provenance.py` | **`src/core/provenance_writer.set_human_verified`** — the only per-entry writer | the dashboard directly; `wave2_flip_provenance.py` directly |

⚠️ **`stage13_review_kind` has a READER that resolves it without a writer, and that asymmetry
was a live defect.** `record_review.py` is still its only *writer*, but the field was absent
from every bundle — so no bundle could reach Stage-13 green, while most had genuine review
evidence on disk. `resolve_stage13_reviews` had an evidence fallback for the review **date**
and none for its **kind**. It now reads a kind an evidence document *declares about itself*,
and reports three states: `declared` · `reviewed-kind-unrecorded` · `unreviewed`.
**A directory name is never treated as a kind** — inferring one from the path would manufacture
the exact evidence the gate demands, for eighteen bundles at once.

⚠️ **The note above was first written INSIDE this table**, between the `stage13_status` and
`freshness_stale` rows, which split one table into two and left five rows — every writer from
`freshness_stale` down, including the `provenance_writer` row the next note is about — rendering
as literal pipe-delimited text. `architecture_inventory_fresh` stayed green: it checks the
census, the counts, the answers-contract and that every path resolves, and **nothing in this
directory parses markdown structure.** A prose insertion is how a table silently stops being
one, and the rows it destroys are invisible in a diff that only added lines.

⚠️ **This row is the one §6 exists for, and until 2026-08-12 the answer was "nothing".**
`ParameterProvenance` is a P1 gate that blocks on the field's absence, and there was no
supported way to set it for one parameter. The two halves were disjoint and neither did the
job: the dashboard's `/verify` mutated the imported dict **in memory** and wrote only a
change-bus event — so its green **HUMAN VERIFIED** badge was byte-identical to a persisted
one and reverted on reload (Invariant #8) — while `scripts/wave2_flip_provenance.py` wrote
the file as a bulk regex sweep stamping a **frozen** `VERIFY_DATE`, matching only entries
literally holding `None`, so it could neither record today's confirmation nor revise an
existing entry.

**Both are now callers of one writer** (ADR-012 P9a): the dashboard renders the green badge
**only when the write returns ok**, and the bulk script keeps its classifier and delegates
every write. The writer is atomic, refuses an unknown key or a malformed date, refuses to
overwrite an existing verification without `force`, and **verifies the edit parses and
preserves the entry count before replacing the file** — it edits Python source text, and a
silently dropped entry would read to the gate as a parameter that never needed verifying.

So a `stage13_status='green'` contradicted by open blockers means **a past review has been
invalidated by newly-minted findings** — the fix is to re-run Stage 13, not the counts
writer.

## 7. Cost

The suite's cost concentrates in a couple of expensive checks, both now scoped to what changed:
`axiom_closure_allowlist` (input-fingerprint memo) and `paper_latex_compiles` (per-draft
content-hash cache). Everything else finishes fast. See
[`VALIDATION_ARCHITECTURE.md`](VALIDATION_ARCHITECTURE.md#5-change-scoping) for the caches
and the hazard they carry.

Measure rather than quote: `validate.py` prints its own elapsed time, and `--no-memo` gives
the cold number.

---

*Why there is no scheduled CI, and what a runner would have to fix first (mtime freshness is
meaningless on a fresh clone): `docs/audits/2026-08-04-qa-qi-infrastructure/CI_DEFAULTS_ASSESSMENT.md`.*
