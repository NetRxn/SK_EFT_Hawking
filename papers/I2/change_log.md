# Bundle I2 — Change Log

_Initial bookkeeping created 2026-05-01T04:18:23Z by `scripts/bundle_source_manifest.py`. Append history accumulates as `scripts/bundle_append.py` invocations land._

## 2026-05-01T16:30Z — Phase 7a sub-wave 7a.3 initial draft

I2 fresh-authored as a synthesis-driven new composition from
Lean-module substrate. Per `docs/PAPER_DRAFT_MAPPING.md`, I2 has
zero per-paper-draft sources (it is sourceless in the per-paper
mapping sense); per `docs/PAPER_STRATEGY.md` §2.4 the content
substrate is Phase 5c VerifiedJackknife + Phase 5o Wave 4
lean-tensor-categories + Phase 5o Wave 5 Mathlib upstream
coordination.

Section structure (9 sections / 820 lines):

- §1 Introduction — split-audience framing (applied physics +
  formal-verification readers); contributions list.
- §2 VerifiedJackknife — 7 definitions (sampleMean, deleteOneSum,
  jackknifeMeanStat, jackknifeVariance, autocovariance,
  intAutocorrTime, effectiveSampleSize) + 4 theorems
  (jackknifeVariance_nonneg, autocovariance_zero_nonneg,
  intAutocorrTime_uncorrelated, intAutocorrTime_ge_half).
  Probability-theory-free framing: estimators are deterministic
  functions on finite samples, not random variables.
- §3 Categorical hierarchy — 4 modules (KLinearCategory,
  FusionCategory, SphericalCategory, RibbonCategory) covering
  Pivotal → Spherical → Balanced → Ribbon → Fusion → Modular.
  First-formalization claim: BalancedCategory + RibbonCategory +
  ModularTensorData are the first formalizations in any proof
  assistant.
- §4 Hopf algebra extensions — 4 modules (QuantumGroupHopf,
  Uqsl2Hopf, Uqsl2AffineHopf, Uqsl3Hopf), 86 declarations.
  First-formalization claim: U_q(sl_2) is the first non-trivial
  Hopf algebra in any proof assistant; U_q(ŝl_2) the first
  affine quantum group; U_q(sl_3) the first rank-2 quantum group.
- §5 Decidable algebraic number fields — 9 modules (QSqrt2,
  QSqrt3, QSqrt5, QCyc3, QCyc5, QCyc5Ext, QCyc15, QCyc15SqrtPhi,
  QCyc16), 162 declarations. First-formalization claim:
  decidable-cyclotomic-plus-quadratic-extension infrastructure
  with composable decidable equality.
- §6 Concrete MTC instances — 11 modules (SU2kFusion, SU2kMTC,
  SU2kSMatrix, SU3kFusion, SU3k2SMatrix, SU3k2FSymbols,
  IsingBraiding, IsingGates, FibonacciBraiding, FibonacciMTC),
  265 declarations. First-formalization claim: SU(2)_k fusion
  (k=1..5) computed *from* a quantum group rather than postulated;
  SU(3)_k=2 first rank-2 level-k formalization; Ising +
  Fibonacci as ModularTensorData instances.
- §7 Mathlib upstream coordination — R1/R2/R3
  relationship-building gate (Zulip introduction +
  AI-tool-assistance disclosure + PR-strategy discussion); 4-PR
  atomic sequence (PR-1 QSqrt2/ComputableAdjoinRoot bridge → PR-2
  PivotalCategory/RibbonCategory → PR-3 QuasitriangularBialgebra/
  RibbonHopfAlgebra → PR-4+ MTC instances). Software-only
  fallback path documented for Mathlib-acceptance delay.
- §8 Reusability — design choices supporting general reuse (zero
  physics-specific imports, Mathlib-pinned-not-HEAD-dependent,
  composable decidable arithmetic). Downstream applications:
  topological-QFT formalization, fault-tolerant QC certification,
  lattice statistics, emergent-MTC BH entropy, anomaly
  classification.
- §9 Discussion — related work (Steinberg pivotal-Coq, Agda cubical
  MTC partial impl, Isabelle/AFP Tensor Networks); limitations
  (no Drinfeld center yet, no RT 3-manifold construction yet, no
  probability-theory layer for VerifiedJackknife yet); future
  extensions (Drinfeld center, SU(2)_k k=6,7,8,
  LinearAlgebra.Eigenvalues.Concrete extension).

Bookkeeping: `bundle_metadata.json` `last_lift` set to
2026-05-01T16:30:00Z; `stage13_redo_required: true`; all stage
statuses pending. `append_log.json` initialized with single
synthesis event referencing 28 Lean modules.

Stage-13 redo required: yes. Reviewer triple (Stage 9/10/13) to be
invoked next; per user directive 2026-05-01 they run as
background processes against the bundle target I2.

## 2026-05-06 — Lift-section from `_phase6n_W1b_lean_only` (§5)

- Source title: SymTFT audit substrate
- Lift action: Lift-section
- Insertion point: §5
- Stage-13 redo required: yes
- Notes: D.2 sidebar: Phase 6n W1b lean-tensor-categories companion (SymTFTAudit substrate is Mathlib-grade in-program build; Phase 5o W5 cross-bridge)

## 2026-05-11 — Stage-13 fix-pass (papers/AutomatedReviews/2026-05-11-1550-bundle-stage13/I2.md)

Closed 17 of 20 findings (8 BLOCKER + 6 REQUIRED + 3 RECOMMENDED) and accepted 3 (7.4 + 1.1 registry-bookkeeping; 5.7 redundant with 5.1-5.3 removal pass). 20 supersession-ledger entries appended to `docs/review_finding_supersessions.json` (entries 633-652).

Substantive fixes:

- **BLOCKER 3.1** Verlinde scope: §6.1 prose corrected from "for the cases up to k=5" to k=1,2 only with explicit theorem enumeration (matches SU2kSMatrix.lean module docstring).
- **BLOCKER 3.2** FibonacciBraiding hexagon: §6.4 rewritten — pentagon reattributed to FibonacciMTC.lean (`fib_pentagon`, line 106, native_decide); hexagon claim retracted, no "in flight" hedge per discipline override.
- **BLOCKER 3.3** RibbonCategory inheritance: §3.1 corrected to match actual class declaration ("extends BalancedCategory (with RigidCategory as typeclass parameter)" rather than fabricated "extends BalancedCategory, PivotalCategory"); future Pivotal-aligned refactor flagged as separate task.
- **REQUIRED 3.4** SU(3)_k=2 hexagon scope: §6.2 softened to "F-matrix on Fibonacci sub-block (F^2 = I involution proven; full F-symbol catalog + hexagon/pentagon deferred)".
- **BLOCKER 5.1/5.2/5.3** First-claim removal (10 instances + cleanup): all 10 enumerated instances + abstract's 5-item packaging + §9.1 "to the best of our knowledge" packaging + §1 "have never been formally verified in any proof assistant" softened to neutral scope description / "as of our 2026 prior-art sweep" framing. Zero "first" priority-claims remain (verified via grep).
- **REQUIRED 5.4** IsolatedHorizonHypotheses paragraph: "Phase 6j Wave 1" wave-history jargon removed; bundle D3 substituted for broken sec:reusability flagship cross-paper ref; public-facing description of gauge assumptions added.
- **REQUIRED 5.5** Fault-tolerant QC certification overclaim: section bullet lead softened from "certification" to "infrastructure"; FibonacciUniversality.lean cited with explicit non-shipped-named-theorem flag.
- **RECOMMENDED 5.6** "in preparation" / "in active development": abstract + §9.3 rephrased to neutral forward-looking.
- **BLOCKER 7.1/7.2/7.3** Count drift: all 9 number-field per-module counts + cumulative 164→207 + Hopf-layer 101→114 + 4 Hopf per-module counts + abstract ~640→~695 refreshed against canonical Lean source (grep-verified).
- **REQUIRED 6.1** intAutocorrTime_uncorrelated window-bound: §2.2 enumerated theorem reads "W with W+1 < n" matching Lean theorem statement at VerifiedJackknife.lean:109-114.
- **REQUIRED 8.1** tau_int illustrative value: §1 tagged "(a worked-example value, not a measured one in this paper)".
- **RECOMMENDED 4.1** turaev2010 bibitem aligned with CITATION_REGISTRY (`V.~G.~Turaev`).
- **RECOMMENDED 7.5** wolff2004 bibitem amended with arXiv:hep-lat/0306017.

Accepted as Stage 14 QI candidates (registry/source-maintenance only, no paper change):

- **RECOMMENDED 7.4**: VerifiedJackknife.lean:138 docstring "1 sorry" is stale (file is sorry-clean); paper does not reproduce this stale string. Stage 14 QI: `lean_docstring_audit.py`.
- **RECOMMENDED 1.1**: wolff2004 + mathlib4 CITATION_REGISTRY entries missing `arxiv_verified=True` / `doi_verified=True` bookkeeping fields; non-paper finding.
- **REQUIRED 5.7**: prior-art ledger absence — resolved by 5.1+5.2+5.3 first-claim removal pass; no first-claims remain.

QI candidates surfaced (Stage 14 candidates):

- `scripts/lean_docstring_audit.py` — flag "FIRST", "first formalization", "N sorry" patterns and cross-check sorry counts against actual file content.
- `scripts/update_counts.py` per-bundle macros — extend to emit `\iiNumberFieldDecls`, `\iiHopfDecls`, `\iiCategoricalDecls`, `\iiInstancesDecls`, etc., for I2-class count-heavy bundles. Closes the count-drift class for good.

LaTeX compile clean (14 pages, 1200339 bytes). validate.py citation_primary_sources_present PASS (no new bibitems added; all references registry-resident). Stage-13 redo: re-runnable; expect GREEN.

## 2026-06-10 — Review-2026-06-05 weakness fix: Verlinde k=3,4,5 full tables + Fibonacci hexagon (Lean-first, prose synced)

Lean ships (same commit):

- `lean/SKEFTHawking/SU2kSMatrix.lean` 20 → 259 declarations (245
  theorems): k=3 4×4 S-matrix over ℚ(φ) with FULL 64-fiber Verlinde
  table (`verlinde_k3_full`); k=4 5×5 over ℚ(√3), 125 fibers
  (`verlinde_k4_full`); k=5 6×6 over ℚ(2cos(π/7)) with PROVEN cubic
  minimal polynomial `c7_cubed : c₇³ = c₇² + 2c₇ − 1` (casus
  irreducibilis — no quadratic radical form), 216 fibers
  (`verlinde_k5_full`); every fiber checked against `su2kFusion` of
  `SU2kFusion.lean`; S·Sᵀ = I unitarity + det S ≠ 0 at each of
  k=3,4,5; row-0 trig ties (`S_k3_row0_sin` / `S_k4_row0_sin` /
  `S_k5_row0_sin`). Kernel-pure: decide / norm_num / ring /
  linear_combination only; no native_decide, no maxHeartbeats; axiom
  closure of `verlinde_k5_full` + `S_k5_unitary` =
  propext + Classical.choice + Quot.sound (lean_verify).
- `lean/SKEFTHawking/FibonacciBraiding.lean` 55 → 70 declarations
  (32 → 45 theorems): hexagon identity in BOTH orientations as named
  kernel-pure theorems — `fib_hexagon_R_{00,01,10,11}` +
  `fib_hexagon_R_vacuum` (Rτ² = R₁) and `fib_hexagon_Rinv_{00,01,10,11}`
  + `fib_hexagon_Rinv_vacuum` — with proven inverses `R1_mul_R1_inv` /
  `Rtau_mul_Rtau_inv` (`ext <;> simp` over QCyc5; zero new
  native_decide). Header + module summary updated to distinguish the
  kernel-pure §5 hexagon block from legacy native_decide sections;
  duplicate `## 8` section header resolved (Module Summary → `## 9`).

Paper edits (count convention `grep -cE '^\s*(noncomputable\s+)?(def|abbrev|theorem|lemma|structure|class|inductive|instance)'`; stated HEAD counts 20 / 55 / "32 theorems" reproduced exactly before recounting):

- §6.1 Verlinde passage: k=1,2-only limitation REPLACED by k=1..5
  coverage — representative k=1,2 theorems retained by name + full
  tables `verlinde_k3_full` / `verlinde_k4_full` / `verlinde_k5_full`
  (4³=64, 5³=125, 6³=216 triples) + unitarity/modularity at each
  level + the ℚ(2cos(π/7)) cubic-minimal-polynomial substrate clause;
  SU2kSMatrix count 20 → 259 (245 theorems).
- §6.4 Fibonacci passage: "hexagon not yet shipped" limitation (the
  2026-05-11 Stage-13 BLOCKER 3.2 retraction) REPLACED by the shipped
  named theorems, both orientations, with the ℚ(ζ₅)-vs-ℚ(√5) hosting
  rationale; pentagon remains attributed to `FibonacciMTC.lean`;
  FibonacciBraiding count 55 → 70 (45 theorems); stale "largest
  single instance file" → "second-largest (after SU2kSMatrix.lean)".
- Aggregates: §6 ten-file instance total 295 → 549; abstract library
  total ~695 → ~949. SU3k2FSymbols deferral sentence (~§6.2, a
  different file/claim) intentionally untouched.

QI candidate surfaced (Stage 14): `figures/i2_fig3_mtc_instances.png`
component-status cells may now understate SU(2)_{3,4,5} Verlinde
coverage (figure regeneration runs through the canonical
visualizations pipeline, out of scope for this text-sync commit).

Gates: `lake build` clean (9248 jobs); `validate.py --check
lean_source` PASS; pdflatex ×2 clean (zero errors, zero undefined
references).

## 2026-12-27: manuscript rewritten as one paper, "Modular data of SU(2)_k at every level in Lean 4"

**Structure after the referee report.** Core: sine S matrix, Verlinde formula, modular relation, even Gauss
sum, with proof outlines read from the Lean; then what the conditions do not determine (`isingAny`, Ising
against SU(2)_2). Ising and Fibonacci pentagon and hexagon kept. Fibonacci density is a remark, SU(3)_2 one
sentence, quantum groups one paragraph. The number-field and category-class sections are reduced to one
subsection and one paragraph; Figure `fig:classes` is not used. Statistics removed. Removed text is in the git history of this file.

**Referee corrections.** Realized Ising classes are c = nu/2 mod 8, nu odd (DGNO App. B, checked in arXiv
0906.0620). Ising hexagon is for R only; hexagon files re-enter F as constants with no identification theorem.
SU(N) statement restricted to N >= 3. Compiled-evaluation list is complete for the cited theorems.
Items 5, 6, 7 and 12 of the list below now concern only the saved sections or the density remark.
References added: Kac-Peterson, DGNO, Loeffler-Stoll, Raya-Eberl, Pous, Carlier, ViCAR.

Compiles with pdflatex, zero errors, from `papers/I2/` with `docs/counts.tex`. Depends on four new
modules being merged: `QuadraticGaussSumEven`, `SU2kSineSMatrix`, `SU2kSMatrixSine`, `SelfDualModularData`.

**New lead result.** SU(2)_k numerical modular data for every k (orthogonality, Verlinde, (ST)^3 with
c = 3k/(k+2)), stated as necessary conditions. Title, abstract and section order changed to lead with it.

**Claims, by defect number**
1. Fusion computed from the quantum group: cut. `su2kFusion` is described as a combinatorial rule.
2. Quasitriangular and ribbon Hopf algebras: cut, listed as not constructed.
3. MTC instances and T matrix: repaired by `SelfDualModularData` (all k, Ising, Fibonacci).
4. Semisimple, spherical, associativity: reworded to what each class or record requires; no instances.
5. q = 1 and transcendental q: cut; q is formal over Laurent polynomials.
6. Pseudovalues: corrected to delete-one values, repaired by `jackknife_mean_case`; off-by-one story cut.
7. tau_int: hypotheses restricted to window lags, counterexample added, `effectiveSampleSize_le_n` added.
8. Ising R symbols: signs corrected, c = 1/2; `ising_vs_su2k2` separates Ising from SU(2)_2.
9. Decidable number fields: reworded to coordinate types; two CommRing instances, no Field instance.
10. sqrt(phi): needed for the symmetric unitary F gauge, not for T.
11. Sine formula and k = 1, 2 Verlinde tables: repaired by `S_kN_eq_sine`, `verlinde_k1_full`, `verlinde_k2_full`.
12. Commutator span implies density: cut; the density remark cites `FKLW.fibonacci_density_F21_unconditional`.

**Also cut:** typed declaration counts, entropy and Z16-anomaly applications, SU(2)_3 x SU(3)_1 field claim,
unsupported prior-art claims, licence statement, external repository, contribution timeline.

**Figures: all five PNGs removed from the text; none can be made true by its caption.**
- fig1 hierarchy: retire, or redraw if the category classes return. Pivotal is not between Balanced and Ribbon, Spherical is missing, there is no
  FusionCategory class, ModularTensorData has no categorical input. A corrected TikZ version is in `paper_draft_v1.tex`.
- fig2 modules: regenerate from actual imports; most drawn edges do not exist.
- fig3 instances: replaced by the tables. Wrong SU(2)_4 and SU(3)_2 dimensions, SU(2)_4 field, Verlinde status.
- fig4 jackknife: remove the arrow ge_half -> autocovariance_zero_nonneg, fix literal `<tt>` and the test file
  name, add the `VerifiedStatistics` theorems.
- fig5 upstream flow: retire; it shows an internal plan.

**Metadata follow-up:** add the new headline theorems to the apex list and regenerate counts; correct the
stale "sorry" and "pseudovalue" docstrings in `VerifiedStatistics`/`VerifiedJackknife`.
- Associativity of the fusion rule at every level is now a corollary (`su2kFusion_assoc`).
- Figures: the five earlier PNGs and their generators are removed. `i2_fig1_gauss_partial_sums` and `i2_fig2_ising_twist_circle` replace them. `figures/figure_review_report.json` describes the removed figures; the new ones need their own review.
- Second independent read applied: the spiral's centre, the count of Ising hexagon equations, attribution of `ising_family_rel` and `transpose_eq_of_rel`, placement of the Lean names, figure labels.
- Added the Frobenius-Schur condition (`FrobeniusSchurIndicator`, stacked on PR 577). Rowell, Stong and Wang, Example 2.2, already describe this family and its restriction and are credited.

## 2026-12-27 — Deregister-lean-modules

- Modules deregistered: `FusionCategory`, `IsingGates`, `KLinearCategory`, `QCyc15`, `QCyc15SqrtPhi`, `QCyc3`, `QCyc5Ext`, `QSqrt3`, `QuantumGroupHopf`, `SU3k2FSymbols`, `SU3k2SMatrix`, `SU3kFusion`, `SphericalCategory`, `SymTFTAudit.DeligneTensor`, `SymTFTAudit.DrinfeldCenter`, `SymTFTAudit.FreeKLinearCategory`, `SymTFTAudit.FreeKLinearMonoidal`, `SymTFTAudit.WittClass`, `Uqsl2AffineHopf`, `Uqsl3Hopf`, `VerifiedJackknife`
- Stage-13 redo required: no (no content changed — this records a dependency the
  draft already does not have)
- Rationale: The paper is now about the modular data of SU(2)_k and the Ising and Fibonacci models. It no longer covers the statistical estimators, the category-class hierarchy, SU(3)_k, or the affine and rank-two quantum groups. None of these modules is named in the draft or used by its headline theorems.

## 2026-12-27 — Prose-revision-bookkeeping (bookkeeping)

- Source: (none — bookkeeping event)
- Lift action: Prose-revision-bookkeeping
- Insertion point: (n/a)
- Stage-13 redo required: no
- Notes: Registers the modules behind the rewritten paper (PRs 577 and 581). RibbonCategory and SU2kFusion stay registered because the headline theorems depend on them.

- The apex list names theorems only. `su2kModular`, `isingAny` and `fibModular` are definitions and were removed from it.
- `bundle_counts.tex` regenerated after PRs 577 and 581 merged.
- The three tables are generated from `tables.py`, which checks each closed form against `formulas.py`.
