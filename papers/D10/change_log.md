# Bundle D10 — Change Log

_Initial bookkeeping created 2026-06-30T01:38:56Z by `scripts/bundle_source_manifest.py`. Append history accumulates as `scripts/bundle_append.py` invocations land._

## 2026-06-30 — Lift-section from `D10_initial_draft` (§1)

- Source title: Kernel-Verified Foundations of Computational Quantum Chemistry & Open-System...
- Lift action: Lift-section
- Insertion point: §1
- Stage-13 redo required: yes
- Notes: Sourceless synthesis: substrate is 11 Lean modules across Phases 6BA (NEGF transport), 6BB (DFT foundations), 6BC (Lindblad/GKSL open-system dynamics); no per-paper-draft sources. First content-lift of the 2026-06-29-authorized D10 bundle.

## 2026-06-30 — Bundle D10 draft-GREEN (Stage 9/10/13 reviewed clean)

- **§7 authoring:** fresh-authored synthesis paper (`paper_draft.tex`) across the three verified layers, exact live theorem references throughout, honest novelty carve-outs (per `prior_art_novelty.md`); `bibliography.bib` authored. LaTeX compile gate PASS (pdflatex + bibtex clean, all refs/citations resolve).
- **Stage 9 (figures):** GREEN (n/a — theory paper, no figures in the initial tight synthesis draft).
- **Stage 10 (claims review):** GREEN — 0 FAIL / 0 WARN. All 31 theorem refs resolve; `#print axioms`-verified 7 headline theorems kernel-pure `{propext, Classical.choice, Quot.sound}`; novelty carve-outs + disclosed-Prop honesty confirmed.
- **Stage 13 (adversarial review):** 0 BLOCKER, 4 MAJOR, 2 MINOR — pass criterion (0 BLOCKER) met. All 4 MAJOR fixed and recorded in `docs/review_finding_supersessions.json` (`review:2026-06-30:D10-stage13:M1..M4`): M1/M2 citation-author corrections (CoqQ → Strub/Liu; Lean Stein → Meiburg/Lessa/Soldati); M3 §2 disclosed-hypothesis scoping (now consistent with §6); M4 abstract qualifies the conditional DFT self-adjointness apex. MINOR m1 (Gate-10 Kato–Rellich Mathlib scope check) confirmed + recorded.
- **§13 exit:** dashboard + heatmap regenerated (D10 → 🟢 GREEN); `validate.py --check bundle_consistency --check bundle_source_freshness` PASS. Two registry/tooling two-digit-bundle gaps fixed en route (`bundle_migration._DEST_BUNDLE_RE`; `bundle_readiness.{bundle_order,tier_map}`) — these also unblock the future D11 lift.
- **Status:** **draft-GREEN, reviewed clean.** The draft is a tight 4pp synthesis; expansion toward the ~40pp target + figures (conductance staircase, three-layer architecture, decay envelope) is future work, not review-blocking. First content-lift of the D10 bundle. Phase 7 (D10 first-lift).

## 2026-12-27 — Molecular section brought in line with the proved results

- **Added:** essential self-adjointness on the Schwartz core and on compactly supported functions, the closure identity, the H² domain, spin and the antisymmetric subspace, E₀ as the least point of the spectrum, and the explicit bound E₀ ≥ −N Z² m/(2ħ²) (−4 Hartree for helium). New section "Electrons: domain, antisymmetry and an energy bound".
- **Withdrawn:** the three priority claims, and the statement that a prior-art search found no existing formalization. Other public Lean repositories now have molecular self-adjointness and the GKSL theorem; see `prior_art_novelty.md`.
- **Corrected:** PhysLib at the pinned revision has the Kato–Rellich criterion for essentially self-adjoint operators, so the draft no longer says it had to be built because the library lacks it, or that every Kato–Rellich application needs `IsRelBounded.extend_to_closure`.
- **Corrected:** the kinetic cross terms are non-negative, not zero (`integral_cross_kinetic_eq`); the seed estimate is written with Σpᵢ² = −ħ²Δ; the values of a and b belong to the proof of `coulomb_isRelBounded_core`, not its statement; the transport layer does not use PhysLib's unbounded-operator API.
- **Updated:** the DFT gap. A finite E₀ and the non-strict variational inequality are now theorems; a minimiser, the strict inequalities and the density map are still missing.
- **Unchanged:** the results of the transport and open-system sections.

## 2026-12-28 — The constrained search is constructed from electron states

- **Added:** Sec. V states the Levy–Lieb structure built from antisymmetric electrons with spin (`electronLevyLiebData`), the split of the energy into internal energy and ∫ n v (`ElectronState.energy_eq`), and E₀ = inf over densities of F_LL[n] + ∫ n v (`groundStateEnergy_eq_iInf_levyLieb`).
- **Scope:** states are in the operator domain (H² components), not the full energy space H¹. No minimiser is shown to exist and the densities are not characterised. No priority: `lean_dft` has the spinless versions.
- **Corrected:** Table I, the abstract, introduction, synthesis and conclusion no longer say that nothing inhabits the density-functional layer. The Hohenberg–Kohn theorems are the negative case: nothing is shown to satisfy their assumptions.
- **Corrected:** the strict inequalities are hypotheses of the uniqueness theorem, not fields of `GroundStateData`, whose one condition holds for any electron state.
