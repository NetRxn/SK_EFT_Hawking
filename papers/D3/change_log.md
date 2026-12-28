# Bundle D3 — Change Log

_Initial bookkeeping created 2026-05-01T04:18:23Z by `scripts/bundle_source_manifest.py`. Append history accumulates as `scripts/bundle_append.py` invocations land._

## 2026-12-28 — Horizon boundary condition

- The five requirements are the ones of `H_HorizonBoundaryCondition`: the area law `S(A)/A` replaces `8 ∣ c₋`, and monotonicity holds from `A₀` on. SU(2)_k with `k ≥ 2`, the Fibonacci category and its double meet the condition. `8 ∣ c₋` is described separately, as necessary for a gapped edge. The reference to Walker and Wang supported only the removed requirement.

## 2026-12-27 — Induced constants, evaporation law, mass-gap scope and lattice section

- **Counts (#465).** `N_f` counts Dirac fields and `N = 2N_f` two-component fermions. `G_N = 6π/(N_f Λ²) = 12π/(NΛ²)`, `G_c = 4π²/(N_f Λ²) = 8π²/(NΛ²)`, ratio `3/(2π)`. The entropy density, `a_4`, Stelle coefficients, torsion amplitude and `M_c` follow.
- **Evaporation (#472).** The two-branch account is replaced by the first-order law `T ∝ (1 − 6ζ/x²)/x`. It heats down to `M_c` exactly when `ζ ≤ 2/9`; below `M_c` the sign is not determined. New figure `fig_first_order_evaporation_law.png`.
- **Gapped phase.** `CondensationGravityRatio.newtonG_eq_of_minimum` gives `α_ADW = G/G_c` in the mass-gap model. Two of the three structural conditions on `α_ADW` are not met there.
- **Scope of `G_c` (#586, #598).** `G_c` and results that use it refer to the mass-gap model. The string-net coupling is stated as a power-counting estimate.
- **Lattice (#474).** The averaged tetrad is not an order parameter; the section states which observables are.
- **Torsion (#629).** The background spin density is the scale `T_CMB³ = 1.3e-38 GeV³`, ten times the earlier input, and is stated as an upper estimate. The amplitude is 1.03e-76 GeV, 45 orders below the bound.
- **Horizon category.** The boundary condition excludes abelian categories. The text no longer says that it selects the category.
- Sources added: Fursaev 1995; Frolov, Fursaev and Zelnikov 1997; Visser 2002.

## 2026-05-31 — Stage-13 finding remediation: 🔴 RED → 🟢 GREEN

Closed the 5 pre-existing blocker-class findings holding D3 at RED (CitationIntegrity / NarrativeGrounding on source papers paper22, paper36; never recorded in the supersession ledger):

- **`…paper22_ew_phase_transition:1.2` (×3 review rounds, CitationIntegrity major):** FIXED — `doi_verified` flipped None→True for CsikorFodorHeitger1999, KLRS1996, ButtazzoEtAl2013, ShaposhnikovWetterich2010 after **Crossref API** verification (title+author+year match).
- **`…paper36_center_symmetry:1.4` (CitationIntegrity major):** FIXED — `doi_verified` flipped for Polyakov1978, SvetitskyYaffe1982, PelissettoVicari2002, KovtunSonStarinets2005, KitaevAnyons2003 (Crossref-verified); KosPolandSimmonsDuffin2016 + HofmanIqbal2018 already verified.
- **`…paper36_center_symmetry:4.1` (NarrativeGrounding major):** FIXED — QGP η/s ≈ 0.10–0.20 value grounded by registering Crossref-verified primary source `HeinzSnellings2013` (Annu. Rev. Nucl. Part. Sci. 63, 123 (2013)); the notebook already attributes it.

All recorded in `docs/review_finding_supersessions.json`. Post-remediation: D3 open=5 (all minor), blockers=0 → 🟢 GREEN.

## 2026-05-04 — Lift-letter from `paper25_gravitational_waves` (§6)

- Source title: GW170817 vs vestigial graviton
- Lift action: Lift-letter
- Insertion point: §6
- Stage-13 redo required: yes
- Notes: GW170817 vestigial-graviton falsification (cross-bridge to L1 already GREEN); same numerical Δc/c constraint

## 2026-05-04 — Lift-section from `paper3_gauge_erasure` (§3)

- Source title: Gauge erasure
- Lift action: Lift-section
- Insertion point: §3
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper5_adw_gap` (§4)

- Source title: ADW gap equation
- Lift action: Lift-section
- Insertion point: §4
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper23_linearized_efe` (§5)

- Source title: Linearized EFE + FLRW
- Lift action: Lift-section
- Insertion point: §5
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-letter from `paper27_bh_thermodynamics_four_laws` (§8)

- Source title: BCH four laws by regime
- Lift action: Lift-letter
- Insertion point: §8
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper26_bh_entropy` (§9)

- Source title: BH entropy from MTC counting
- Lift action: Lift-section
- Insertion point: §9
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper44_riemannian_connection` (§22.5)

- Source title: Lorentzian metric typeclass + Levi-Civita Christoffel uniqueness + full coord...
- Lift action: Lift-section
- Insertion point: §22.5
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper40_higher_curvature` (§16)

- Source title: Higher-curvature Stelle-basis structure at order a₄
- Lift action: Lift-section
- Insertion point: §16
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper42_nonlinear_efe` (§17)

- Source title: Variational nonlinear EFE Decision Gate biconditional + multi-channel PPN
- Lift action: Lift-section
- Insertion point: §17
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper41_diff_invariance` (§18)

- Source title: Nonlinear diff invariance order-by-order
- Lift action: Lift-section
- Insertion point: §18
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper39_heat_kernel_expansion` (§15)

- Source title: Heat-kernel a₀, a₂, a₄ from Christensen-Duff Dirac
- Lift action: Lift-section
- Insertion point: §15
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper22_ew_phase_transition` (§13)

- Source title: EW phase transition
- Lift action: Lift-section
- Insertion point: §13
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper33_ewbg_chirality_wall` (§13.5)

- Source title: EW baryogenesis ↔ chirality wall
- Lift action: Lift-section
- Insertion point: §13.5
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper20_scalar_rung` (§11)

- Source title: Scalar rung
- Lift action: Lift-section
- Insertion point: §11
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper21_majorana_rung` (§12)

- Source title: Majorana rung
- Lift action: Lift-section
- Insertion point: §12
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper36_center_symmetry` (§19)

- Source title: Confinement
- Lift action: Lift-section
- Insertion point: §19
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper37_chiral_ssb` (§19.5)

- Source title: Chiral SSB / GMOR
- Lift action: Lift-section
- Insertion point: §19.5
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper38_cfl` (§19.7)

- Source title: CFL color-flavor locking
- Lift action: Lift-section
- Insertion point: §19.7
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper35_qec_holography` (§9.5)

- Source title: QEC-Holography bridge
- Lift action: Lift-section
- Insertion point: §9.5
- Stage-13 redo required: yes
- Notes: Phase 7c stub

## 2026-05-04 — Lift-section from `paper42b_cc_emergent` (§21)

- Source title: Cosmological constant in emergent form
- Lift action: Lift-section
- Insertion point: §21
- Stage-13 redo required: yes
- Notes: Cosmological-constant reproduction; Phase 7c stub

## 2026-05-04 — Lift-section from `paper43_einstein_cartan` (§22)

- Source title: Einstein-Cartan torsion from ADW spin current
- Lift action: Lift-section
- Insertion point: §22
- Stage-13 redo required: yes
- Notes: Einstein-Cartan torsion; Phase 7c stub

## 2026-05-06 — Lift-section from `_phase6n_W1a_lean_only` (§6)

- Source title: BEC SK-EFT geometric envelope (NOT Gevrey-1)
- Lift action: Lift-section
- Insertion point: §6
- Stage-13 redo required: yes
- Notes: D.2 absorption: Phase 6n W1a transport NO-GO landscape (substrate IS geometric envelope, not Gevrey-1; decouples asymptotic verdict from explicit γ_2^(loop))

## 2026-05-06 — Lift-section from `_phase6n_W2c_lean_only` (§3)

- Source title: LDP linear-response framework
- Lift action: Lift-section
- Insertion point: §3
- Stage-13 redo required: yes
- Notes: D.2 absorption: Phase 6n W2c Crooks-on-analog-Hawking entry-point + W-form GC structural anchor + IsLDPRateFunction abstract

## 2026-05-06 — Lift-section from `_phase6o_W1a_lean_only` (§3)

- Source title: Boostless / Carrollian soft-theorem program: `SoftTheorems/Boostless.lean` (I...
- Lift action: Lift-section
- Insertion point: §3
- Stage-13 redo required: yes
- Notes: D.2 absorption: Phase 6o W1a analog-horizon Strominger triangle closure + ADW graviton subleading factor with Goldstone-broken-boost content

## 2026-05-06 — Lift-section from `_phase6o_W1b_lean_only` (§6)

- Source title: G4 Kerr-Schild double-copy on Petrov-D analog gravity
- Lift action: Lift-section
- Insertion point: §6
- Stage-13 redo required: yes
- Notes: D.2 absorption: Phase 6o W1b vestigial-graviton landscape: Kerr-Schild double-copy on Petrov-D acoustic + 3-obstruction strong-form BCJ NO-GO theorem-pair

## 2026-05-06 — Lift-section from `_phase6o_W3b_lean_only` (§6)

- Source title: I3 Itô + LDP-α + LDP-β substrate (`Itô/StochasticIntegral.lean` + `Itô/Quadra...
- Lift action: Lift-section
- Insertion point: §6
- Stage-13 redo required: yes
- Notes: D.2 absorption: Phase 6o W3b Itô-time form W-form GC + Glorioso-Liu monotonicity cross-bridge via LDPCompatibleSKEFT typeclass

## 2026-05-06 — Lift-section from `_phase6o_W1c_writeup` (§10)

- Source title: G1 NO-GO writeup at `temporary/working-docs/phase6o/wave_1c_NO-GO_writeup.md`...
- Lift action: Lift-section
- Insertion point: §10
- Stage-13 redo required: yes
- Notes: D.2 absorption: Phase 6o W1c G1 NO-GO writeup (parallel to 6n.η) — 3 structural obstructions: unitarity→KMS replacement breaks EFT-positivity; crossing has no doubled-contour analog; SDP feasibility breaks on complex contour

## 2026-05-06 — Lift-section from `_phase6o_W2a_lean_only` (§17)

- Source title: APS-η for analog horizons
- Lift action: Lift-section
- Insertion point: §17
- Stage-13 redo required: yes
- Notes: D.2 absorption: Phase 6o W2a heat-kernel APS-η substrate cross-bridge (BEC + ADW parity-symmetric → η = 0; ³He-A non-degenerate cell → substantive APS boundary correction)

## 2026-05-11 — Freshness-bookkeeping (bookkeeping)

- Source: (none — bookkeeping event for Stage-13-sweep freshness cleanup)
- Lift action: Freshness-bookkeeping
- Insertion point: (n/a)
- Stage-13 redo required: no
- Notes: 2026-05-11 Stage-13-sweep freshness cleanup: paper40_higher_curvature tables (c_riem_anchor_at_Nf_27.tex, c_riem_pulsar_orders_below.tex) regenerated at 12:56. D3 bundle paper_draft.tex does NOT \input source paper tables; bundle compile path unaffected. No bundle content change required; last_lift bumped.

## 2026-05-12 - Prose-revision-bookkeeping (bookkeeping)

- Source: (none - project-wide first-claim-removal prose revision)
- Lift action: Prose-revision-bookkeeping
- Insertion point: (n/a)
- Stage-13 redo required: no
- Notes: 2026-05-12 first-claim-removal: paper5_adw_gap conclusion ('first such derivation in the published literature' removed), paper20_scalar_rung abstract + conclusion rewritten to descriptive + prior-art paragraph reframed as 'Relation to existing libraries' (kept the survey content, dropped 'no prior formalization' framing), paper44_riemannian_connection signature-falsifier wording softened.

## 2026-05-31 — Freshness-bookkeeping (bookkeeping)

- Source: (none — bookkeeping event)
- Lift action: Freshness-bookkeeping
- Insertion point: (n/a)
- Stage-13 redo required: no
- Notes: Freshness-bookkeeping (LATE_PHASE6_ABSORPTION_PROTOCOL §3d case 1): source-paper mtime drift is ENTIRELY from auto-regenerated tables/*.tex artifacts (verified: the only files newer than last_lift in each stale source are tables/*.tex; every source paper_draft.tex mtime is OLD <= last_lift; git status clean so regenerated tables match committed content byte-for-byte = zero content change). Bundle compile path is decoupled: this bundle \input's only ../../docs/counts.tex, never any source-paper tables/ dir. No content lift warranted; no Stage-13 redo; reviewer triple remains valid (bundle stays GREEN).

## 2026-06-10 — Review-fix (review-2026-06-05 D3-Y1)

- Source: lean/SKEFTHawking/EmergentGravityBounds.lean (new §8, shipped this fix)
- Lift action: Prose-revision (Lean-backing upgrade)
- Insertion point: §4.1 (Perturbative Wen-ADW deficit)
- Stage-13 redo required: no (claim strengthened to match shipped Lean; no new physics claim)
- Notes: External review D3-Y1 (prose-outruns-Lean): the ≈1/6202 ≈ 1/6000 Wen/ADW ratio was cited with Lean backing only at the structural 1/1000 level. Shipped the promised lemma family in EmergentGravityBounds.lean — `wen_adw_ratio_eq` (closed-form identity G_Wen/G_c^ADW = α²N_f/(32π³), any Λ ≠ 0, N_f ≠ 0), `wen_adw_ratio_bracket` (sharp 1/6202 < ratio < 1/6201 at α = 1/5, N_f = 4, from Real.pi_gt_d6/pi_lt_d6), `wen_adw_factor_6000` (headline 1/6202 < G_Wen/G_c^ADW < 1/6000, single-line corollary as the draft promised). All kernel-pure ([propext, Classical.choice, Quot.sound] only). §4.1 sentence replaced: "the structural Lean bound at 1/1000 is the formally discharged inequality" → factor-6000 statement now formally discharged by the named shipped lemmas.

## 2026-06-10 — Review-fix (review-2026-06-05 D3-EV1 / D3-EV4 / D3-Y3)

- Source: (none — prose-precision + hedging remediation from the 2026-06-05 external review)
- Lift action: Prose-revision (provenance precision + first-claim hedging)
- Insertion point: abstract; §6 (GW170817); §17 (centre-matching); §22 (Levi-Civita); §24 (Penrose); §28 (cross-bundle bridges)
- Stage-13 redo required: no (claims weakened/hedged or made more precise; no new physics claim)
- Notes: (EV1) Abstract + §6 now state the asymmetric Abbott et al. GW170817 constraint −3e−15 ≤ Δc/c ≤ +7e−16 with the explicit conservative two-sided envelope |Δc/c| ≤ 3e−15 (previously only the symmetric envelope appeared in D3). (EV4) The χ_vest ∈ [0.1,10] natural range is now stated as a project-adopted order-unity naturalness window (±1 decade about the unit-normalised RPA bubble-integral scale O(Λ_UV²/16π²), same convention as α_ADW ∈ [0.1,10]) — verified against the cached Vergeles 2025 primary source (Lit-Search/Phase-5d/primary-sources/Vergeles2025.pdf, PRD 112, 054509 = arXiv:2506.00036v2 "Unitarity of 4D Lattice Theory of Gravity"): the paper proves lattice-theory unitarity and contains NO RPA bubble integral, NO susceptibility, and NO [0.1,10] range, so the range is honestly labeled a project modeling choice, not a published derivation. (Y3) All four first-formalization claims hedged with "to our knowledge"; the Penrose claim additionally scoped to its predicate-bundle level after a 4-search prior-art sweep found no GR-singularity-theorem formalization in any proof assistant (closest: Isabelle/AFP Schutz_Spacetime Minkowski axiomatics). New ledger papers/D3/first_claims.md mirrors the D8 Gate-10 pattern.

## 2026-06-10 — Source-reconciliation pass post external-review remediation (verification + disclosure block)

- Source: (none — per-source reconciliation against the 5 freshness-flagged sources)
- Lift action: Prose-revision-bookkeeping (verification pass; see paired bookkeeping event below)
- Insertion point: disclosure block only (unnumbered \section* before bibliography)
- Stage-13 redo required: no (no scientific-claim prose changed; only the standard process-mandated disclosure block added)
- Notes: Reconciled D3 against its 5 freshness-flagged sources (flagged by `validate.py --check bundle_source_freshness`, last_lift 2026-05-31T17:24:48Z).
  (1) `paper20_scalar_rung` — REAL change (commit 5207b72b, CHECK-24 calibration): project-status sentence now notes `gapped_interface_axiom` "since retired into the tracked Prop TPFConjecture". D3 carries NO project-axiom-count prose anywhere (grep: zero hits for gapped/TPFConjecture/one-axiom/\axiomcount) → no counterpart, no divergence.
  (2) `paper21_majorana_rung` — REAL change (same commit/theme, Table caption `\axiomcount` + TPFConjecture retirement note). D3 uses no count macros → no counterpart, no divergence.
  (3) `paper26_bh_entropy` — REAL change (same commit/theme: gaussianSaddleAsymptotic eliminability passage now notes gapped_interface_axiom "remains at that point ... itself since retired into the tracked Prop TPFConjecture"). D3 §7 (BH entropy) carries no AXIOM_METADATA/eliminability prose; Kaul–Majumdar theorem references unaffected ("remain unchanged in signature" per source) → no divergence.
  (4) `paper6_vestigial` — REAL change (same commit/theme: "4049 theorems (1 axiom)" status bullet now carries the TPFConjecture retirement note). D3 §10 (vestigial MC) has no project-status prose → no divergence.
  (5) `paper40_higher_curvature` — MTIME-ONLY noise: tables/c_riem_anchor_at_Nf_27.tex + c_riem_pulsar_orders_below.tex regenerated; `git log --since=2026-05-31` empty for the dir and `git status`/`git diff HEAD` clean (regenerated bytes identical to committed content). D3 \input's NOTHING (zero \input statements; empty papers/D3/tables/) → compile path fully decoupled. Recurrence of the 2026-05-11 bookkeeping case.
  Remediation-theme spot-checks all already absorbed in-tandem by commits ca0d0f36/f1a0829f/da05d435/5207b72b: asymmetric GW170817 bound (abstract L147–151 + §6 L628–636), project-adopted Vergeles naturalness-window phrasing (L145), Lean-backed factor-6000 bracket via `EmergentGravityBounds.wen_adw_factor_6000`/`wen_adw_ratio_eq`/`wen_adw_ratio_bracket` (§4.1 L446–455), 4× module-attribution fixes (CrooksAnalogHawking.jacobsonConsistent, BHThermodynamicsFourLaws.H_RegimePartition, PenroseSingularity.IsADWPenroseApplicable, BHEntropyMicroscopic.H_VerlindeKMLiteralSumDerivation). Zero residual divergence found; no claim prose edited this pass.
  DISCLOSURE: standard AI-disclosure block was clearly absent (no \section*, no Acknowledgments) → inserted docs/DISCLOSURE_TEXT.md §1 Variant A (register verdict re-confirmed live via scripts/aristotle_usage_by_bundle.py: D3 aristotle_used=yes, S1+S2, 7 modules/57 theorems) immediately before \begin{thebibliography}. Compile gate: pdflatex ×2 clean (57 pages, zero errors, no rerun warnings; disclosure renders on p. 53).
  freshness_stale deliberately NOT cleared (left true, last_lift left at 2026-05-31T17:24:48Z) per reconciliation-task direction — the coordinated AttributionContentSweep / Stage-13 re-review program owns the freshness lifecycle.

## 2026-06-10 — Prose-revision-bookkeeping (bookkeeping)

- Source: (none — bookkeeping event)
- Lift action: Prose-revision-bookkeeping
- Insertion point: (n/a)
- Stage-13 redo required: no
- Notes: 2026-06-10 source-reconciliation pass post external-review remediation: 5 freshness-flagged sources triaged — paper20_scalar_rung/paper21_majorana_rung/paper26_bh_entropy/paper6_vestigial REAL prose changes (all one theme: commit 5207b72b CHECK-24 calibration, gapped_interface_axiom-since-retired-into-tracked-Prop-TPFConjecture phrasing in per-paper formal-status passages) with NO D3 counterpart prose (bundle carries no project-axiom-count/status prose; grep-verified zero hits) hence zero divergence; paper40_higher_curvature MTIME-ONLY (regenerated tables byte-identical to HEAD, D3 has zero \input statements, compile path decoupled). Remediation themes (asymmetric GW170817 bound, project-adopted Vergeles window, Lean-backed wen_adw_factor_6000 bracket, 4x module-attribution fixes) verified already absorbed in-tandem via ca0d0f36/f1a0829f/da05d435/5207b72b. Standard DISCLOSURE_TEXT.md Variant-A block inserted (was clearly absent); pdflatex x2 clean 57pp. freshness_stale to be re-set true post-run per task direction (sweep program owns lifecycle).

## 2026-12-26: Source-scope corrections

- The Finazzi-Liberati-Sindoni paragraph names the two compared quantities as the condensate's grand-canonical and total ground-state energy densities, and states the acoustic geometry's range as wavelengths larger than the healing length. Checked against arXiv:1103.4841v2.
- The error-correction paragraph no longer attributes a developed recovery dynamics to the D4 companion, which defines no recovery map.
- No equation, number, figure or theorem reference changed. The bundle's review and freshness fields are unchanged.

## 2026-12-28: Corrections after an independent physics read

- Post-Newtonian section replaced. The linearised equation has one coupling, so γ = 1 for every α_ADW and solar-system tests do not measure it (#637). The matching falsifier was removed.
- The order-a₄ comparison is kept as a check of the change of basis. The no-go and the fracton paragraphs were removed, with the Pretko-Radzihovsky reference (#638).
- The horizon section states which two parts of the formal boundary condition the closed form and chiral SU(2)_k do not meet (#630).
- The string-net estimate is written with an uncomputed coefficient, and the number was removed from the abstract.
- α_ADW = 1 is described as a convention. The section on the field equations no longer presents it as a condition for general relativity.
- The gap reaches the cutoff at G_c/(1 - ln 2); the statement that it stays below the cutoff was removed.
- The sign of the vacuum energy is stated to depend on the regulator. The strong-energy statement is conditional on a positive net constant.
- The critical-mass limits are stated to need massless inducing fields. Lattice, Sen comparison and gravitational-wave wording corrected.
- Eight apex declarations that supported removed statements were deleted, and five claim descriptions were rewritten.

## 2026-12-28: Corrections after a second independent physics read

- The expansion about flat space is stated to assume that the vacuum energy is cancelled. The vacuum energy is a second relation for α_ADW, in which the cutoff cancels.
- The mass-gap coupling is fixed by the observed Newton constant, G = (2π/3) G_N. Only G/G_c is open.
- Levi-Civita uniqueness and one Bianchi theorem are no longer cited, because their hypotheses cannot hold in positive dimension (#640).
- The condition 24 | c₋ is no longer called triviality in the Witt group, and c₋ = 8 N_g is stated as an assumption.
- Corrected: the fermion count of the volume term, the coefficient of the null focusing equation, the sign in the linearised equation, and the centre symmetry with matter.
- The horizon section, the abstract and the conclusion state where the area law is derived and where it is assumed.
- Removed: the sums of a₄ coefficients that depend on the basis, and remarks left over from withdrawn claims.
- Figures: the gravitational-wave label gives 6 × 10⁻¹⁵, and the vacuum-energy figure has a neutral title.
- After a recheck of these changes by the same reader: the curvature estimate is limited to α_ADW of order one, the vacuum-energy relation to the ungapped loop, and the null focusing bound to twist-free congruences that obey the null energy condition. The modular-invariance condition is recorded as arithmetic and not as a requirement on the horizon. The limit x ≤ 1.51 is removed, because the approximation behind it fails before M_c.
- The closed-form Riccati solution is no longer called a derivation of focusing. That it solves the equation is not formalised.

## 2026-12-28: Corrections after the third independent read

- Torsion: α_EC = α_ADW holds for an Einstein–Cartan action. The fermion loop alone has R − (9/4) T² at order a₂ and gives α_EC = α_ADW/9. The quoted amplitude is the Einstein–Cartan value, the larger of the two.
- The abstract states the conditions of the evaporation result and of β = 1, and calls the susceptibility range adopted.
- The vacuum-energy conclusion is limited to a substrate of Dirac fields.
- Section 9 says that its gauge-theory statements are not derived from the substrate.
- The consistency of the Penrose hypotheses cites a witness on the real line.
- The horizon logarithm is stated with its condition: the Chern–Simons level has to grow with the area. The finite-level count is given (issue 647).
- The puncture number and the additive constant of the state count are corrected.

## 2026-12-28: The level condition is proved

- The condition on the Chern-Simons level is now cited to `log_spinHalfCount_iff`, and the missing
  logarithm at fixed level to `log_levelCount_coefficients` (#647).
- The equivalence holds for a bounded remainder and for spin-1/2 punctures. The abstract and section 5
  say so, and the case of a slowly growing remainder is marked as an estimate.

## 2026-12-28: What is proved about Sen's coefficient

- The formal layer now proves the change of variables (`density_per_mass`) and the difference 167/45
  (`sen_4d_gap`). The sentence that it only records two unequal numbers is replaced (#663).

## 2026-12-28: Methods and tools disclosure

- The standard block of `docs/DISCLOSURE_TEXT.md` is added before the bibliography. It was missing. The register
  gives D3 variant A, because D3 uses theorems proved by Aristotle.
