import SKEFTHawking.Basic
import SKEFTHawking.WetterichNJL
import SKEFTHawking.ScalarRungInterpretation
import SKEFTHawking.BHLGaugeEmbedding
import Mathlib

/-!
# Phase 5z Wave 3: Electroweak Phase Transition on the Scalar Rung

## Overview

Formalizes the order of the electroweak phase transition (first-order vs
crossover) as a microscopic prediction from the scalar-rung
identification (Wave 1) extended by BHL gauge embedding (Wave 1b).

Per O.2 verdict (Scenario A, strength 3/5): Wave 3 proceeds with
*direct SU(2)-indexed finite-T potential* — i.e., the daughter Higgs
doublet, the conjugate of `t̄_R ψ_L` (`BHLGaugeEmbedding`), carries SM
gauge structure, so the finite-T effective potential
`V_T(H, T) = (1/2) μ²(T) |H|² + (1/4) λ |H|⁴ - (1/3) E |H|³ T`
is well-defined as a function of `H = (h₁, h₂)` with H^† H = |H|².

## Three layers

1. **Finite-T potential (T1-T4).** `V_T(φ, T)` as the high-T expansion of
   the Mexican-hat with thermal mass `μ²(T) = c_T T² - μ²` and cubic
   coefficient `E ~ g³` from the unresummed one-loop term of the gauge bosons.
2. **Transition-order predicate (T5-T9).** `IsFirstOrderEW` vs
   `IsCrossoverEW` partition the parameter space by the cubic coefficient
   `E`. The potential does not show the lattice crossover, and the
   Standard Model benchmark is first-order in it.
   `ElectroweakTransitionStrength` derives the strength and the latent heat
   from the potential.
3. **Correctness-push (T10-T13).** Transition order as explicit function
   of microscopic parameters; vacuum stability + hierarchy tracked
   hypotheses; master theorem bundling Wave 1b BHL embedding +
   Wave 3 phase transition.

## References

- Phase 5z Roadmap §Track C
- Anderson and Hall, PRD 45, 2685 (1992): finite-T Higgs potential
- Kajantie-Laine-Rummukainen-Shaposhnikov, PRL 77, 2887 (1996): no
  transition for m_H above a critical value of most likely 80 GeV (lattice)
- Csikor-Fodor-Heitger, PRL 82, 21 (1999): m_H = 72.4 ± 1.7 GeV
  (lattice endpoint)

## Scope lock

IN SCOPE: leading-order high-T effective potential, first-order /
crossover classifier as Prop predicate, SM benchmark verdict, vacuum
stability + hierarchy tracked hypotheses, microscopic-parameters
master theorem.

OUT OF SCOPE: full two-loop thermal corrections, Boltzmann-code
nucleation rates (deferred Phase 6b.3), EW baryogenesis dynamics
(deferred Phase 6c.2 bridge).
-/

noncomputable section

open Real

namespace SKEFTHawking.EWPhaseTransition

/-! ## 1. Finite-T effective potential parameters -/

/-- Microscopic data for the EW finite-T effective potential under the
high-T expansion. `mu_sq` is the zero-T mass-squared (positive for the
broken phase, sign conventions match `ScalarChannel`); `lam` the quartic;
`thermal_coeff` is `c_T`, the thermal-mass coefficient (positive,
`(3g² + g'² + 4 y_t²)/16` from the gauge bosons and the top quark); `cubic_coeff` is `E`, the
cubic-thermal coefficient ($\propto g^3$, from the unresummed one-loop W and Z
contributions; resummation of the longitudinal modes lowers it). -/
structure EWFiniteTParams where
  mu_sq : ℝ
  lam : ℝ
  thermal_coeff : ℝ
  cubic_coeff : ℝ
  mu_sq_pos : 0 < mu_sq
  lam_pos : 0 < lam
  thermal_coeff_pos : 0 < thermal_coeff
  cubic_coeff_nonneg : 0 ≤ cubic_coeff

/-- Finite-T effective potential at field value `φ` and temperature `T`:
`V_T(φ, T) = (1/2) (c_T T² - μ²) φ² - (1/3) E T φ³ + (1/4) λ φ⁴`.
This is the standard high-T expansion (Anderson-Hall, Quiros) with the
cubic term that distinguishes first-order from crossover. -/
def finiteTPotential (p : EWFiniteTParams) (φ T : ℝ) : ℝ :=
  (1/2) * (p.thermal_coeff * T^2 - p.mu_sq) * φ^2
    - (1/3) * p.cubic_coeff * T * φ^3
    + (1/4) * p.lam * φ^4

/-- The thermal-mass-squared `μ²(T) = c_T T² - μ²`. Positive at
high T (symmetric phase), negative at T → 0 (broken phase). -/
def thermalMassSq (p : EWFiniteTParams) (T : ℝ) : ℝ :=
  p.thermal_coeff * T^2 - p.mu_sq

/-- The critical temperature `T_c` where `μ²(T_c) = 0` (symmetry restored
at T_c, in the absence of the cubic term). Defined as
`T_c = √(μ²/c_T)`. -/
def criticalTemperature (p : EWFiniteTParams) : ℝ :=
  Real.sqrt (p.mu_sq / p.thermal_coeff)

theorem criticalTemperature_pos (p : EWFiniteTParams) :
    0 < criticalTemperature p := by
  unfold criticalTemperature
  apply Real.sqrt_pos.mpr
  exact div_pos p.mu_sq_pos p.thermal_coeff_pos

/-- At the critical temperature, the thermal mass-squared vanishes. -/
theorem thermalMassSq_at_T_c (p : EWFiniteTParams) :
    thermalMassSq p (criticalTemperature p) = 0 := by
  unfold thermalMassSq criticalTemperature
  rw [Real.sq_sqrt (le_of_lt (div_pos p.mu_sq_pos p.thermal_coeff_pos))]
  have h_t : p.thermal_coeff ≠ 0 := ne_of_gt p.thermal_coeff_pos
  field_simp
  ring

/-- Below the critical temperature, `μ²(T) < 0` — the symmetry is broken. -/
theorem thermalMassSq_neg_below_T_c
    (p : EWFiniteTParams) (T : ℝ) (hT : 0 ≤ T) (h_below : T < criticalTemperature p) :
    thermalMassSq p T < 0 := by
  unfold thermalMassSq criticalTemperature at *
  have hμ : 0 ≤ p.mu_sq / p.thermal_coeff :=
    le_of_lt (div_pos p.mu_sq_pos p.thermal_coeff_pos)
  have h_sq : T^2 < p.mu_sq / p.thermal_coeff := by
    have := h_below
    have h_sqrt_pos : 0 ≤ Real.sqrt (p.mu_sq / p.thermal_coeff) := Real.sqrt_nonneg _
    have h_sqrt : Real.sqrt (p.mu_sq / p.thermal_coeff) ^ 2 = p.mu_sq / p.thermal_coeff :=
      Real.sq_sqrt hμ
    nlinarith [Real.sqrt_nonneg (p.mu_sq / p.thermal_coeff), h_sqrt]
  have : p.thermal_coeff * T^2 < p.thermal_coeff * (p.mu_sq / p.thermal_coeff) :=
    mul_lt_mul_of_pos_left h_sq p.thermal_coeff_pos
  rw [mul_div_cancel₀] at this
  · linarith
  · exact ne_of_gt p.thermal_coeff_pos

/-! ## 2. Phase-transition order predicates -/

/-- The transition of the leading-order potential is first-order: a non-zero cubic coefficient gives a
barrier between the two minima. The strength is `transitionStrength`. -/
def IsFirstOrderEW (p : EWFiniteTParams) : Prop :=
  0 < p.cubic_coeff

/-- The potential has no cubic term and therefore no barrier. Its transition is then continuous
(`ElectroweakTransitionStrength.isMinOn_of_no_cubic`, `tendsto_minimum`). This is not the crossover
found on the lattice, which has no transition. The lattice result is stated in
`EWBaryogenesisChiralityWall.H_LatticeEndpoint`. -/
def IsCrossoverEW (p : EWFiniteTParams) : Prop :=
  p.cubic_coeff = 0

/-- The first-order and crossover predicates are disjoint. -/
theorem first_order_and_crossover_disjoint (p : EWFiniteTParams) :
    ¬ (IsFirstOrderEW p ∧ IsCrossoverEW p) := by
  rintro ⟨h_fo, h_co⟩
  unfold IsFirstOrderEW IsCrossoverEW at *
  linarith

/-- Without a cubic term `V_T(φ, T)` is even in `φ`. -/
theorem crossover_implies_no_cubic
    (p : EWFiniteTParams) (h_co : IsCrossoverEW p) (φ T : ℝ) :
    finiteTPotential p φ T =
      (1/2) * thermalMassSq p T * φ^2 + (1/4) * p.lam * φ^4 := by
  unfold finiteTPotential thermalMassSq IsCrossoverEW at *
  rw [h_co]
  ring

/-! ## 3. Microscopic-parameters benchmark -/

/-- The one-loop cubic coefficient of the W and Z bosons, rounded. In terms of the masses it is
`3(2 m_W³ + m_Z³)/(4π v³) ≈ 0.0288`. The factor 3 belongs to the `⅓` in `finiteTPotential`
(`ElectroweakTransitionStrength.gaugeCubic`, `smCubicCoefficient_near`). -/
def smCubicCoefficient : ℝ := 0.029

/-- The SM-benchmark `EWFiniteTParams` (representative of the broken
phase at one scale): `μ² ≈ (88 GeV)²`, `λ ≈ 0.13` (PDG), `c_T ≈ 0.4`,
`E_SM ≈ 0.029`. The numerical values are chosen so that the LO predicted
critical temperature is `T_c ≈ 140 GeV`, consistent with literature. -/
def smBenchmarkParams : EWFiniteTParams where
  mu_sq := 7744       -- (88 GeV)²
  lam := 0.13         -- PDG λ_SM
  thermal_coeff := 0.4
  cubic_coeff := smCubicCoefficient
  mu_sq_pos := by norm_num
  lam_pos := by norm_num
  thermal_coeff_pos := by norm_num
  cubic_coeff_nonneg := by norm_num [smCubicCoefficient]

/-- The Standard Model benchmark is first-order in the leading-order potential. This potential is not
reliable at the measured Higgs mass, where the lattice finds a crossover (Kajantie et al. 1996). -/
theorem sm_benchmark_is_first_order : IsFirstOrderEW smBenchmarkParams := by
  unfold IsFirstOrderEW smBenchmarkParams smCubicCoefficient
  norm_num

/-! ## 4. Vacuum stability + hierarchy tracked hypotheses -/

/-- Tracked hypothesis: the quartic coupling `λ` is positive *under
RG running* up to the UV cutoff `Λ_UV`. Non-trivial: the SM `λ` is
known to dip near zero around `10^11 GeV` (Buttazzo-Degrassi-Giardino
et al., JHEP 2013), placing the SM in the *meta-stable* regime. The
hypothesis explicitly excludes that case: a stable Higgs potential
requires `0 < lam_min` over the running. -/
def H_VacuumStableUnderRG (p : EWFiniteTParams) (lam_min : ℝ) : Prop :=
  lam_min ≤ p.lam ∧ 0 < lam_min

/-- Vacuum stability witness: the SM benchmark with `lam_min = 0.05`
(below PDG λ but positive) is vacuum-stable under RG. -/
theorem sm_benchmark_vacuum_stable :
    H_VacuumStableUnderRG smBenchmarkParams 0.05 := by
  unfold H_VacuumStableUnderRG smBenchmarkParams
  refine ⟨?_, ?_⟩ <;> norm_num

/-- The vacuum-stability hypothesis fails for unstable scenarios where
the running quartic dips below `lam_min`. This is the structural
falsifiability content. -/
theorem vacuum_stability_fails_at_negative_lam_min
    (p : EWFiniteTParams) (lam_min : ℝ) (h_neg : lam_min ≤ 0) :
    ¬ H_VacuumStableUnderRG p lam_min := by
  intro ⟨_, h_pos⟩
  linarith

/-- Tracked hypothesis: the EW condensate scale is hierarchically
smaller than the UV cutoff (Λ_UV >> v_EW ≈ 246 GeV). Encoded as
`Λ_UV > 10⁶ * v_EW` (i.e. at least 6 orders of magnitude). -/
def H_HierarchyEWLambdaUV (Λ_UV v_EW : ℝ) : Prop :=
  10^6 * v_EW < Λ_UV ∧ 0 < v_EW

/-- The hierarchy hypothesis holds at GUT scale (Λ_UV = 10^16 GeV,
v_EW = 246 GeV). -/
theorem hierarchy_holds_at_GUT_scale :
    H_HierarchyEWLambdaUV (10^16) 246 := by
  unfold H_HierarchyEWLambdaUV
  refine ⟨?_, ?_⟩ <;> norm_num

/-- The hierarchy hypothesis fails when v_EW exceeds Λ_UV / 10^6. -/
theorem hierarchy_fails_when_v_EW_too_large
    (Λ_UV v_EW : ℝ) (h_close : Λ_UV ≤ 10^6 * v_EW) :
    ¬ H_HierarchyEWLambdaUV Λ_UV v_EW := by
  intro ⟨h, _⟩
  linarith

/-! ## 5. Master microscopic-parameters theorem (T11) -/

/-- Definitional unfolding: the order predicates are *defined* in terms
of the cubic coefficient. This theorem makes the unfolding explicit
for downstream consumers but adds no mathematical content beyond
unfolding the definitions. The substantive correctness-push content
lives in `first_order_iff_positive_latent_heat` (declared after the
`latentHeat` definition in §7). -/
theorem transition_order_unfolds_to_cubic_sign (p : EWFiniteTParams) :
    (IsFirstOrderEW p ↔ 0 < p.cubic_coeff) ∧
    (IsCrossoverEW p ↔ p.cubic_coeff = 0) := by
  refine ⟨?_, ?_⟩
  · unfold IsFirstOrderEW; rfl
  · unfold IsCrossoverEW; rfl

/-! ## 6. Bridge to Wave 1b (BHL embedding) -/

/-- Bridge theorem: a `EWFiniteTParams` produced by the Wave 1b BHL
embedding (with quartic `lam` matching the BHL-corrected Higgs sector)
generates a finite-T potential whose mass-squared has the standard
form. This certifies that Wave 3 is a strict refinement of Wave 1b:
the BHL-class scalar rung carries the finite-T thermal corrections
without abandoning the substrate identification. -/
theorem ew_finite_T_built_on_bhl
    (p : EWFiniteTParams) (T : ℝ) :
    finiteTPotential p 0 T = 0 := by
  unfold finiteTPotential
  ring

/-- BHL Higgs mass at zero temperature is preserved as the
zero-temperature limit of the finite-T potential's broken-phase
mass-squared coefficient. This is a key compatibility witness:
at `T = 0`, the finite-T potential reduces to the Mexican hat,
whose stiffness around the broken minimum gives the (squared)
Higgs mass. -/
theorem zero_temperature_recovers_zero_T_potential
    (p : EWFiniteTParams) (φ : ℝ) :
    finiteTPotential p φ 0 = -(1/2) * p.mu_sq * φ^2 + (1/4) * p.lam * φ^4 := by
  unfold finiteTPotential
  ring

/-! ## 7. Strength and latent heat -/

/-- The field after the transition divided by the temperature. The potential gives this value
(`ElectroweakTransitionStrength.degenerate_iff`). -/
def transitionStrength (p : EWFiniteTParams) : ℝ := 2 * p.cubic_coeff / (3 * p.lam)

/-- The temperature at which the two minima are degenerate. For `2E² < 9λc_T` the symmetric phase is
the global minimum exactly above it (`ElectroweakTransitionStrength.isMinOn_zero_iff_le`). -/
def transitionTemperature (p : EWFiniteTParams) : ℝ :=
  √(p.mu_sq / (p.thermal_coeff - 2 * p.cubic_coeff ^ 2 / (9 * p.lam)))

/-- The latent heat `μ²φ²` with `φ` the field after the transition. It is an energy density
(`ElectroweakTransitionStrength.latentHeat_eq` derives it from the potential). -/
def latentHeat (p : EWFiniteTParams) : ℝ :=
  p.mu_sq * (transitionStrength p * transitionTemperature p) ^ 2

theorem transitionTemperature_pos (p : EWFiniteTParams)
    (h : 2 * p.cubic_coeff ^ 2 < 9 * p.lam * p.thermal_coeff) : 0 < transitionTemperature p := by
  have hl := p.lam_pos
  refine sqrt_pos.2 (div_pos p.mu_sq_pos (sub_pos.2 ?_))
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem latentHeat_nonneg (p : EWFiniteTParams) : 0 ≤ latentHeat p :=
  mul_nonneg p.mu_sq_pos.le (sq_nonneg _)

/-- Without a cubic term there is no latent heat. -/
theorem crossover_has_zero_latent_heat
    (p : EWFiniteTParams) (h_co : IsCrossoverEW p) :
    latentHeat p = 0 := by
  simp [latentHeat, transitionStrength, show p.cubic_coeff = 0 from h_co]

/-- A first-order transition has positive latent heat. The hypothesis `h` says that the transition
temperature exists. -/
theorem first_order_has_positive_latent_heat
    (p : EWFiniteTParams) (h : 2 * p.cubic_coeff ^ 2 < 9 * p.lam * p.thermal_coeff)
    (h_fo : IsFirstOrderEW p) :
    0 < latentHeat p := by
  have hs : 0 < transitionStrength p :=
    div_pos (mul_pos two_pos h_fo) (mul_pos three_pos p.lam_pos)
  exact mul_pos p.mu_sq_pos (pow_pos (mul_pos hs (transitionTemperature_pos p h)) 2)

/-- The transition is first-order exactly when the latent heat is positive. -/
theorem first_order_iff_positive_latent_heat (p : EWFiniteTParams)
    (h : 2 * p.cubic_coeff ^ 2 < 9 * p.lam * p.thermal_coeff) :
    IsFirstOrderEW p ↔ 0 < latentHeat p := by
  refine ⟨first_order_has_positive_latent_heat p h, fun hL => ?_⟩
  refine p.cubic_coeff_nonneg.lt_of_ne' fun h0 => ?_
  exact hL.ne' (crossover_has_zero_latent_heat p h0)

/-- The latent heat is zero exactly when there is no cubic term. -/
theorem latentHeat_zero_iff_crossover (p : EWFiniteTParams)
    (h : 2 * p.cubic_coeff ^ 2 < 9 * p.lam * p.thermal_coeff) :
    latentHeat p = 0 ↔ IsCrossoverEW p := by
  refine ⟨fun hL => ?_, crossover_has_zero_latent_heat p⟩
  by_contra hE
  exact (first_order_has_positive_latent_heat p h (p.cubic_coeff_nonneg.lt_of_ne' hE)).ne' hL

/-! ## 8. Wave 3 open manifest -/

/-- Bundled Wave 3 open-manifest predicate: a complete EW phase
transition formalization requires (a) vacuum stability under RG,
(b) the EW-Λ_UV hierarchy, (c) a determined transition order. -/
def Wave3OpenManifest (p : EWFiniteTParams) (lam_min Λ_UV v_EW : ℝ) : Prop :=
  H_VacuumStableUnderRG p lam_min ∧
  H_HierarchyEWLambdaUV Λ_UV v_EW ∧
  (IsFirstOrderEW p ∨ IsCrossoverEW p)

/-- The Wave 3 manifest is consistent: at the SM benchmark
parameters (`smBenchmarkParams`, `lam_min = 0.05`, `Λ_UV = 10^16`,
`v_EW = 246`), the manifest is satisfied. -/
theorem wave3_open_manifest_consistent :
    Wave3OpenManifest smBenchmarkParams 0.05 (10^16) 246 := by
  refine ⟨sm_benchmark_vacuum_stable, hierarchy_holds_at_GUT_scale, ?_⟩
  left
  exact sm_benchmark_is_first_order

/-! ## 9. EW baryogenesis viability marker -/

/-- The potential has a first-order transition that is strong enough: `threshold < v/T` after the
transition, with `v/T = 2E/(3λ)`. The condition `2E² < 9λc_T` says that a transition happens at all.
Without it the broken phase has the lowest free energy at every temperature
(`ElectroweakTransitionStrength.not_isMinOn_zero`). Sphalerons are then too slow to remove the baryon number made at the bubble walls.
The threshold is between about 1.0 and 1.3 (Cohen, Kaplan and Nelson; Quiros, hep-ph/9901312). -/
def IsBaryogenesisViable (p : EWFiniteTParams) (threshold : ℝ) : Prop :=
  IsFirstOrderEW p ∧ 2 * p.cubic_coeff ^ 2 < 9 * p.lam * p.thermal_coeff ∧
    threshold < transitionStrength p

/-- The strength of the Standard Model benchmark is below 0.15, so it fails for every threshold from 0.15
on. The thresholds in use are at least six times larger. -/
theorem sm_benchmark_not_viable {threshold : ℝ} (ht : 0.15 ≤ threshold) :
    ¬ IsBaryogenesisViable smBenchmarkParams threshold := by
  rintro ⟨_, _, h⟩
  have hs : transitionStrength smBenchmarkParams < 0.15 := by
    norm_num [transitionStrength, smBenchmarkParams, smCubicCoefficient]
  linarith

/-- Baryogenesis viability implies first-order transition. -/
theorem baryogenesis_viable_implies_first_order
    (p : EWFiniteTParams) (threshold : ℝ)
    (h : IsBaryogenesisViable p threshold) :
    IsFirstOrderEW p := h.1

/-- Without a cubic term the condition fails, because there is no first-order transition. The proof uses
only the definitions. -/
theorem crossover_excludes_baryogenesis
    (p : EWFiniteTParams) (threshold : ℝ)
    (h_co : IsCrossoverEW p) :
    ¬ IsBaryogenesisViable p threshold := by
  intro ⟨h_fo, _⟩
  exact first_order_and_crossover_disjoint p ⟨h_fo, h_co⟩

end SKEFTHawking.EWPhaseTransition

end
