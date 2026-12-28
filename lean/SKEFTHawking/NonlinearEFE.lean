import Mathlib
import SKEFTHawking.Basic
import SKEFTHawking.LinearizedEFE
import SKEFTHawking.StaticSource
import SKEFTHawking.HeatKernelExpansion
import SKEFTHawking.HigherCurvatureStructure
import SKEFTHawking.NonlinearDiffInvariance

/-!
# Trace-level bookkeeping of the coefficient `α_ADW`

This module defines scalar functions of the coefficient `α_ADW = G_N_emerg / G_N_sakharov` and proves
algebraic facts about them. No metric is solved for here.

## What the definitions are

* `efeResidualTrace G ρ α = 8πGρ(α - 1)` is the difference of the source terms `8πG(αρ)` and
  `8πGρ`. That it vanishes only at `α = 1` follows from the definition. It does not show that
  `α ≠ 1` violates the field equations: the emergent theory uses one constant `G_N_emerg` on both
  sides.
* `deflectionRatio`, `precessionRatio` and `ringdownRatio` are the functions `α`, `(2α + 1)/3` and `α`.
  They are not predictions of the model. `precessionRatio` is the post-Newtonian formula
  `(2 + 2γ - β)/3` at `γ = α`, `β = 1`, and `StaticSource.gamma_eq_one_emergent` proves `γ = 1` for
  every nonzero `α`. The static field depends on the coupling and the mass only through their product
  (`StaticSource.static_field_eq_of_mul_eq`), which orbits measure, so `α` does not appear in the
  linear static field.

## Contents

* §1 to §3: source terms and `efeResidualTrace`.
* §4: the three functions of `α` and the relations between them.
* §5: the bound on the `a₄` term.
* §6: `H_NonlinearEFEHolds`, a conjunction of the statements above.

The coefficient `α_ADW` itself is constrained by comparing `G_N` with `N_f`, the cutoff and the
four-fermion coupling (`GappedPhaseCoefficient`).
-/

noncomputable section

open Real

namespace SKEFTHawking.NonlinearEFE

open SKEFTHawking.LinearizedEFE
open SKEFTHawking.HeatKernelExpansion
open SKEFTHawking.HigherCurvatureStructure
open SKEFTHawking.NonlinearDiffInvariance

/-! ## §1. Stress-energy and EFE residual definitions -/

/-- The source `α_ADW · ρ_ADW`: the density multiplied by the coefficient. -/
def emergentStressEnergyTrace (ρ_ADW α_ADW : ℝ) : ℝ :=
  α_ADW * ρ_ADW

/-- The density `ρ_ADW` without the coefficient. -/
def matterStressEnergyTrace (ρ_ADW : ℝ) : ℝ := ρ_ADW

/-- The function `8πGρ(α - 1)`: the difference between the source terms `8πG(αρ)` and `8πGρ`. It is
defined with the factor `α - 1`. No field equation is used. -/
def efeResidualTrace (G_N ρ_ADW α_ADW : ℝ) : ℝ :=
  8 * Real.pi * G_N * ρ_ADW * (α_ADW - 1)

/-- The `a₄` density of `HigherCurvatureStructure.a4_density` as a function of `R²`, `R_μν²` and `R_μνρσ²`. -/
def higherCurvatureCorrection (N_f R_sq Ricci_sq Riemann_sq : ℝ) : ℝ :=
  a4_density N_f R_sq Ricci_sq Riemann_sq

/-- The identity function of `α_ADW`. -/
def observableRatio (α_ADW : ℝ) : ℝ := α_ADW

/-- The function `α_ADW`. It is the deflection of light at fixed Lagrangian mass in units of the
value for the constant `G_N_sakharov`. At fixed `G·M`, which is what orbits measure, the ratio is 1. -/
def deflectionRatio (α_ADW : ℝ) : ℝ := observableRatio α_ADW

/-- The function `(2α + 1)/3`, the post-Newtonian factor `(2 + 2γ - β)/3` at `γ = α` and `β = 1`. The
linearized equation gives `γ = 1` for every nonzero `α` (`StaticSource.gamma_eq_one_emergent`), so this
is not the perihelion advance of the model. -/
def precessionRatio (α_ADW : ℝ) : ℝ :=
  (2 * α_ADW + 1) / 3

/-- The function `α_ADW`. It is not the ringdown frequency of the model: a Schwarzschild frequency is
proportional to `1/(GM)`, which does not change at fixed `G·M`. -/
def ringdownRatio (α_ADW : ℝ) : ℝ := observableRatio α_ADW

/-! ## §2. Stress-energy theorems -/

/-- For `ρ ≠ 0` the two sources agree exactly at `α = 1`. -/
theorem emergentStressEnergyTrace_eq_matter_iff_alpha_unity
    {ρ_ADW α_ADW : ℝ} (hρ : ρ_ADW ≠ 0) :
    emergentStressEnergyTrace ρ_ADW α_ADW = matterStressEnergyTrace ρ_ADW ↔
      α_ADW = 1 := by
  unfold emergentStressEnergyTrace matterStressEnergyTrace
  constructor
  · intro h
    have h1 : α_ADW * ρ_ADW = 1 * ρ_ADW := by rw [h]; ring
    exact mul_right_cancel₀ hρ h1
  · intro h
    rw [h]; ring

/-- The two sources differ by `(α - 1)ρ`. -/
theorem emergentStressEnergyTrace_minus_matter_eq
    (ρ_ADW α_ADW : ℝ) :
    emergentStressEnergyTrace ρ_ADW α_ADW - matterStressEnergyTrace ρ_ADW
      = (α_ADW - 1) * ρ_ADW := by
  unfold emergentStressEnergyTrace matterStressEnergyTrace
  ring

/-- For `ρ > 0` the source `αρ` is positive exactly when `α` is. -/
theorem emergentStressEnergyTrace_pos_iff_alpha_pos
    {ρ_ADW α_ADW : ℝ} (hρ : 0 < ρ_ADW) :
    0 < emergentStressEnergyTrace ρ_ADW α_ADW ↔ 0 < α_ADW := by
  unfold emergentStressEnergyTrace
  constructor
  · intro h
    by_contra h_neg
    -- h_neg : ¬ 0 < α_ADW; so α_ADW ≤ 0
    have h_le : α_ADW ≤ 0 := not_lt.mp h_neg
    rcases lt_or_eq_of_le h_le with hlt | heq
    · have : α_ADW * ρ_ADW < 0 :=
        mul_neg_of_neg_of_pos hlt hρ
      linarith
    · rw [heq] at h; linarith
  · intro hα
    exact mul_pos hα hρ

/-! ## §3. EFE residual theorems -/

/-- `efeResidualTrace` vanishes at `α = 1`. -/
theorem efeResidualTrace_at_alpha_one (G_N ρ_ADW : ℝ) :
    efeResidualTrace G_N ρ_ADW 1 = 0 := by
  unfold efeResidualTrace
  ring

/-- For `G > 0` and `ρ ≠ 0`, `efeResidualTrace` vanishes exactly at `α = 1`. This follows from the factor
`α - 1` in its definition and does not constrain the theory. -/
theorem efeResidualTrace_eq_zero_iff_alpha_unity
    {G_N ρ_ADW α_ADW : ℝ} (hG : 0 < G_N) (hρ : ρ_ADW ≠ 0) :
    efeResidualTrace G_N ρ_ADW α_ADW = 0 ↔ α_ADW = 1 := by
  unfold efeResidualTrace
  have h8πG : 8 * Real.pi * G_N ≠ 0 := by
    have hπ_pos : 0 < Real.pi := Real.pi_pos
    have : 0 < 8 * Real.pi * G_N := by
      have h8π : 0 < 8 * Real.pi := by linarith
      exact mul_pos h8π hG
    exact ne_of_gt this
  constructor
  · intro h
    have h1 : (8 * Real.pi * G_N) * (ρ_ADW * (α_ADW - 1)) = 0 := by
      have : 8 * Real.pi * G_N * ρ_ADW * (α_ADW - 1) =
             (8 * Real.pi * G_N) * (ρ_ADW * (α_ADW - 1)) := by ring
      linarith [this ▸ h]
    have h2 : ρ_ADW * (α_ADW - 1) = 0 :=
      (mul_eq_zero.mp h1).resolve_left h8πG
    have h3 : α_ADW - 1 = 0 :=
      (mul_eq_zero.mp h2).resolve_left hρ
    linarith
  · intro h
    rw [h]; ring

/-- `efeResidualTrace` vanishes at `α = 1` for the emergent Newton constant. The value of the constant is not used. -/
theorem efeResidualTrace_at_dirac_calibration_vanishes
    (Λ N_f ρ_ADW : ℝ) :
    efeResidualTrace
        (SKEFTHawking.LinearizedEFE.G_N_emerg Λ N_f 1) ρ_ADW 1 = 0 := by
  rw [SKEFTHawking.LinearizedEFE.G_N_emerg_at_alpha_one Λ N_f]
  have h2 : SKEFTHawking.LinearizedEFE.G_N_sakharov Λ N_f
      = 2 * SKEFTHawking.HeatKernelExpansion.G_N_from_a2 Λ N_f := by
    rw [SKEFTHawking.HeatKernelExpansion.G_N_from_a2_eq_half_G_N_sakharov
          Λ N_f]
    ring
  rw [h2]
  exact efeResidualTrace_at_alpha_one
          (2 * SKEFTHawking.HeatKernelExpansion.G_N_from_a2 Λ N_f) ρ_ADW

/-! ## §4. Relations between the functions of `α_ADW` -/

/-- Unfolds `deflectionRatio α - 1`. -/
theorem deflectionRatio_minus_one_eq (α_ADW : ℝ) :
    deflectionRatio α_ADW - 1 = α_ADW - 1 := by
  unfold deflectionRatio observableRatio; ring

/-- `(2α + 1)/3 = 1` exactly at `α = 1`. -/
theorem precessionRatio_eq_one_iff_alpha_unity (α_ADW : ℝ) :
    precessionRatio α_ADW = 1 ↔ α_ADW = 1 := by
  unfold precessionRatio
  constructor
  · intro h
    have h2 : 2 * α_ADW + 1 = 3 := by linarith [h]
    linarith
  · intro h
    rw [h]; norm_num

/-- `(2α + 1)/3 - 1 = (2/3)(α - 1)`. This relates the two functions. It is not a relation between
observables of the model. -/
theorem precession_dev_eq_two_thirds_deflection_dev (α_ADW : ℝ) :
    precessionRatio α_ADW - 1 = (2 / 3) * (deflectionRatio α_ADW - 1) := by
  unfold precessionRatio deflectionRatio observableRatio
  ring

/-- If `|α - 1|` exceeds `3 × 10⁻⁴`, so does `|deflectionRatio α - 1|`. This does not bound `α`, because the
deflection at fixed `G·M` does not depend on it. -/
theorem deflectionRatio_deviation_exceeds_VLBI_floor
    {α_ADW : ℝ}
    (h : (3 : ℝ) / 10 ^ (4 : ℕ) < |α_ADW - 1|) :
    (3 : ℝ) / 10 ^ (4 : ℕ) < |deflectionRatio α_ADW - 1| := by
  rw [deflectionRatio_minus_one_eq]
  exact h

/-! ## §5. Cross-bridges to Waves 2 and 3 -/

/-- For `0 < N_f ≤ 100` the `a₄` density is at most `(|R²| + |R_μν²| + |R_μνρσ²|) · hc_bound_pulsar` in
absolute value. -/
theorem higherCurvatureCorrection_abs_bound
    {N_f R_sq Ricci_sq Riemann_sq : ℝ}
    (hN_pos : 0 < N_f) (hN_max : N_f ≤ 100) :
    |higherCurvatureCorrection N_f R_sq Ricci_sq Riemann_sq| ≤
      (|R_sq| + |Ricci_sq| + |Riemann_sq|) * hc_bound_pulsar := by
  unfold higherCurvatureCorrection a4_density
  have hbnd := higher_curvature_below_pulsar_bound hN_pos hN_max
  obtain ⟨h_R, h_Ricci, h_Riemann⟩ := hbnd
  have h_pulsar_pos : 0 < hc_bound_pulsar := by
    unfold hc_bound_pulsar; positivity
  -- |c·x| ≤ |c| · |x| ≤ B · |x|  for each channel; sum.
  have h_abs_R :
      |a4_R_sq_coef N_f * R_sq| ≤ hc_bound_pulsar * |R_sq| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt h_R) (abs_nonneg _)
  have h_abs_Ricci :
      |a4_Ricci_sq_coef N_f * Ricci_sq| ≤ hc_bound_pulsar * |Ricci_sq| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt h_Ricci) (abs_nonneg _)
  have h_abs_Riemann :
      |a4_Riemann_sq_coef N_f * Riemann_sq| ≤ hc_bound_pulsar * |Riemann_sq| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt h_Riemann) (abs_nonneg _)
  have h_tri :
      |a4_R_sq_coef N_f * R_sq +
       a4_Ricci_sq_coef N_f * Ricci_sq +
       a4_Riemann_sq_coef N_f * Riemann_sq|
        ≤ |a4_R_sq_coef N_f * R_sq| +
          |a4_Ricci_sq_coef N_f * Ricci_sq| +
          |a4_Riemann_sq_coef N_f * Riemann_sq| :=
    abs_add_three _ _ _
  calc |a4_R_sq_coef N_f * R_sq +
        a4_Ricci_sq_coef N_f * Ricci_sq +
        a4_Riemann_sq_coef N_f * Riemann_sq|
      ≤ |a4_R_sq_coef N_f * R_sq| +
        |a4_Ricci_sq_coef N_f * Ricci_sq| +
        |a4_Riemann_sq_coef N_f * Riemann_sq| := h_tri
    _ ≤ hc_bound_pulsar * |R_sq| +
        hc_bound_pulsar * |Ricci_sq| +
        hc_bound_pulsar * |Riemann_sq| := by linarith
    _ = (|R_sq| + |Ricci_sq| + |Riemann_sq|) * hc_bound_pulsar := by ring

/-! ## §6. Tracked-Prop bundle for full nonlinear EFE -/

/-- The conjunction of three statements: `efeResidualTrace` vanishes, the `a₄` coefficients are below the
pulsar bound, and the coefficients match the Dirac values in Stelle's basis. The first is `α = 1` for a
nonzero source. The conjunction is not the nonlinear field equation. -/
def H_NonlinearEFEHolds
    (Λ N_f ρ_ADW α_ADW : ℝ) : Prop :=
  efeResidualTrace
    (SKEFTHawking.LinearizedEFE.G_N_emerg Λ N_f α_ADW) ρ_ADW α_ADW = 0 ∧
  H_HigherCurvatureWithinObservationalBounds hc_bound_pulsar ∧
  H_NonlinearDiffInvariance (diracCoefBundle N_f) N_f

/-- `H_NonlinearEFEHolds` holds at `α = 1`. -/
theorem dirac_H_NonlinearEFEHolds_at_alpha_one
    (Λ N_f ρ_ADW : ℝ) :
    H_NonlinearEFEHolds Λ N_f ρ_ADW 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact efeResidualTrace_at_dirac_calibration_vanishes Λ N_f ρ_ADW
  · exact H_HigherCurvatureWithinObservationalBounds_pulsar_witness
  · exact dirac_H_NonlinearDiffInvariance N_f

/-- `H_NonlinearEFEHolds` fails at every other positive `α`, because its first conjunct is `α = 1`. This does
not exclude `α ≠ 1` in the model. -/
theorem perturbed_alpha_not_H_NonlinearEFEHolds
    {Λ N_f ρ_ADW α_ADW : ℝ}
    (hΛ : 0 < Λ) (hN : 0 < N_f)
    (hρ : ρ_ADW ≠ 0) (hα_pos : 0 < α_ADW) (hα_ne : α_ADW ≠ 1) :
    ¬ H_NonlinearEFEHolds Λ N_f ρ_ADW α_ADW := by
  intro ⟨h_efe, _, _⟩
  have hG : 0 < SKEFTHawking.LinearizedEFE.G_N_emerg Λ N_f α_ADW :=
    SKEFTHawking.LinearizedEFE.G_N_emerg_pos hΛ hN hα_pos
  have h_eq := (efeResidualTrace_eq_zero_iff_alpha_unity hG hρ).mp h_efe
  exact hα_ne h_eq

end SKEFTHawking.NonlinearEFE

end
