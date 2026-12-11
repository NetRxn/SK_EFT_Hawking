/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under the Apache License 2.0; see docs/third-party/PaperLib-Apache-2.0.txt.
Authors (upstream signed-endpoint theorem): The PaperLib contributors.
Modification: the signed-endpoint theorem is ported to Mathlib-only imports and
namespaced; the subsequent affine-interval consequences are separate local adaptations.
Source commit 7308d778fb017668cbed66cd6ebb2cd693f6d181, PaperLib/Geometry/Lorentzian/TrappedSurface.lean:845–861.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

open Set MeasureTheory
open scoped Interval
namespace SKEFTHawking.OpticalFocusing
/-- **Raychaudhuri ODE focusing criterion.** If `Ω > 0` on `[0, 1]`,
`(d/ds)(Ω(s)⁻¹ tr_γ χ(s)) = d(s) ≤ -(1/2) (tr_γ χ(s))² - err(s)`, and the initial weighted
expansion minus `∫₀¹ err(s) ds` is strictly negative, then `tr_γ χ(1) < 0`. -/
theorem raychaudhuri_neg_of_integral_bound {Ω trChi d err : ℝ → ℝ}
    (hΩ_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Ω s)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ (Ω t)⁻¹ * trChi t) (d s) s)
    (hd_int : IntervalIntegrable d MeasureTheory.volume 0 1)
    (herr_int : IntervalIntegrable err MeasureTheory.volume 0 1)
    (hineq : ∀ s ∈ Set.Icc (0 : ℝ) 1, d s ≤ -(1 / 2 : ℝ) * trChi s ^ 2 - err s)
    (hinit : (Ω 0)⁻¹ * trChi 0 - ∫ s in (0 : ℝ)..1, err s < 0) : trChi 1 < 0 := by
  have hftc : (∫ s in (0 : ℝ)..1, d s) = (Ω 1)⁻¹ * trChi 1 - (Ω 0)⁻¹ * trChi 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv s (by simpa only [Set.uIcc_of_le (zero_le_one' ℝ)] using hs)) hd_int
  have hint_mono : (∫ s in (0 : ℝ)..1, d s) ≤ ∫ s in (0 : ℝ)..1, (-err s) :=
    intervalIntegral.integral_mono_on zero_le_one hd_int herr_int.neg fun s hs ↦ by
      have : 0 ≤ (1 / 2 : ℝ) * trChi s ^ 2 := by positivity
      linarith [hineq s hs]
  rw [hftc, intervalIntegral.integral_neg] at hint_mono
  exact (mul_neg_iff.mp (by linarith : (Ω 1)⁻¹ * trChi 1 < 0)).elim (fun h ↦ h.2)
    (fun h ↦ ((inv_pos.mpr (hΩ_pos 1 ⟨zero_le_one, le_rfl⟩)).asymm h.1).elim)


#print axioms raychaudhuri_neg_of_integral_bound

/-- On an ordered closed interval, any finite differentiable expansion with θ(a)<0
and θ' ≤ -k θ² requires k(b-a) < -1/θ(a). This is a scalar obstruction to smooth
continuation, not a theorem that a particular spacetime has a focal point. -/
theorem affine_interval_bound {a b k : ℝ} {θ d : ℝ → ℝ}
    (hab : a ≤ b) (hk : 0 < k) (hstart : θ a < 0)
    (hd : ∀ x ∈ Icc a b, HasDerivAt θ (d x) x)
    (hineq : ∀ x ∈ Icc a b, d x ≤ -k * θ x ^ 2) :
    k * (b-a) < -(θ a)⁻¹ := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hanti : AntitoneOn θ (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hd x hx').deriv]
        exact (hineq x hx').trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg _)))
  have hneg : ∀ x ∈ Icc a b, θ x < 0 := fun x hx => lt_of_le_of_lt (hanti ha hx hx.1) hstart
  have hi : ∀ x ∈ Icc a b, HasDerivAt (θ⁻¹) (-d x / θ x ^ 2) x :=
    fun x hx => (hd x hx).inv (hneg x hx).ne
  have hdiff := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (f := θ⁻¹) (C := k)
    (fun x hx => (hi x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hi x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' := interior_subset hx
      rw [(hi x hx').deriv]
      apply (le_div_iff₀ (sq_pos_of_ne_zero (hneg x hx').ne)).mpr
      linarith [hineq x hx']) a ha b hb hab
  change k*(b-a) ≤ (θ b)⁻¹ - (θ a)⁻¹ at hdiff
  linarith [inv_lt_zero.mpr (hneg b hb)]

/-- The four-dimensional null-screen coefficient is 1/2; independent of any
model for shear, expansion, affine parametrization or boundary data. -/
theorem two_screen_max_affine_length {a b : ℝ} {θ d : ℝ → ℝ}
    (hab : a ≤ b) (hstart : θ a < 0)
    (hd : ∀ x ∈ Icc a b, HasDerivAt θ (d x) x)
    (hineq : ∀ x ∈ Icc a b, d x ≤ -(1/2 : ℝ) * θ x ^ 2) :
    b-a < -2 / θ a := by
  have h := affine_interval_bound hab (show (0:ℝ) < 1/2 by norm_num) hstart hd hineq
  rw [div_eq_mul_inv]; linarith
#print axioms affine_interval_bound
#print axioms two_screen_max_affine_length

/-- Compose the upstream weighted integral bound on the first segment with the
unweighted, affinely parametrized focusing inequality on the second segment.
The same θ at the handoff is explicitly required; no shell jump is modeled. -/
theorem two_segment_budget {Ω θ d₁ err d₂ : ℝ → ℝ} {b : ℝ}
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, 0 < Ω s)
    (hweighted : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun t ↦ (Ω t)⁻¹ * θ t) (d₁ s) s)
    (hdint : IntervalIntegrable d₁ volume 0 1) (herr : IntervalIntegrable err volume 0 1)
    (hr : ∀ s ∈ Icc (0:ℝ) 1, d₁ s ≤ -(1/2:ℝ) * θ s ^ 2 - err s)
    (hi : (Ω 0)⁻¹ * θ 0 - ∫ s in (0:ℝ)..1, err s < 0)
    (hb : 1 ≤ b) (hd : ∀ x ∈ Icc 1 b, HasDerivAt θ (d₂ x) x)
    (hc : ∀ x ∈ Icc 1 b, d₂ x ≤ -(1/2:ℝ) * θ x ^ 2) :
    b-1 < -2 / θ 1 :=
  two_screen_max_affine_length hb
    (raychaudhuri_neg_of_integral_bound hΩ hweighted hdint herr hr hi) hd hc

#print axioms two_segment_budget
end SKEFTHawking.OpticalFocusing

