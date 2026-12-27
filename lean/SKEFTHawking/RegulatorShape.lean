import SKEFTHawking.InducedTensorSpeed
import SKEFTHawking.RegulatorExtremal
import Mathlib

/-!
# The first-order tensor-speed coefficient for a general regulator weight

## Overview

A proper-time regulator is a weight `w(u)` on the dimensionless proper time
`u = s Λ²`; the sharp cutoff is `w = 1` for `u ≥ 1`. With the inverse moments
`m_j = ∫₀^∞ u^(−j−1) w(u) du` and the cutoff scale defined through the induced
Newton constant, the first-order coefficient of the squared tensor speed is
the sharp-cutoff coefficient times

  `shapeFactor k w = k m_k / m₁^k`.

The module works in the inverse variable `t = 1/u`, where
`m_j = ∫₀^∞ t^(j−1) w dt` (`properTimeMoment_eq_invMoment`), and proves:

- the sharp cutoff has `m_j = 1/j` and factor one (`invMoment_sharp`,
  `shapeFactor_sharp`);
- for a non-negative weight with finite `k`-th moment and positive first
  moment the factor is positive, so the coefficient has the sign of the
  sharp-cutoff coefficient (`shapeFactor_pos`, `shapedCoeff_pos_iff`,
  `shapedCoeff_neg_iff`);
- for a weight with values in `[0, 1]` and finite moments the factor is at
  least one (`one_le_shapeFactor`, `abs_le_abs_shapedCoeff`), by
  `RegulatorExtremal.sharp_cutoff_maximizes_kinetic`;
- finiteness of the `k`-th moment is a real restriction: the minimal
  two-mass Pauli--Villars weight `(1 − e^{−u})²` lies in `[0, 1]` and has no
  finite `k`-th moment for `k ≥ 2` (`pauliVillarsMinimal_mem`,
  `pauliVillarsMinimal_not_integrable`).

## Scope

That the first-order coefficient for the weight `w` is the sharp-cutoff
coefficient times `shapeFactor k w` is the definition `shapedCoeff`; it is
not derived from the proper-time integrals here, but in `ProperTimeExpansion`
(`inducedSpeedSq_rescaled_hasDerivWithinAt`,
`diracInducedSpeedSq_rescaled_hasDerivWithinAt`). Finiteness of the `k`-th
moment appears in every sign statement as the hypothesis
`IntegrableOn (fun t => t^(k−1) * w t) (Ioi 0)`. Weights are functions on the
whole line; only their values on `t > 0` enter the moments, and the bounds
`0 ≤ w ≤ 1` are assumed there only.
-/

namespace SKEFTHawking.RegulatorShape

open MeasureTheory Set Real

/-- Moment `∫₀^∞ t^(j−1) w(t) dt` of a regulator weight written in the inverse
    proper time `t = 1/u`. -/
noncomputable def invMoment (j : ℕ) (w : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (j - 1) * w t

/-- Inverse moment `∫₀^∞ u^(−j−1) v(u) du` of a regulator weight written in
    the proper time `u`. -/
noncomputable def properTimeMoment (j : ℕ) (v : ℝ → ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ (-(j : ℝ) - 1) * v u

/-- The two forms of the moment agree under `t = 1/u`. -/
theorem properTimeMoment_eq_invMoment {j : ℕ} (hj : 1 ≤ j) (v : ℝ → ℝ) :
    properTimeMoment j v = invMoment j (fun t => v t⁻¹) := by
  unfold properTimeMoment invMoment
  have h := integral_comp_rpow_Ioi (fun t : ℝ => t ^ (j - 1) * v t⁻¹)
    (p := -1) (by norm_num)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
  rw [Real.rpow_neg_one, inv_inv, inv_pow, ← Real.rpow_natCast x (j - 1),
    ← Real.rpow_neg hx0.le, ← mul_assoc, ← Real.rpow_add hx0]
  congr 2
  rw [Nat.cast_sub hj]
  push_cast
  ring

/-- The sharp proper-time cutoff `u ≥ 1`, in the inverse variable. -/
noncomputable def sharp : ℝ → ℝ := (Iic (1 : ℝ)).indicator 1

theorem invMoment_sharp {j : ℕ} (hj : 1 ≤ j) : invMoment j sharp = 1 / j := by
  unfold invMoment sharp
  have hfun : (fun t : ℝ => t ^ (j - 1) * (Iic (1 : ℝ)).indicator 1 t)
      = (Iic (1 : ℝ)).indicator (fun t => t ^ (j - 1)) := by
    funext t
    by_cases ht : t ∈ Iic (1 : ℝ) <;> simp [ht]
  rw [hfun, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  have hj' : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hc : ((j - 1 : ℕ) : ℝ) + 1 = j := by exact_mod_cast hj'
  have h0 : (0 : ℝ) ^ j = 0 := zero_pow (by omega)
  rw [hj', hc, h0]
  simp

/-- A non-negative weight with positive first moment has positive `k`-th
    moment, provided that moment is finite. -/
theorem invMoment_pos {k : ℕ} {w : ℝ → ℝ} (hw0 : ∀ t, 0 < t → 0 ≤ w t)
    (hk : IntegrableOn (fun t => t ^ (k - 1) * w t) (Ioi 0))
    (h1 : 0 < invMoment 1 w) : 0 < invMoment k w := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => t ^ (k - 1) * w t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (pow_nonneg (le_of_lt ht) _) (hw0 t ht)
  have hge : 0 ≤ invMoment k w := integral_nonneg_of_ae hnn
  rcases hge.lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hk).mp h.symm
    have hmem : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    have hw : (fun t => t ^ (1 - 1) * w t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
      filter_upwards [hz, hmem] with t ht hpos
      have hp : t ^ (k - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hpos)
      have : w t = 0 := by
        rcases mul_eq_zero.mp ht with h' | h'
        · exact absurd h' hp
        · exact h'
      simp [this]
    have : invMoment 1 w = 0 := by
      unfold invMoment
      rw [integral_congr_ae hw]
      simp
    linarith

/-- Factor by which a regulator weight multiplies the sharp-cutoff
    first-order coefficient, at fixed induced Newton constant:
    `k m_k / m₁^k`. -/
noncomputable def shapeFactor (k : ℕ) (w : ℝ → ℝ) : ℝ :=
  k * invMoment k w / invMoment 1 w ^ k

theorem shapeFactor_sharp {k : ℕ} (hk : 1 ≤ k) : shapeFactor k sharp = 1 := by
  unfold shapeFactor
  rw [invMoment_sharp hk, invMoment_sharp le_rfl]
  have : (k : ℝ) ≠ 0 := by positivity
  field_simp
  simp

/-- **Positivity.** For a non-negative weight with finite `k`-th moment and
    positive first moment the factor is positive. -/
theorem shapeFactor_pos {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ} (hw0 : ∀ t, 0 < t → 0 ≤ w t)
    (hfin : IntegrableOn (fun t => t ^ (k - 1) * w t) (Ioi 0))
    (h1 : 0 < invMoment 1 w) : 0 < shapeFactor k w := by
  unfold shapeFactor
  have := invMoment_pos hw0 hfin h1
  positivity

private theorem pow_invMoment_one_le_aux {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1)
    (h1i : IntegrableOn w (Ioi 0))
    (hfin : IntegrableOn (fun t => t ^ (k - 1) * w t) (Ioi 0))
    (h1 : 0 < invMoment 1 w) :
    invMoment 1 w ^ k ≤ k * invMoment k w := by
  set a := invMoment 1 w with ha_def
  have hI1 : ∫ t in Ioi (0 : ℝ), w t = a := by
    rw [ha_def]; unfold invMoment; simp
  have hcα : Continuous fun t : ℝ => 2 * a ^ (k - 1) - (max t 0) ^ (k - 1) := by
    fun_prop
  have hle := RegulatorExtremal.sharp_cutoff_maximizes_kinetic
    (μ := volume.restrict (Ioi (0 : ℝ))) (S := Iic a) (ρ := 1) (w := w)
    (α := fun t => 2 * a ^ (k - 1) - (max t 0) ^ (k - 1))
    (β := fun _ => a ^ (k - 1)) measurableSet_Iic one_pos hw0 hw1
    (by
      intro s hs
      have : (max s 0) ^ (k - 1) ≤ a ^ (k - 1) :=
        pow_le_pow_left₀ (le_max_right _ _) (max_le hs h1.le) _
      linarith)
    (by
      intro s hs
      have hs' : a ≤ s := (not_le.mp hs).le
      have : a ^ (k - 1) ≤ (max s 0) ^ (k - 1) :=
        pow_le_pow_left₀ h1.le (le_max_of_le_left hs') _
      linarith)
    (by
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iic]
      exact (hcα.integrableOn_Icc (a := 0) (b := a)).mono_set
        fun x hx => ⟨hx.2.le, hx.1⟩)
    (by
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iic]
      exact (continuous_const.integrableOn_Icc (a := 0) (b := a)).mono_set
        fun x hx => ⟨hx.2.le, hx.1⟩)
    (by
      refine ((h1i.const_mul (2 * a ^ (k - 1))).sub hfin).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have : max t 0 = t := max_eq_left (le_of_lt ht)
      simp only [Pi.sub_apply, this]
      ring)
    (h1i.mul_const _)
    (by
      rw [integral_mul_const, hI1, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi, ← intervalIntegral.integral_of_le h1.le,
        intervalIntegral.integral_const]
      simp)
  have hL : ∫ s, w s * (2 * a ^ (k - 1) - (max s 0) ^ (k - 1))
        ∂(volume.restrict (Ioi (0 : ℝ)))
      = 2 * a ^ (k - 1) * a - invMoment k w := by
    have hae : (fun s => w s * (2 * a ^ (k - 1) - (max s 0) ^ (k - 1)))
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun s => 2 * a ^ (k - 1) * w s - s ^ (k - 1) * w s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have : max t 0 = t := max_eq_left (le_of_lt ht)
      rw [this]; ring
    rw [integral_congr_ae hae, integral_sub (h1i.const_mul _) hfin,
      integral_const_mul, hI1]
    rfl
  have hR : ∫ s in Iic a, (2 * a ^ (k - 1) - (max s 0) ^ (k - 1))
        ∂(volume.restrict (Ioi (0 : ℝ)))
      = 2 * a ^ (k - 1) * a - a ^ k / k := by
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
    have hcongr : ∫ s in Ioc 0 a, (2 * a ^ (k - 1) - (max s 0) ^ (k - 1))
        = ∫ s in Ioc 0 a, (2 * a ^ (k - 1) - s ^ (k - 1)) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx => by
        simp only [max_eq_left (le_of_lt hx.1)]
    rw [hcongr, ← intervalIntegral.integral_of_le h1.le,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((continuous_pow _).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hc : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast hk'
    have h0 : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
    rw [hk', hc, h0]
    simp
    ring
  rw [hL, hR] at hle
  have hkpos : (0 : ℝ) < k := by positivity
  have : a ^ k / k ≤ invMoment k w := by linarith
  calc a ^ k = k * (a ^ k / k) := by field_simp
    _ ≤ k * invMoment k w := by gcongr

/-- A positive first moment is a finite one: the integral of a
    non-integrable function is zero by convention, so positivity of
    `invMoment 1 w` implies integrability of `w` on `t > 0`. -/
theorem integrableOn_of_invMoment_one_pos {w : ℝ → ℝ} (h1 : 0 < invMoment 1 w) :
    IntegrableOn w (Ioi 0) := by
  by_contra hni
  have hfun : (fun t : ℝ => t ^ (1 - 1) * w t) = w := by
    funext t; simp
  have hni' : ¬ Integrable (fun t => t ^ (1 - 1) * w t) (volume.restrict (Ioi (0 : ℝ))) := by
    rw [hfun]; exact hni
  have : invMoment 1 w = 0 := integral_undef hni'
  linarith

/-- The moments see the weight only on `t > 0`. -/
theorem invMoment_indicator (j : ℕ) (w : ℝ → ℝ) :
    invMoment j ((Ioi (0 : ℝ)).indicator w) = invMoment j w := by
  unfold invMoment
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
    simp only [indicator_of_mem ht]

/-- **Bounded weights.** For a weight with values in `[0, 1]` on `t > 0`,
    positive first moment and finite `k`-th moment, `m₁^k ≤ k m_k`: at fixed
    first moment the `k`-th moment is smallest for the sharp cutoff. The
    proof is the case `β = m₁^(k−1)`, `α = 2 m₁^(k−1) − t^(k−1)` of
    `RegulatorExtremal.sharp_cutoff_maximizes_kinetic`. -/
theorem pow_invMoment_one_le {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t) (hw1 : ∀ t, 0 < t → w t ≤ 1)
    (hfin : IntegrableOn (fun t => t ^ (k - 1) * w t) (Ioi 0))
    (h1 : 0 < invMoment 1 w) :
    invMoment 1 w ^ k ≤ k * invMoment k w := by
  have h1i := integrableOn_of_invMoment_one_pos h1
  have key := pow_invMoment_one_le_aux hk (w := (Ioi (0 : ℝ)).indicator w)
    (fun t => by
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simpa [indicator_of_mem ht] using hw0 t ht
      · simp [indicator_of_notMem ht])
    (fun t => by
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simpa [indicator_of_mem ht] using hw1 t ht
      · simp [indicator_of_notMem ht])
    (h1i.congr_fun (fun t ht => by simp only [indicator_of_mem ht]) measurableSet_Ioi)
    (hfin.congr_fun (fun t ht => by simp only [indicator_of_mem ht]) measurableSet_Ioi)
    (by rw [invMoment_indicator]; exact h1)
  rwa [invMoment_indicator, invMoment_indicator] at key

/-- **At least one.** For a weight with values in `[0, 1]` on `t > 0`, a
    finite `k`-th moment and a positive first moment, the factor is at least
    one. -/
theorem one_le_shapeFactor {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t) (hw1 : ∀ t, 0 < t → w t ≤ 1)
    (hfin : IntegrableOn (fun t => t ^ (k - 1) * w t) (Ioi 0))
    (h1 : 0 < invMoment 1 w) : 1 ≤ shapeFactor k w := by
  unfold shapeFactor
  rw [le_div_iff₀ (pow_pos h1 k), one_mul]
  exact pow_invMoment_one_le hk hw0 hw1 hfin h1

/-! ## The first-order coefficient for a general weight -/

/-- First-order coefficient for the weight `w`, given the sharp-cutoff
    coefficient `κ`: `κ · k m_k / m₁^k`. -/
noncomputable def shapedCoeff (κ : ℝ) (k : ℕ) (w : ℝ → ℝ) : ℝ := κ * shapeFactor k w

theorem shapedCoeff_sharp (κ : ℝ) {k : ℕ} (hk : 1 ≤ k) : shapedCoeff κ k sharp = κ := by
  rw [shapedCoeff, shapeFactor_sharp hk, mul_one]

/-- For a non-negative weight with finite `k`-th moment the coefficient has
    the sign of the sharp-cutoff coefficient. -/
theorem shapedCoeff_pos_iff {κ : ℝ} {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t)
    (hfin : IntegrableOn (fun t => t ^ (k - 1) * w t) (Ioi 0))
    (h1 : 0 < invMoment 1 w) : 0 < shapedCoeff κ k w ↔ 0 < κ := by
  unfold shapedCoeff
  exact mul_pos_iff_of_pos_right (shapeFactor_pos hk hw0 hfin h1)

theorem shapedCoeff_neg_iff {κ : ℝ} {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t)
    (hfin : IntegrableOn (fun t => t ^ (k - 1) * w t) (Ioi 0))
    (h1 : 0 < invMoment 1 w) : shapedCoeff κ k w < 0 ↔ κ < 0 := by
  unfold shapedCoeff
  have hf := shapeFactor_pos hk hw0 hfin h1
  constructor
  · intro h
    by_contra hc
    exact absurd h (not_lt.mpr (mul_nonneg (not_lt.mp hc) hf.le))
  · intro h
    exact mul_neg_of_neg_of_pos h hf

/-- For a weight with values in `[0, 1]` and finite moments the magnitude is
    at least that of the sharp cutoff. -/
theorem abs_le_abs_shapedCoeff (κ : ℝ) {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t) (hw1 : ∀ t, 0 < t → w t ≤ 1)
    (hfin : IntegrableOn (fun t => t ^ (k - 1) * w t) (Ioi 0))
    (h1 : 0 < invMoment 1 w) : |κ| ≤ |shapedCoeff κ k w| := by
  have h := one_le_shapeFactor hk hw0 hw1 hfin h1
  unfold shapedCoeff
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le one_pos h)]
  exact le_mul_of_one_le_right (abs_nonneg κ) h

/-! ## A bounded weight without a finite moment -/

/-- The minimal two-mass Pauli--Villars weight `(1 − e^{−u})²`, in the
    inverse variable `t = 1/u`, extended by zero to `t ≤ 0`. -/
noncomputable def pauliVillarsMinimal (t : ℝ) : ℝ :=
  if 0 < t then (1 - Real.exp (-t⁻¹)) ^ 2 else 0

/-- On `t > 0` the weight is `(1 − e^{−u})²` at `u = 1/t`. -/
theorem pauliVillarsMinimal_eq {t : ℝ} (ht : 0 < t) :
    pauliVillarsMinimal t = (1 - Real.exp (-t⁻¹)) ^ 2 := by
  simp [pauliVillarsMinimal, ht]

theorem pauliVillarsMinimal_mem (t : ℝ) :
    0 ≤ pauliVillarsMinimal t ∧ pauliVillarsMinimal t ≤ 1 := by
  unfold pauliVillarsMinimal
  split_ifs with ht
  · have h1 : Real.exp (-t⁻¹) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := inv_pos.mpr ht; linarith)
    have h0 : 0 < Real.exp (-t⁻¹) := Real.exp_pos _
    constructor
    · positivity
    · nlinarith
  · exact ⟨le_rfl, zero_le_one⟩

/-- The weight lies in `[0, 1]`, yet its `k`-th moment is infinite for every
    `k ≥ 2`, so the first-order coefficient does not exist for it. The
    integral in `invMoment` is then zero by convention, so `shapeFactor` and
    `shapedCoeff` carry no meaning for this weight; the sign and magnitude
    theorems exclude it through their integrability hypothesis. -/
theorem pauliVillarsMinimal_not_integrable {k : ℕ} (hk : 2 ≤ k) :
    ¬ IntegrableOn (fun t => t ^ (k - 1) * pauliVillarsMinimal t) (Ioi 0) := by
  intro h
  have h1 : IntegrableOn (fun t => t ^ (k - 1) * pauliVillarsMinimal t) (Ioi 1) :=
    h.mono_set (Ioi_subset_Ioi zero_le_one)
  have hinv : IntegrableOn (fun t : ℝ => (1 / 9 : ℝ) * t⁻¹) (Ioi 1) := by
    refine Integrable.mono' h1 (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := by linarith
    have hx0 : 0 < t⁻¹ := inv_pos.mpr ht0
    have hx1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1.le
    have he : (1 + t⁻¹) * Real.exp (-t⁻¹) ≤ 1 := by
      have := Real.add_one_le_exp t⁻¹
      rw [Real.exp_neg]
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith
    have he3 : (1 / 3 : ℝ) ≤ Real.exp (-t⁻¹) := by
      have h3 : Real.exp t⁻¹ ≤ 3 :=
        (Real.exp_le_exp.mpr hx1).trans Real.exp_one_lt_three.le
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) h3
    have hlow : t⁻¹ / 3 ≤ 1 - Real.exp (-t⁻¹) := by nlinarith
    have hsq : (t⁻¹ / 3) ^ 2 ≤ (1 - Real.exp (-t⁻¹)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have hpow : t ≤ t ^ (k - 1) := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ (k - 1) := pow_le_pow_right₀ ht1.le (by omega)
    have hval : pauliVillarsMinimal t = (1 - Real.exp (-t⁻¹)) ^ 2 := by
      simp [pauliVillarsMinimal, ht0]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), hval]
    calc (1 / 9 : ℝ) * t⁻¹ = t * (t⁻¹ / 3) ^ 2 := by field_simp; ring
      _ ≤ t ^ (k - 1) * (1 - Real.exp (-t⁻¹)) ^ 2 :=
        mul_le_mul hpow hsq (by positivity) (by positivity)
  have : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 1) := by
    have := hinv.const_mul 9
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only
    ring
  exact not_integrableOn_Ioi_inv this

end SKEFTHawking.RegulatorShape
