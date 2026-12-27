import SKEFTHawking.PropagationCone
import Mathlib

/-!
# Tensor speed induced by a matter loop with a Lorentz-violating dispersion

## Overview

A scalar loop with Euclidean operator `Δ_τ + F(Δ_x)`,
`F(q) = q + q^k / M^(2k−2)`, cut off in proper time at `s ≥ 1/Λ²`, induces a
gravitational action whose transverse-traceless sector has kinetic coefficient
`b₂` and gradient coefficient `−b₁`. To first order in `x = (Λ/M)^(2k−2)` the
two coefficients are, up to a common positive factor,

  `−b₁ ∝ 1 − momentA k · x / k`,
  `b₂ ∝ 1 − (momentB k − momentE k) · x / k`,

where the three moments are ratios of Gamma functions arising from the
integrals `∫ q^(n/2−1) q^j e^(−sq) dq`. This module proves the algebra that
follows from those two expressions:

- the combination of moments is `tensorSpeedCoeff k`
  (`moment_combination_eq`), so `c_T² − 1 = tensorSpeedCoeff k · x` to first
  order (`truncatedSpeedSq_sub_one`);
- `tensorSpeedCoeff 2 = 1/2`, `tensorSpeedCoeff 3 = −13/4`,
  `tensorSpeedCoeff 4 = −273/8`;
- the coefficient is negative for every `k ≥ 3` (`tensorSpeedCoeff_neg`), and
  positive at `k = 2`: the first Lorentz-violating order decides whether the
  tensor mode is faster or slower than matter.

## Scope

The heat-kernel coefficients and the moment integrals are inputs, taken from
the induced-action calculation (Nesterov and Solodukhin, arXiv:1007.1246,
Eqs. (6.24)–(6.27)). They are not formalized here. The loop is a scalar loop;
no statement is made about fermion loops or about the photon sector.
-/

namespace SKEFTHawking.InducedTensorSpeed

open Real

/-- `Γ(k + 1/2) / Γ(1/2)`: the moment entering the gradient coefficient. -/
noncomputable def momentA (k : ℕ) : ℝ := Gamma (k + 1 / 2) / Gamma (1 / 2)

/-- `Γ(k + 3/2) / Γ(3/2)`: the moment of the `P₃` term of the kinetic
    coefficient. -/
noncomputable def momentB (k : ℕ) : ℝ := Gamma (k + 3 / 2) / Gamma (3 / 2)

/-- `k (k − 1) Γ(k + 3/2) / Γ(7/2)`: the moment of the `F″` term of the
    kinetic coefficient. -/
noncomputable def momentE (k : ℕ) : ℝ :=
  k * (k - 1) * Gamma (k + 3 / 2) / Gamma (7 / 2)

/-- First-order coefficient of the squared tensor speed in
    `x = (Λ/M)^(2k−2)`. -/
noncomputable def tensorSpeedCoeff (k : ℕ) : ℝ :=
  momentA k * (2 - 8 / 15 * (k - 1) * (k + 1 / 2))

private theorem gamma_half_pos : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)

private theorem gamma_three_halves : Gamma (3 / 2) = 1 / 2 * Gamma (1 / 2) := by
  have h := Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
  exact h

private theorem gamma_seven_halves : Gamma (7 / 2) = 15 / 8 * Gamma (1 / 2) := by
  have h1 := Gamma_add_one (s := (5 / 2 : ℝ)) (by norm_num)
  have h2 := Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
  rw [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] at h1
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h2
  rw [h1, h2, gamma_three_halves]
  ring

private theorem gamma_shift (k : ℕ) :
    Gamma (k + 3 / 2) = (k + 1 / 2) * Gamma (k + 1 / 2) := by
  have hk : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  have h := Gamma_add_one hk
  rw [show (k : ℝ) + 1 / 2 + 1 = k + 3 / 2 by ring] at h
  exact h

theorem momentA_pos (k : ℕ) : 0 < momentA k :=
  div_pos (Gamma_pos_of_pos (by positivity)) gamma_half_pos

/-- The moments combine to the first-order coefficient. -/
theorem moment_combination_eq (k : ℕ) (hk : k ≠ 0) :
    (momentB k - momentE k - momentA k) / k = tensorSpeedCoeff k := by
  have hG := gamma_half_pos.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  unfold momentB momentE tensorSpeedCoeff momentA
  rw [gamma_shift, gamma_three_halves, gamma_seven_halves]
  field_simp
  ring

/-- Squared tensor speed from the two first-order coefficients. -/
noncomputable def truncatedSpeedSq (k : ℕ) (x : ℝ) : ℝ :=
  PropagationCone.speedSq (1 - (momentB k - momentE k) * x / k)
    (1 - momentA k * x / k)

/-- The squared tensor speed differs from one by `tensorSpeedCoeff k · x`
    divided by the kinetic coefficient. -/
theorem truncatedSpeedSq_sub_one (k : ℕ) (hk : k ≠ 0) (x : ℝ)
    (hden : 1 - (momentB k - momentE k) * x / k ≠ 0) :
    truncatedSpeedSq k x - 1
      = tensorSpeedCoeff k * x / (1 - (momentB k - momentE k) * x / k) := by
  rw [← moment_combination_eq k hk]
  unfold truncatedSpeedSq PropagationCone.speedSq
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [div_sub_one hden]
  congr 1
  field_simp
  ring

/-- At `x = 0` the speed is the matter speed. -/
theorem truncatedSpeedSq_zero (k : ℕ) : truncatedSpeedSq k 0 = 1 := by
  simp [truncatedSpeedSq, PropagationCone.speedSq]

theorem momentA_two : momentA 2 = 3 / 4 := by
  unfold momentA
  have h1 := Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
  rw [show ((2 : ℕ) : ℝ) + 1 / 2 = 3 / 2 + 1 by norm_num, h1, gamma_three_halves]
  field_simp [gamma_half_pos.ne']
  norm_num

theorem momentA_succ (k : ℕ) : momentA (k + 1) = (k + 1 / 2) * momentA k := by
  unfold momentA
  rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = k + 3 / 2 by push_cast; ring, gamma_shift]
  ring

/-- Quadratic first correction: the tensor mode is faster than matter. -/
theorem tensorSpeedCoeff_two : tensorSpeedCoeff 2 = 1 / 2 := by
  unfold tensorSpeedCoeff
  rw [momentA_two]
  norm_num

/-- Cubic first correction: the tensor mode is slower than matter. -/
theorem tensorSpeedCoeff_three : tensorSpeedCoeff 3 = -13 / 4 := by
  unfold tensorSpeedCoeff
  rw [momentA_succ 2, momentA_two]
  norm_num

theorem tensorSpeedCoeff_four : tensorSpeedCoeff 4 = -273 / 8 := by
  unfold tensorSpeedCoeff
  rw [momentA_succ 3, momentA_succ 2, momentA_two]
  norm_num

/-- For every first Lorentz-violating order `k ≥ 3` the coefficient is
    negative. -/
theorem tensorSpeedCoeff_neg {k : ℕ} (hk : 3 ≤ k) : tensorSpeedCoeff k < 0 := by
  unfold tensorSpeedCoeff
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hbr : 2 - 8 / 15 * ((k : ℝ) - 1) * (k + 1 / 2) < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg (momentA_pos k) hbr

/-- The sign of the first-order coefficient is positive exactly at `k = 2`
    among `k ≥ 2`. -/
theorem tensorSpeedCoeff_pos_iff {k : ℕ} (hk : 2 ≤ k) :
    0 < tensorSpeedCoeff k ↔ k = 2 := by
  constructor
  · intro h
    by_contra hne
    have h3 : 3 ≤ k := by omega
    exact absurd h (not_lt.mpr (tensorSpeedCoeff_neg h3).le)
  · rintro rfl
    rw [tensorSpeedCoeff_two]
    norm_num

/-- With the quadratic correction, the GW170817 bound on the speed ratio
    confines the truncated squared speed to `[(1 − τ)², (1 + τ)²]`. -/
theorem ligoSatisfied_iff_truncatedSpeedSq_mem {k : ℕ} {x : ℝ}
    (h : 0 ≤ truncatedSpeedSq k x) :
    GravitationalWaves.LigoSatisfied (Real.sqrt (truncatedSpeedSq k x) - 1) ↔
      (1 - GravitationalWaves.tolGW170817) ^ 2 ≤ truncatedSpeedSq k x ∧
      truncatedSpeedSq k x ≤ (1 + GravitationalWaves.tolGW170817) ^ 2 :=
  GravitationalWaves.c_GW_match_iff_chi_close_to_one h

end SKEFTHawking.InducedTensorSpeed
