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

Every coefficient here is the value for the sharp proper-time cutoff. The
power `(Λ/M)^(2k−2)` and the coefficients belong to regulators that suppress
momenta above `Λ` exponentially. A regulator with a power-law tail, such as
Pauli--Villars with the minimal subtraction conditions, gives a correction
that decays as `(Λ/M)²` for every `k`, and its first-order expansion in
`1/M^(2k−2)` does not exist.

The heat-kernel coefficients and the moment integrals are inputs, taken from
the induced-action calculation (Nesterov and Solodukhin, arXiv:1007.1246,
Eqs. (6.24)–(6.27)). They are not formalized here.

The Dirac section treats the operator `γ⁰∇_τ + i D̸₃ g(D̸₃²)`, whose kinetic
coefficient carries the additional moment `diracKineticMoment`. Its
first-order coefficient `diracSpeedCoeff` is positive for every `k ≥ 1`. The
value belongs to that curved-space completion of the dispersion; a completion
in which the higher-derivative function acts on a different second-order
operator has a different gradient coefficient. No statement is made about the
photon sector.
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

/-! ## The moments as integrals -/

/-- The proper-time moment `∫₀^∞ q^(a−1) e^(−s q) dq`. -/
noncomputable def moment (a s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(s * t))

theorem moment_eq {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    moment a s = (1 / s) ^ a * Gamma a :=
  Real.integral_rpow_mul_exp_neg_mul_Ioi ha hs

/-- Every Gamma-function ratio used above is a ratio of two proper-time
    moments at the same `s`, rescaled by `s^k`: inserting `q^k` under the
    integral multiplies the moment by `Γ(k + a) / (Γ(a) s^k)`. -/
theorem gamma_ratio_eq_moment_ratio {a s : ℝ} (k : ℕ) (ha : 0 < a) (hs : 0 < s) :
    Gamma (k + a) / Gamma a = s ^ k * moment (k + a) s / moment a s := by
  have hka : 0 < (k : ℝ) + a := by positivity
  rw [moment_eq hka hs, moment_eq ha hs]
  have hG : Gamma a ≠ 0 := (Gamma_pos_of_pos ha).ne'
  have hpow : (1 / s) ^ ((k : ℝ) + a) = (1 / s) ^ k * (1 / s) ^ a := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast]
  have hsa : (1 / s) ^ a ≠ 0 := (Real.rpow_pos_of_pos (by positivity) a).ne'
  have hsk : s ^ k * (1 / s) ^ k = 1 := by
    rw [← mul_pow, mul_one_div_cancel hs.ne', one_pow]
  rw [hpow]
  field_simp
  rw [mul_comm] at hsk
  nlinarith [hsk]

theorem momentA_eq_moment_ratio (k : ℕ) {s : ℝ} (hs : 0 < s) :
    momentA k = s ^ k * moment (k + 1 / 2) s / moment (1 / 2) s :=
  gamma_ratio_eq_moment_ratio k (by norm_num) hs

theorem momentB_eq_moment_ratio (k : ℕ) {s : ℝ} (hs : 0 < s) :
    momentB k = s ^ k * moment (k + 3 / 2) s / moment (3 / 2) s :=
  gamma_ratio_eq_moment_ratio k (by norm_num) hs

/-! ## Dirac loop -/

/-- Moment of the kinetic coefficient of the Dirac loop for the operator
    `γ⁰∇_τ + i D̸₃ g(D̸₃²)`. -/
noncomputable def diracKineticMoment (k : ℕ) : ℝ :=
  2 / 15 * (8 * (k : ℝ) ^ 2 - 2 * k + 9) * Gamma (k + 3 / 2) / Gamma (1 / 2)

/-- First-order coefficient of the squared tensor speed for the Dirac loop. -/
noncomputable def diracSpeedCoeff (k : ℕ) : ℝ :=
  momentA k * (16 * (k : ℝ) ^ 3 + 4 * k ^ 2 + 16 * k - 6) / (15 * k)

/-- The Dirac moments combine to the first-order coefficient. -/
theorem dirac_moment_combination_eq (k : ℕ) (hk : k ≠ 0) :
    (diracKineticMoment k - momentA k) / k = diracSpeedCoeff k := by
  have hG := gamma_half_pos.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  unfold diracKineticMoment diracSpeedCoeff momentA
  rw [gamma_shift]
  field_simp
  ring

/-- Squared tensor speed of the Dirac loop from its two first-order
    coefficients. -/
noncomputable def diracTruncatedSpeedSq (k : ℕ) (x : ℝ) : ℝ :=
  PropagationCone.speedSq (1 - diracKineticMoment k * x / k)
    (1 - momentA k * x / k)

theorem diracTruncatedSpeedSq_sub_one (k : ℕ) (hk : k ≠ 0) (x : ℝ)
    (hden : 1 - diracKineticMoment k * x / k ≠ 0) :
    diracTruncatedSpeedSq k x - 1
      = diracSpeedCoeff k * x / (1 - diracKineticMoment k * x / k) := by
  rw [← dirac_moment_combination_eq k hk]
  unfold diracTruncatedSpeedSq PropagationCone.speedSq
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [div_sub_one hden]
  congr 1
  field_simp
  ring

/-- A rescaled linear dispersion `F(q) = (1 + μ) q` is the case `k = 1`, where
    the coefficient is one: the tensor speed follows the matter speed. -/
theorem diracSpeedCoeff_one : diracSpeedCoeff 1 = 1 := by
  unfold diracSpeedCoeff momentA
  have h := Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  rw [show ((1 : ℕ) : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num, h]
  field_simp [gamma_half_pos.ne']
  norm_num

theorem diracSpeedCoeff_two : diracSpeedCoeff 2 = 17 / 4 := by
  unfold diracSpeedCoeff
  rw [momentA_two]
  norm_num

theorem diracSpeedCoeff_three : diracSpeedCoeff 3 = 85 / 4 := by
  unfold diracSpeedCoeff
  rw [momentA_succ 2, momentA_two]
  norm_num

theorem diracSpeedCoeff_four : diracSpeedCoeff 4 = 4011 / 32 := by
  unfold diracSpeedCoeff
  rw [momentA_succ 3, momentA_succ 2, momentA_two]
  norm_num

/-- The Dirac coefficient is positive at every order `k ≥ 1`. -/
theorem diracSpeedCoeff_pos {k : ℕ} (hk : 1 ≤ k) : 0 < diracSpeedCoeff k := by
  unfold diracSpeedCoeff
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpoly : 0 < 16 * (k : ℝ) ^ 3 + 4 * k ^ 2 + 16 * k - 6 := by
    nlinarith [sq_nonneg (k : ℝ), pow_pos (by linarith : (0 : ℝ) < k) 3]
  exact div_pos (mul_pos (momentA_pos k) hpoly) (by positivity)

/-- Scalar and Dirac loops shift the tensor speed in opposite directions at
    every order `k ≥ 3`. -/
theorem scalar_neg_dirac_pos {k : ℕ} (hk : 3 ≤ k) :
    tensorSpeedCoeff k < 0 ∧ 0 < diracSpeedCoeff k :=
  ⟨tensorSpeedCoeff_neg hk, diracSpeedCoeff_pos (by omega)⟩

/-- First-order coefficient for `N_s` scalar and `N_D` Dirac fields. Each
    species is weighted by its share of the induced Newton constant, in which
    a Dirac field counts twice. -/
noncomputable def mixedSpeedCoeff (k : ℕ) (N_s N_D : ℝ) : ℝ :=
  (N_s * tensorSpeedCoeff k + 2 * N_D * diracSpeedCoeff k) / (N_s + 2 * N_D)

theorem mixedSpeedCoeff_scalar_only (k : ℕ) {N_s : ℝ} (h : N_s ≠ 0) :
    mixedSpeedCoeff k N_s 0 = tensorSpeedCoeff k := by
  unfold mixedSpeedCoeff
  simp only [mul_zero, zero_mul, add_zero]
  exact mul_div_cancel_left₀ _ h

theorem mixedSpeedCoeff_dirac_only (k : ℕ) {N_D : ℝ} (h : N_D ≠ 0) :
    mixedSpeedCoeff k 0 N_D = diracSpeedCoeff k := by
  unfold mixedSpeedCoeff
  simp only [zero_mul, zero_add]
  exact mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero h)

/-- At cubic order the two species cancel exactly when `13 N_s = 170 N_D`. -/
theorem mixedSpeedCoeff_three_eq_zero_iff {N_s N_D : ℝ}
    (h : N_s + 2 * N_D ≠ 0) :
    mixedSpeedCoeff 3 N_s N_D = 0 ↔ 13 * N_s = 170 * N_D := by
  unfold mixedSpeedCoeff
  rw [tensorSpeedCoeff_three, diracSpeedCoeff_three, div_eq_zero_iff]
  constructor
  · rintro (h1 | h1)
    · linarith
    · exact absurd h1 h
  · intro h1
    left
    linarith


/-- With the quadratic correction, the GW170817 bound on the speed ratio
    confines the truncated squared speed to `[(1 − τ)², (1 + τ)²]`. -/
theorem ligoSatisfied_iff_truncatedSpeedSq_mem {k : ℕ} {x : ℝ}
    (h : 0 ≤ truncatedSpeedSq k x) :
    GravitationalWaves.LigoSatisfied (Real.sqrt (truncatedSpeedSq k x) - 1) ↔
      (1 - GravitationalWaves.tolGW170817) ^ 2 ≤ truncatedSpeedSq k x ∧
      truncatedSpeedSq k x ≤ (1 + GravitationalWaves.tolGW170817) ^ 2 :=
  GravitationalWaves.c_GW_match_iff_chi_close_to_one h

end SKEFTHawking.InducedTensorSpeed
