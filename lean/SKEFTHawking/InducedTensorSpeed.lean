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
integrals `∫ q^(n/2−1) q^j e^(−sq) dq`. The two expressions are inputs.
`truncatedSpeedSq` is defined as their ratio; no theorem here derives it from
an action or shows it to be the first-order expansion of the ratio of the
proper-time integrals; `ProperTimeExpansion` proves that expansion, taking
the heat-kernel trace as its input. This module proves the algebra that
follows:

- the combination of moments is `tensorSpeedCoeff k`
  (`moment_combination_eq`); the truncated speed satisfies
  `truncatedSpeedSq k x − 1 = tensorSpeedCoeff k · x / (kinetic expression)`
  (`truncatedSpeedSq_sub_one`) and has slope `tensorSpeedCoeff k` at `x = 0`
  (`truncatedSpeedSq_hasDerivAt`);
- `tensorSpeedCoeff 2 = 1/2`, `tensorSpeedCoeff 3 = −13/4`,
  `tensorSpeedCoeff 4 = −273/8`;
- for the minimal completion (the dispersion function acts on the scalar
  Laplacian of the slice) and a dispersion whose first correction is `q^k`,
  with no correction of lower order, the coefficient is negative for every
  `k ≥ 3` (`tensorSpeedCoeff_neg`) and positive at `k = 2`;
- the sign is a property of the completion: `scalarCompletionCoeff` and
  `diracCompletionCoeff` are defined as the minimal coefficient plus the
  shift a curvature coupling in the higher-derivative term produces (the
  shifts are inputs here; `ProperTimeExpansion` obtains them from the
  proper-time integrals, with the coupling terms of the heat-kernel trace as
  inputs),
  and each vanishes at one value of the coupling (`1/9` and `17/9` at
  `k = 2`);
- the limits on `x` that the GW170817 interval places on the first-order
  model `1 + κ x`, at the six sharp-cutoff coefficients.

## Scope

Every coefficient here is the value for the sharp proper-time cutoff. The
power `(Λ/M)^(2k−2)` and the coefficients belong to regulators that suppress
momenta above `Λ` fast enough for the `k`-th inverse moment of the weight to
be finite (`RegulatorShape`). For a regulator with a power-law tail, such as
Pauli--Villars with the minimal subtraction conditions, that moment is
infinite and the first-order expansion in `1/M^(2k−2)` does not exist.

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

/-- Quadratic first correction, minimal completion, sharp cutoff: the
    coefficient is positive. -/
theorem tensorSpeedCoeff_two : tensorSpeedCoeff 2 = 1 / 2 := by
  unfold tensorSpeedCoeff
  rw [momentA_two]
  norm_num

/-- Cubic first correction with no quadratic one, minimal completion, sharp
    cutoff: the coefficient is negative. -/
theorem tensorSpeedCoeff_three : tensorSpeedCoeff 3 = -13 / 4 := by
  unfold tensorSpeedCoeff
  rw [momentA_succ 2, momentA_two]
  norm_num

/-- Quartic first correction with no lower-order one, minimal completion,
    sharp cutoff. -/
theorem tensorSpeedCoeff_four : tensorSpeedCoeff 4 = -273 / 8 := by
  unfold tensorSpeedCoeff
  rw [momentA_succ 3, momentA_succ 2, momentA_two]
  norm_num

/-- For the minimal completion and a first correction `q^k` with `k ≥ 3`
    (no correction of lower order), the coefficient is negative. -/
theorem tensorSpeedCoeff_neg {k : ℕ} (hk : 3 ≤ k) : tensorSpeedCoeff k < 0 := by
  unfold tensorSpeedCoeff
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hbr : 2 - 8 / 15 * ((k : ℝ) - 1) * (k + 1 / 2) < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg (momentA_pos k) hbr

/-- For the minimal completion the first-order coefficient is positive
    exactly at `k = 2` among `k ≥ 2`, `k` being the order of the first
    correction. -/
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

/-- A Gamma-function ratio `Γ(k + a) / Γ(a)` is a ratio of two proper-time
    moments at the same `s`, rescaled by `s^k`: inserting `q^k` under the
    integral multiplies the moment by `Γ(k + a) / (Γ(a) s^k)`. Below this is
    applied to `momentA` and `momentB`; `momentE`, `diracKineticMoment` and
    the factor `1/k` of the proper-time integral are tied to integrals in
    `ProperTimeExpansion`, not here. -/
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

/-- Quadratic first correction, squared-Dirac-operator completion, sharp
    cutoff. -/
theorem diracSpeedCoeff_two : diracSpeedCoeff 2 = 17 / 4 := by
  unfold diracSpeedCoeff
  rw [momentA_two]
  norm_num

/-- Cubic first correction with no quadratic one, squared-Dirac-operator
    completion, sharp cutoff. -/
theorem diracSpeedCoeff_three : diracSpeedCoeff 3 = 85 / 4 := by
  unfold diracSpeedCoeff
  rw [momentA_succ 2, momentA_two]
  norm_num

/-- Quartic first correction with no lower-order one, squared-Dirac-operator
    completion, sharp cutoff. -/
theorem diracSpeedCoeff_four : diracSpeedCoeff 4 = 4011 / 32 := by
  unfold diracSpeedCoeff
  rw [momentA_succ 3, momentA_succ 2, momentA_two]
  norm_num

/-- For the completion in which the dispersion function acts on the squared
    spatial Dirac operator, the coefficient is positive at every order
    `k ≥ 1` of the first correction. -/
theorem diracSpeedCoeff_pos {k : ℕ} (hk : 1 ≤ k) : 0 < diracSpeedCoeff k := by
  unfold diracSpeedCoeff
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpoly : 0 < 16 * (k : ℝ) ^ 3 + 4 * k ^ 2 + 16 * k - 6 := by
    nlinarith [sq_nonneg (k : ℝ), pow_pos (by linarith : (0 : ℝ) < k) 3]
  exact div_pos (mul_pos (momentA_pos k) hpoly) (by positivity)

/-- For the minimal completions and a first correction of order `k ≥ 3`
    (no correction of lower order), the scalar and Dirac coefficients have
    opposite signs. -/
theorem scalar_neg_dirac_pos {k : ℕ} (hk : 3 ≤ k) :
    tensorSpeedCoeff k < 0 ∧ 0 < diracSpeedCoeff k :=
  ⟨tensorSpeedCoeff_neg hk, diracSpeedCoeff_pos (by omega)⟩

/-- First-order coefficient for `N_s` scalar and `N_D` Dirac fields, sharp
    cutoff and minimal completions. Each species is weighted by its share of
    the induced Newton constant, in which a Dirac field counts twice. The
    weighting rule is a definition here, not derived. -/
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

/-- For the sharp cutoff, the minimal completions and a cubic first
    correction with no quadratic one, `mixedSpeedCoeff` vanishes exactly when
    `13 N_s = 170 N_D`. -/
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


/-- For any `k`, the symmetric GW170817 bound on the speed ratio confines the
    truncated squared speed to `[(1 − τ)², (1 + τ)²]`. -/
theorem ligoSatisfied_iff_truncatedSpeedSq_mem {k : ℕ} {x : ℝ}
    (h : 0 ≤ truncatedSpeedSq k x) :
    GravitationalWaves.LigoSatisfied (Real.sqrt (truncatedSpeedSq k x) - 1) ↔
      (1 - GravitationalWaves.tolGW170817) ^ 2 ≤ truncatedSpeedSq k x ∧
      truncatedSpeedSq k x ≤ (1 + GravitationalWaves.tolGW170817) ^ 2 :=
  GravitationalWaves.c_GW_match_iff_chi_close_to_one h

/-! ## The truncated speed to first order -/

/-- The truncated squared speed has slope `tensorSpeedCoeff k` at `x = 0`.
    This is a statement about the ratio of the two first-order expressions,
    not about the ratio of the proper-time integrals they approximate. -/
theorem truncatedSpeedSq_hasDerivAt (k : ℕ) (hk : k ≠ 0) :
    HasDerivAt (truncatedSpeedSq k) (tensorSpeedCoeff k) 0 := by
  have hnum : HasDerivAt (fun x : ℝ => 1 - momentA k * x / k) (-(momentA k / k)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (momentA k / k)).const_sub 1
    simpa [mul_div_right_comm] using this
  have hden : HasDerivAt (fun x : ℝ => 1 - (momentB k - momentE k) * x / k)
      (-((momentB k - momentE k) / k)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul ((momentB k - momentE k) / k)).const_sub 1
    simpa [mul_div_right_comm] using this
  have h := hnum.div hden (by norm_num)
  have hfun : truncatedSpeedSq k = fun x : ℝ =>
      (1 - momentA k * x / k) / (1 - (momentB k - momentE k) * x / k) := by
    funext x; rfl
  rw [hfun]
  convert h using 1
  rw [← moment_combination_eq k hk]
  simp
  ring

/-- Same for the Dirac loop. -/
theorem diracTruncatedSpeedSq_hasDerivAt (k : ℕ) (hk : k ≠ 0) :
    HasDerivAt (diracTruncatedSpeedSq k) (diracSpeedCoeff k) 0 := by
  have hnum : HasDerivAt (fun x : ℝ => 1 - momentA k * x / k) (-(momentA k / k)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (momentA k / k)).const_sub 1
    simpa [mul_div_right_comm] using this
  have hden : HasDerivAt (fun x : ℝ => 1 - diracKineticMoment k * x / k)
      (-(diracKineticMoment k / k)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (diracKineticMoment k / k)).const_sub 1
    simpa [mul_div_right_comm] using this
  have h := hnum.div hden (by norm_num)
  have hfun : diracTruncatedSpeedSq k = fun x : ℝ =>
      (1 - momentA k * x / k) / (1 - diracKineticMoment k * x / k) := by
    funext x; rfl
  rw [hfun]
  convert h using 1
  rw [← dirac_moment_combination_eq k hk]
  simp
  ring

/-! ## Dependence on the curved-space completion

The coefficients above belong to the minimal completions: the scalar
dispersion function acts on the scalar Laplacian of the slice, and the Dirac
one on the square of the spatial Dirac operator. A completion that adds the
spatial curvature to the argument of the higher-derivative term changes the
gradient coefficient and leaves the kinetic one unchanged. The resulting
shifts, `−12 v a_k / k` and `−6 η (k − 1) a_k / k` with `a_k = momentA k`, are
written into the two definitions below. They are inputs from the
induced-action calculation; no theorem here derives them. -/

/-- Scalar loop with the operator `−∂_τ² + F(Δ) + v R⁽³⁾ Δ^(k−1) / M^(2k−2)`:
    first-order coefficient as a function of the curvature coupling `v`.
    `ProperTimeExpansion` shows that a coupling `u K_ij K^ij Δ^(k−1)` enters
    this coefficient as `v + u`. -/
noncomputable def scalarCompletionCoeff (k : ℕ) (v : ℝ) : ℝ :=
  tensorSpeedCoeff k - 12 * v * momentA k / k

theorem scalarCompletionCoeff_minimal (k : ℕ) :
    scalarCompletionCoeff k 0 = tensorSpeedCoeff k := by
  simp [scalarCompletionCoeff]

/-- The scalar coefficient vanishes at exactly one curvature coupling. -/
theorem scalarCompletionCoeff_eq_zero_iff {k : ℕ} (hk : k ≠ 0) (v : ℝ) :
    scalarCompletionCoeff k v = 0 ↔ v = tensorSpeedCoeff k * k / (12 * momentA k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hA := (momentA_pos k).ne'
  unfold scalarCompletionCoeff
  rw [eq_div_iff (by positivity)]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

theorem scalarCompletionCoeff_two (v : ℝ) :
    scalarCompletionCoeff 2 v = 1 / 2 - 9 / 2 * v := by
  unfold scalarCompletionCoeff
  rw [tensorSpeedCoeff_two, momentA_two]
  norm_num
  ring

/-- At `k = 2` the scalar coefficient is positive below `v = 1/9`, zero there
    and negative above: the sign belongs to the completion. -/
theorem scalarCompletionCoeff_two_pos_iff (v : ℝ) :
    0 < scalarCompletionCoeff 2 v ↔ v < 1 / 9 := by
  rw [scalarCompletionCoeff_two]
  constructor <;> intro h <;> linarith

theorem scalarCompletionCoeff_two_eq_zero_iff (v : ℝ) :
    scalarCompletionCoeff 2 v = 0 ↔ v = 1 / 9 := by
  rw [scalarCompletionCoeff_two]
  constructor <;> intro h <;> linarith

/-- Dirac loop with the higher-derivative function acting on
    `D̸₃² − η R⁽³⁾/4` (`η = 0`: squared Dirac operator; `η = 1`: spinor
    Laplacian): first-order coefficient as a function of `η`. -/
noncomputable def diracCompletionCoeff (k : ℕ) (η : ℝ) : ℝ :=
  diracSpeedCoeff k - 6 * η * (k - 1) * momentA k / k

theorem diracCompletionCoeff_minimal (k : ℕ) :
    diracCompletionCoeff k 0 = diracSpeedCoeff k := by
  simp [diracCompletionCoeff]

theorem diracCompletionCoeff_two (η : ℝ) :
    diracCompletionCoeff 2 η = 17 / 4 - 9 / 4 * η := by
  unfold diracCompletionCoeff
  rw [diracSpeedCoeff_two, momentA_two]
  norm_num
  ring

/-- At `k = 2` the Dirac coefficient is positive below `η = 17/9`, zero there
    and negative above. -/
theorem diracCompletionCoeff_two_pos_iff (η : ℝ) :
    0 < diracCompletionCoeff 2 η ↔ η < 17 / 9 := by
  rw [diracCompletionCoeff_two]
  constructor <;> intro h <;> linarith

theorem diracCompletionCoeff_two_eq_zero_iff (η : ℝ) :
    diracCompletionCoeff 2 η = 0 ↔ η = 17 / 9 := by
  rw [diracCompletionCoeff_two]
  constructor <;> intro h <;> linarith

/-- Spinor-Laplacian completion, `η = 1`, quadratic first correction, sharp
    cutoff. -/
theorem diracCompletionCoeff_one_two : diracCompletionCoeff 2 1 = 2 := by
  rw [diracCompletionCoeff_two]; norm_num

/-- Spinor-Laplacian completion, cubic first correction with no quadratic
    one, sharp cutoff. -/
theorem diracCompletionCoeff_one_three : diracCompletionCoeff 3 1 = 55 / 4 := by
  unfold diracCompletionCoeff
  rw [diracSpeedCoeff_three, momentA_succ 2, momentA_two]
  norm_num

/-- Spinor-Laplacian completion, quartic first correction with no
    lower-order one, sharp cutoff. -/
theorem diracCompletionCoeff_one_four : diracCompletionCoeff 4 1 = 1533 / 16 := by
  unfold diracCompletionCoeff
  rw [diracSpeedCoeff_four, momentA_succ 3, momentA_succ 2, momentA_two]
  norm_num

/-- For the spinor-Laplacian completion the coefficient is positive at every
    order `k ≥ 1`. -/
theorem diracCompletionCoeff_one_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < diracCompletionCoeff k 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have heq : diracCompletionCoeff k 1
      = momentA k * (16 * (k : ℝ) ^ 3 + 4 * k ^ 2 - 74 * k + 84) / (15 * k) := by
    unfold diracCompletionCoeff diracSpeedCoeff
    field_simp
    ring
  rw [heq]
  have hpoly : 0 < 16 * (k : ℝ) ^ 3 + 4 * k ^ 2 - 74 * k + 84 := by
    nlinarith [mul_nonneg hk0.le (sq_nonneg ((k : ℝ) - 2)), sq_nonneg ((k : ℝ) - 2),
      mul_nonneg hk0.le (sub_nonneg.mpr hk')]
  exact div_pos (mul_pos (momentA_pos k) hpoly) (by positivity)

/-! ## Hierarchy bounds from GW170817

The squared tensor speed is modelled to first order as `1 + κ x`,
`x = (Λ/M)^(2k−2)`. The bounds below are statements about that model. -/

/-- First-order model of the squared tensor speed. -/
def firstOrderSpeedSq (κ x : ℝ) : ℝ := 1 + κ * x

/-- For a positive coefficient the interval is the upper bound
    `x ≤ ((1 + 7×10⁻¹⁶)² − 1) / κ`. -/
theorem GW170817Interval_firstOrder_iff_of_pos {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) :
    PropagationCone.GW170817Interval (Real.sqrt (firstOrderSpeedSq κ x) - 1) ↔
      x ≤ ((1 + (7e-16 : ℝ)) ^ 2 - 1) / κ := by
  rw [PropagationCone.GW170817Interval_sqrt_iff, le_div_iff₀ hκ]
  unfold firstOrderSpeedSq
  constructor
  · rintro ⟨_, h2⟩
    linarith
  · intro h
    refine ⟨?_, by linarith⟩
    have : (1 - (3e-15 : ℝ)) ^ 2 ≤ 1 := by norm_num
    nlinarith [mul_nonneg hκ.le hx]

/-- For a negative coefficient the interval is the lower-end bound
    `x ≤ (1 − (1 − 3×10⁻¹⁵)²) / (−κ)`. -/
theorem GW170817Interval_firstOrder_iff_of_neg {κ x : ℝ} (hκ : κ < 0) (hx : 0 ≤ x) :
    PropagationCone.GW170817Interval (Real.sqrt (firstOrderSpeedSq κ x) - 1) ↔
      x ≤ (1 - (1 - (3e-15 : ℝ)) ^ 2) / (-κ) := by
  rw [PropagationCone.GW170817Interval_sqrt_iff, le_div_iff₀ (neg_pos.mpr hκ)]
  unfold firstOrderSpeedSq
  constructor
  · rintro ⟨h1, _⟩
    linarith
  · intro h
    refine ⟨by linarith, ?_⟩
    have : (1 : ℝ) ≤ (1 + (7e-16 : ℝ)) ^ 2 := by norm_num
    nlinarith [mul_nonneg (neg_pos.mpr hκ).le hx]

/-- Scalar loop, `k = 2`, sharp cutoff, minimal completion: the
    upper end of the interval requires `x ≤ 2.81e-15`. -/
theorem scalar_two_hierarchy {x : ℝ} (hx : 0 ≤ x)
    (h : PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (tensorSpeedCoeff 2) x) - 1)) : x ≤ 2.81e-15 := by
  have hκ : (0 : ℝ) < tensorSpeedCoeff 2 := by rw [tensorSpeedCoeff_two]; norm_num
  have := (GW170817Interval_firstOrder_iff_of_pos hκ hx).mp h
  rw [tensorSpeedCoeff_two] at this
  norm_num at this ⊢
  linarith

/-- Conversely `x ≤ 2.8e-15` satisfies the interval. -/
theorem scalar_two_hierarchy_suffices {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 2.8e-15) :
    PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (tensorSpeedCoeff 2) x) - 1) := by
  have hκ : (0 : ℝ) < tensorSpeedCoeff 2 := by rw [tensorSpeedCoeff_two]; norm_num
  refine (GW170817Interval_firstOrder_iff_of_pos hκ hx).mpr ?_
  rw [tensorSpeedCoeff_two]
  norm_num at h ⊢
  linarith

/-- Dirac loop, `k = 2`, sharp cutoff, minimal completion: the
    upper end of the interval requires `x ≤ 3.3e-16`. -/
theorem dirac_two_hierarchy {x : ℝ} (hx : 0 ≤ x)
    (h : PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (diracSpeedCoeff 2) x) - 1)) : x ≤ 3.3e-16 := by
  have hκ : (0 : ℝ) < diracSpeedCoeff 2 := by rw [diracSpeedCoeff_two]; norm_num
  have := (GW170817Interval_firstOrder_iff_of_pos hκ hx).mp h
  rw [diracSpeedCoeff_two] at this
  norm_num at this ⊢
  linarith

/-- Conversely `x ≤ 3.29e-16` satisfies the interval. -/
theorem dirac_two_hierarchy_suffices {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3.29e-16) :
    PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (diracSpeedCoeff 2) x) - 1) := by
  have hκ : (0 : ℝ) < diracSpeedCoeff 2 := by rw [diracSpeedCoeff_two]; norm_num
  refine (GW170817Interval_firstOrder_iff_of_pos hκ hx).mpr ?_
  rw [diracSpeedCoeff_two]
  norm_num at h ⊢
  linarith

/-- Scalar loop, `k = 3`, sharp cutoff, minimal completion, no
    correction of lower order than `q^3`: the lower end of the interval
    requires `x ≤ 1.85e-15`. -/
theorem scalar_three_hierarchy {x : ℝ} (hx : 0 ≤ x)
    (h : PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (tensorSpeedCoeff 3) x) - 1)) : x ≤ 1.85e-15 := by
  have hκ : tensorSpeedCoeff 3 < 0 := by rw [tensorSpeedCoeff_three]; norm_num
  have := (GW170817Interval_firstOrder_iff_of_neg hκ hx).mp h
  rw [tensorSpeedCoeff_three] at this
  norm_num at this ⊢
  linarith

/-- Conversely `x ≤ 1.84e-15` satisfies the interval. -/
theorem scalar_three_hierarchy_suffices {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1.84e-15) :
    PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (tensorSpeedCoeff 3) x) - 1) := by
  have hκ : tensorSpeedCoeff 3 < 0 := by rw [tensorSpeedCoeff_three]; norm_num
  refine (GW170817Interval_firstOrder_iff_of_neg hκ hx).mpr ?_
  rw [tensorSpeedCoeff_three]
  norm_num at h ⊢
  linarith

/-- Dirac loop, `k = 3`, sharp cutoff, minimal completion, no
    correction of lower order than `q^3`: the upper end of the interval requires `x ≤ 6.6e-17`. -/
theorem dirac_three_hierarchy {x : ℝ} (hx : 0 ≤ x)
    (h : PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (diracSpeedCoeff 3) x) - 1)) : x ≤ 6.6e-17 := by
  have hκ : (0 : ℝ) < diracSpeedCoeff 3 := by rw [diracSpeedCoeff_three]; norm_num
  have := (GW170817Interval_firstOrder_iff_of_pos hκ hx).mp h
  rw [diracSpeedCoeff_three] at this
  norm_num at this ⊢
  linarith

/-- Conversely `x ≤ 6.58e-17` satisfies the interval. -/
theorem dirac_three_hierarchy_suffices {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 6.58e-17) :
    PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (diracSpeedCoeff 3) x) - 1) := by
  have hκ : (0 : ℝ) < diracSpeedCoeff 3 := by rw [diracSpeedCoeff_three]; norm_num
  refine (GW170817Interval_firstOrder_iff_of_pos hκ hx).mpr ?_
  rw [diracSpeedCoeff_three]
  norm_num at h ⊢
  linarith

/-- Scalar loop, `k = 4`, sharp cutoff, minimal completion, no
    correction of lower order than `q^4`: the lower end of the interval
    requires `x ≤ 1.76e-16`. -/
theorem scalar_four_hierarchy {x : ℝ} (hx : 0 ≤ x)
    (h : PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (tensorSpeedCoeff 4) x) - 1)) : x ≤ 1.76e-16 := by
  have hκ : tensorSpeedCoeff 4 < 0 := by rw [tensorSpeedCoeff_four]; norm_num
  have := (GW170817Interval_firstOrder_iff_of_neg hκ hx).mp h
  rw [tensorSpeedCoeff_four] at this
  norm_num at this ⊢
  linarith

/-- Conversely `x ≤ 1.75e-16` satisfies the interval. -/
theorem scalar_four_hierarchy_suffices {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1.75e-16) :
    PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (tensorSpeedCoeff 4) x) - 1) := by
  have hκ : tensorSpeedCoeff 4 < 0 := by rw [tensorSpeedCoeff_four]; norm_num
  refine (GW170817Interval_firstOrder_iff_of_neg hκ hx).mpr ?_
  rw [tensorSpeedCoeff_four]
  norm_num at h ⊢
  linarith

/-- Dirac loop, `k = 4`, sharp cutoff, minimal completion, no
    correction of lower order than `q^4`: the upper end of the interval requires `x ≤ 1.12e-17`. -/
theorem dirac_four_hierarchy {x : ℝ} (hx : 0 ≤ x)
    (h : PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (diracSpeedCoeff 4) x) - 1)) : x ≤ 1.12e-17 := by
  have hκ : (0 : ℝ) < diracSpeedCoeff 4 := by rw [diracSpeedCoeff_four]; norm_num
  have := (GW170817Interval_firstOrder_iff_of_pos hκ hx).mp h
  rw [diracSpeedCoeff_four] at this
  norm_num at this ⊢
  linarith

/-- Conversely `x ≤ 1.11e-17` satisfies the interval. -/
theorem dirac_four_hierarchy_suffices {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1.11e-17) :
    PropagationCone.GW170817Interval
      (Real.sqrt (firstOrderSpeedSq (diracSpeedCoeff 4) x) - 1) := by
  have hκ : (0 : ℝ) < diracSpeedCoeff 4 := by rw [diracSpeedCoeff_four]; norm_num
  refine (GW170817Interval_firstOrder_iff_of_pos hκ hx).mpr ?_
  rw [diracSpeedCoeff_four]
  norm_num at h ⊢
  linarith

end SKEFTHawking.InducedTensorSpeed
