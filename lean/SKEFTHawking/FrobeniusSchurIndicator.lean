import SKEFTHawking.SelfDualModularData

/-!
# The Frobenius-Schur condition on self-dual modular data

`fsIndicator D m = ∑ i j, N_ij^m S_0i S_0j (θ_i / θ_j)²` is Bantay's formula for the second
Frobenius-Schur indicator. In a modular category with self-dual simple objects it takes only the
values `1` and `-1`. `SelfDualModularData` does not include that condition.

For the Ising `S` matrix with middle twist `exp(2πi c/8)` the condition is restrictive: it holds
exactly when `c` is half an odd integer (`isingAny_indicator_iff`). It is `1` at
the Ising twist (`c = 1/2`) and `-1` at the SU(2)_2 twist (`c = 3/2`). The statement that these values are realized by categories is not proved here.
-/

open Finset
open scoped Real

namespace SKEFTHawking

/-- Bantay's formula for the second Frobenius-Schur indicator of the label `m`. -/
noncomputable def SelfDualModularData.fsIndicator (D : SelfDualModularData) (m : Fin D.n) : ℂ :=
  ∑ i, ∑ j, (D.N i j m : ℂ) * D.S D.vac i * D.S D.vac j * (D.θ i / D.θ j) ^ 2

/-- The same sum for the Ising `S` matrix with an arbitrary nonzero middle twist `x`. -/
theorem ising_family_indicator (x : ℂ) (hx : x ≠ 0) (m : Fin 3) :
    ∑ i, ∑ j, (su2kFusion 2 i j m : ℂ) * (S_k2 0 i : ℂ) * (S_k2 0 j : ℂ) *
      ((![1, x, -1] : Fin 3 → ℂ) i / (![1, x, -1] : Fin 3 → ℂ) j) ^ 2 =
    ![1, (x ^ 2 + (x ^ 2)⁻¹) / (√2 : ℝ), 1] m := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  fin_cases m <;> simp [Fin.sum_univ_three, su2kFusion, S_k2] <;> field_simp <;>
    first | (linear_combination (0 : ℂ) * h2) | (rw [h2]; ring)

/-- `(x² + x⁻²)/√2 = ±1` exactly when `x⁸ = -1`. -/
theorem indicator_sq_iff (x : ℂ) (hx : x ≠ 0) :
    ((x ^ 2 + (x ^ 2)⁻¹) / (√2 : ℝ) = 1 ∨ (x ^ 2 + (x ^ 2)⁻¹) / (√2 : ℝ) = -1) ↔ x ^ 8 = -1 := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← mul_self_eq_one_iff, ← pow_two, div_pow, h2]
  field_simp
  constructor <;> intro h <;> linear_combination h

/-- `exp(2πi c/8)⁸ = -1` exactly when `c` is half an odd integer. -/
theorem exp_pow_eight_eq_neg_one_iff (c : ℚ) :
    Complex.exp (2 * π * Complex.I * (c : ℂ) / 8) ^ 8 = -1 ↔ ∃ n : ℤ, c = (2 * n + 1) / 2 := by
  have hpi : (2 * (π : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  have e : ((c : ℂ) = (2 * n + 1) / 2) ↔ c = (2 * n + 1) / 2 := by
    rw [show ((2 * n + 1) / 2 : ℂ) = (((2 * n + 1) / 2 : ℚ) : ℂ) by push_cast; ring]
    exact Rat.cast_inj
  rw [← e]
  constructor
  · intro h
    apply mul_left_cancel₀ hpi
    linear_combination h
  · intro h
    rw [h]; push_cast; ring

/-- Indicators of the Ising family. Only the middle label constrains the twist. -/
theorem isingAny_indicator (c : ℚ) (m : Fin 3) :
    (isingAny c).fsIndicator m =
      ![1, (Complex.exp (2 * π * Complex.I * (c : ℂ) / 8) ^ 2 +
        (Complex.exp (2 * π * Complex.I * (c : ℂ) / 8) ^ 2)⁻¹) / (√2 : ℝ), 1] m :=
  ising_family_indicator _ (Complex.exp_ne_zero _) m

/-- **The Frobenius-Schur condition cuts the Ising family to eight classes modulo 8.** Every
indicator of `isingAny c` is `1` or `-1` exactly when `c` is half an odd integer. -/
theorem isingAny_indicator_iff (c : ℚ) :
    (∀ m : Fin 3, (isingAny c).fsIndicator m = 1 ∨ (isingAny c).fsIndicator m = -1) ↔
      ∃ n : ℤ, c = (2 * n + 1) / 2 := by
  rw [← exp_pow_eight_eq_neg_one_iff, ← indicator_sq_iff _ (Complex.exp_ne_zero _)]
  simp only [isingAny_indicator]
  constructor
  · intro h; exact h 1
  · intro h m; fin_cases m
    · exact Or.inl rfl
    · exact h
    · exact Or.inl rfl

private theorem indicator_exp (t : ℝ) :
    (Complex.exp (t * Complex.I) ^ 2 + (Complex.exp (t * Complex.I) ^ 2)⁻¹) = (2 * Real.cos (2 * t) : ℝ) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- The middle indicator is `1` at the Ising twist, `c = 1/2`. -/
theorem isingAny_half_indicator : (isingAny (1 / 2)).fsIndicator (1 : Fin 3) = 1 := by
  rw [isingAny_indicator]
  have e : 2 * (π : ℂ) * Complex.I * ((1 / 2 : ℚ) : ℂ) / 8 = ((π / 8 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hc : Real.cos (2 * (π / 8)) = √2 / 2 := by rw [show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, e, indicator_exp, hc]
  push_cast; field_simp

/-- The middle indicator is `-1` at the SU(2)_2 twist, `c = 3/2`. -/
theorem isingAny_three_halves_indicator : (isingAny (3 / 2)).fsIndicator (1 : Fin 3) = -1 := by
  rw [isingAny_indicator]
  have e : 2 * (π : ℂ) * Complex.I * ((3 / 2 : ℚ) : ℂ) / 8 = ((3 * π / 8 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hc : Real.cos (2 * (3 * π / 8)) = -(√2 / 2) := by
    rw [show 2 * (3 * π / 8) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, e, indicator_exp, hc]
  push_cast; field_simp

end SKEFTHawking
