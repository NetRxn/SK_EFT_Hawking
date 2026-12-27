import Mathlib
import SKEFTHawking.SU2kSMatrix
import SKEFTHawking.RibbonCategory
import SKEFTHawking.SU2kSineSMatrix

/-!
# The library matrices `S_k1 … S_k5` are the sine matrix

Every entry, not only the vacuum row, equals
`√(2/(k+2)) sin((i+1)(j+1)π/(k+2))`. Full Verlinde tables at `k = 1, 2` follow.
-/

open Finset SKEFTHawking.SU2kSine
open scoped Real

namespace SKEFTHawking.SU2kConcrete

/-- A matrix whose vacuum row is the sine row, and whose other entries are the signed
vacuum-row entries dictated by `sin(x + π) = -sin x`, is the sine matrix. -/
theorem eq_sineS_of_row0 (k : ℕ) (S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (h0 : ∀ b : Fin (k + 1), S 0 b =
      √(2 / ((k : ℝ) + 2)) * Real.sin (((b : ℕ) + 1 : ℝ) * (π / ((k : ℝ) + 2))))
    (h : ∀ i j : Fin (k + 1),
      (∃ (b : Fin (k + 1)) (q : ℕ),
        ((i : ℕ) + 1) * ((j : ℕ) + 1) = (k + 2) * q + ((b : ℕ) + 1) ∧ S i j = (-1) ^ q * S 0 b) ∨
      (∃ q : ℕ, ((i : ℕ) + 1) * ((j : ℕ) + 1) = (k + 2) * q ∧ S i j = 0)) :
    S = sineS k := by
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  ext i j
  rw [sineS_apply]
  rcases h i j with ⟨b, q, hq, hS⟩ | ⟨q, hq, hS⟩
  · have hq' : ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) = (k + 2) * q + ((b : ℕ) + 1) := by
      exact_mod_cast hq
    rw [hS, h0, hq', show ((k + 2 : ℝ) * q + ((b : ℕ) + 1)) * π / (k + 2) =
      ((b : ℕ) + 1 : ℝ) * (π / ((k : ℝ) + 2)) + q * π by field_simp; ring, Real.sin_add_nat_mul_pi]
    ring
  · have hq' : ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) = (k + 2) * q := by exact_mod_cast hq
    rw [hS, hq', show ((k + 2 : ℝ) * q) * π / (k + 2) = q * π by field_simp, Real.sin_nat_mul_pi,
      mul_zero]

theorem S_k1_row0_sin (b : Fin 2) :
    S_k1 0 b = √(2 / (((1 : ℕ) : ℝ) + 2)) * Real.sin (((b : ℕ) + 1 : ℝ) * (π / (((1 : ℕ) : ℝ) + 2))) := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have h2' : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h : (1 : ℝ) / √2 = √(2 / (((1 : ℕ) : ℝ) + 2)) * Real.sin (π / (((1 : ℕ) : ℝ) + 2)) := by
    rw [show (((1 : ℕ) : ℝ) + 2) = 3 by norm_num, Real.sin_pi_div_three, Real.sqrt_div (by norm_num)]
    field_simp
    linarith
  fin_cases b
  · simpa [S_k1] using h
  · have e : ((((1 : Fin 2) : ℕ) : ℝ) + 1) * (π / (((1 : ℕ) : ℝ) + 2)) = π - π / (((1 : ℕ) : ℝ) + 2) := by
      push_cast [Fin.val_one]; ring
    change S_k1 0 1 = √(2 / (((1 : ℕ) : ℝ) + 2)) *
      Real.sin ((((1 : Fin 2) : ℕ) + 1 : ℝ) * (π / (((1 : ℕ) : ℝ) + 2)))
    rw [e, Real.sin_pi_sub, ← h]
    simp [S_k1]

theorem S_k2_row0_sin (b : Fin 3) :
    S_k2 0 b = √(2 / (((2 : ℕ) : ℝ) + 2)) * Real.sin (((b : ℕ) + 1 : ℝ) * (π / (((2 : ℕ) : ℝ) + 2))) := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have h2' : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hn : √(2 / (((2 : ℕ) : ℝ) + 2)) = 1 / √2 := by
    rw [show (2 / (((2 : ℕ) : ℝ) + 2)) = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have h4 : (((2 : ℕ) : ℝ) + 2) = 4 := by norm_num
  have h : (1 : ℝ) / 2 = 1 / √2 * Real.sin (π / 4) := by
    rw [Real.sin_pi_div_four]; field_simp
  rw [hn, h4]
  fin_cases b
  · simpa [S_k2] using h
  · change S_k2 0 1 = 1 / √2 * Real.sin ((((1 : Fin 3) : ℕ) + 1 : ℝ) * (π / 4))
    rw [show (((1 : Fin 3) : ℕ) + 1 : ℝ) * (π / 4) = π / 2 by push_cast [Fin.val_one]; ring,
      Real.sin_pi_div_two]
    simp [S_k2]
  · change S_k2 0 2 = 1 / √2 * Real.sin ((((2 : Fin 3) : ℕ) + 1 : ℝ) * (π / 4))
    rw [show (((2 : Fin 3) : ℕ) + 1 : ℝ) * (π / 4) = π - π / 4 by push_cast [Fin.val_two]; ring,
      Real.sin_pi_sub, ← h]
    simp [S_k2]

/-- Sine formula for every entry of `S_k1`. -/
theorem S_k1_eq_sine : S_k1 = sineS 1 := by
  refine eq_sineS_of_row0 1 S_k1 S_k1_row0_sin fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨0, 0, by norm_num, by norm_num [S_k1, neg_div]⟩
  · exact Or.inl ⟨1, 0, by norm_num, by norm_num [S_k1, neg_div]⟩
  · exact Or.inl ⟨1, 0, by norm_num, by norm_num [S_k1, neg_div]⟩
  · exact Or.inl ⟨0, 1, by norm_num, by norm_num [S_k1, neg_div]⟩

/-- Sine formula for every entry of `S_k2`. -/
theorem S_k2_eq_sine : S_k2 = sineS 2 := by
  refine eq_sineS_of_row0 2 S_k2 S_k2_row0_sin fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨0, 0, by norm_num, by norm_num [S_k2]⟩
  · exact Or.inl ⟨1, 0, by norm_num, by norm_num [S_k2]⟩
  · exact Or.inl ⟨2, 0, by norm_num, by norm_num [S_k2]⟩
  · exact Or.inl ⟨1, 0, by norm_num, by norm_num [S_k2]⟩
  · exact Or.inr ⟨1, by norm_num, by simp [S_k2]⟩
  · exact Or.inl ⟨1, 1, by norm_num, by norm_num [S_k2]⟩
  · exact Or.inl ⟨2, 0, by norm_num, by norm_num [S_k2]⟩
  · exact Or.inl ⟨1, 1, by norm_num, by norm_num [S_k2]⟩
  · exact Or.inl ⟨0, 2, by norm_num, by norm_num [S_k2]⟩

/-- Sine formula for every entry of `S_k3`. -/
theorem S_k3_eq_sine : S_k3 = sineS 3 := by
  refine eq_sineS_of_row0 3 S_k3 (fun b => by
    have h := S_k3_row0_sin b
    rw [h]; norm_num) fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨0, 0, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨1, 0, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨2, 0, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨3, 0, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨1, 0, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨3, 0, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨0, 1, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨2, 1, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨2, 0, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨0, 1, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨3, 1, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨1, 2, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨3, 0, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨2, 1, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨1, 2, by norm_num, by norm_num [S_k3, M_k3]⟩
  · exact Or.inl ⟨0, 3, by norm_num, by norm_num [S_k3, M_k3]⟩

/-- Sine formula for every entry of `S_k4`. -/
theorem S_k4_eq_sine : S_k4 = sineS 4 := by
  refine eq_sineS_of_row0 4 S_k4 (fun b => by
    have h := S_k4_row0_sin b
    rw [h]; norm_num) fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨0, 0, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨1, 0, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨2, 0, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨3, 0, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨4, 0, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨1, 0, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨3, 0, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inr ⟨1, by norm_num, by simp [S_k4, M_k4]⟩
  · exact Or.inl ⟨1, 1, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨3, 1, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨2, 0, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inr ⟨1, by norm_num, by simp [S_k4, M_k4]⟩
  · exact Or.inl ⟨2, 1, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inr ⟨2, by norm_num, by simp [S_k4, M_k4]⟩
  · exact Or.inl ⟨2, 2, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨3, 0, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨1, 1, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inr ⟨2, by norm_num, by simp [S_k4, M_k4]⟩
  · exact Or.inl ⟨3, 2, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨1, 3, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨4, 0, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨3, 1, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨2, 2, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨1, 3, by norm_num, by norm_num [S_k4, M_k4]⟩
  · exact Or.inl ⟨0, 4, by norm_num, by norm_num [S_k4, M_k4]⟩

/-- Sine formula for every entry of `S_k5`. -/
theorem S_k5_eq_sine : S_k5 = sineS 5 := by
  refine eq_sineS_of_row0 5 S_k5 (fun b => by
    have h := S_k5_row0_sin b
    rw [h]; norm_num) fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨0, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨1, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨2, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨3, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨4, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨5, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨1, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨3, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨5, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨0, 1, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨2, 1, by norm_num, by norm_num [S_k5, M_k5]; ring⟩
  · exact Or.inl ⟨4, 1, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨2, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨5, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨1, 1, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨4, 1, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨0, 2, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨3, 2, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨3, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨0, 1, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨4, 1, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨1, 2, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨5, 2, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨2, 3, by norm_num, by norm_num [S_k5, M_k5]; ring⟩
  · exact Or.inl ⟨4, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨2, 1, by norm_num, by norm_num [S_k5, M_k5]; ring⟩
  · exact Or.inl ⟨0, 2, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨5, 2, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨3, 3, by norm_num, by norm_num [S_k5, M_k5]; ring⟩
  · exact Or.inl ⟨1, 4, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨5, 0, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨4, 1, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨3, 2, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨2, 3, by norm_num, by norm_num [S_k5, M_k5]; ring⟩
  · exact Or.inl ⟨1, 4, by norm_num, by norm_num [S_k5, M_k5]⟩
  · exact Or.inl ⟨0, 5, by norm_num, by norm_num [S_k5, M_k5]⟩

/-- Full Verlinde table at `k = 1`, matched to `su2kFusion 1`. -/
theorem verlinde_k1_full (i j m : Fin 2) :
    ∑ l : Fin 2, S_k1 i l * S_k1 j l * S_k1 m l / S_k1 0 l = (su2kFusion 1 i j m : ℝ) := by
  rw [S_k1_eq_sine]; exact sineS_verlinde 1 i j m

/-- Full Verlinde table at `k = 2`, matched to `su2kFusion 2`. -/
theorem verlinde_k2_full (i j m : Fin 3) :
    ∑ l : Fin 3, S_k2 i l * S_k2 j l * S_k2 m l / S_k2 0 l = (su2kFusion 2 i j m : ℝ) := by
  rw [S_k2_eq_sine]; exact sineS_verlinde 2 i j m

/-- The entries stored in `su2k1_data` and `su2k2_data` are the same matrices. -/
theorem su2k1_data_S : su2k1_data.S = sineS 1 := by
  rw [← S_k1_eq_sine]; ext i j; fin_cases i <;> fin_cases j <;> simp [su2k1_data, S_k1, neg_div]

theorem su2k2_data_S : su2k2_data.S = sineS 2 := by
  rw [← S_k2_eq_sine]; rfl

end SKEFTHawking.SU2kConcrete
