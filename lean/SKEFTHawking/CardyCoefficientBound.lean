import Mathlib

/-!
# An upper bound from positivity and inversion

Let F(t) be a nonnegative power series at q = exp(-2πt), and J(t) = q⁻¹ F(t).
A coefficient of qⁿ in J is indexed by n+1 in F. Isolating that term at height 1/t
and using inversion bounds it in terms of F(t). At t = √n the exponent becomes 4π√n.

This is a one-sided estimate. Applying it to a particular modular function requires its
positive expansion, convergence and inversion. It gives neither a logarithmic correction
nor an identification with a physical entropy.
-/

noncomputable section

namespace SKEFTHawking.CardyCoefficientBound

open Real

/-- Power series on the imaginary axis after removal of the simple polar factor. -/
def series (b : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k : ℕ, b k * exp (-2 * π * t * k)

/-- Restoring the polar factor shifts the coefficient index by one. -/
def shifted (b : ℕ → ℝ) (t : ℝ) : ℝ := exp (2 * π * t) * series b t

variable {b : ℕ → ℝ}

/-- Nonnegative coefficients give a decreasing series on the positive half-line. -/
theorem series_antitone (hb : ∀ k, 0 ≤ b k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k : ℕ ↦ b k * exp (-2 * π * t * k))
    {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) : series b t ≤ series b s := by
  apply (hs t (hs0.trans_le hst)).tsum_le_tsum _ (hs s hs0)
  intro k
  apply mul_le_mul_of_nonneg_left _ (hb k)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg k)
  exact mul_le_mul_of_nonpos_left hst (by linarith [pi_pos])

/-- For any height t > 0, compare a single coefficient at 1/t with the whole series at t. -/
theorem coefficient_le_at_height (hb : ∀ k, 0 ≤ b k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k : ℕ ↦ b k * exp (-2 * π * t * k))
    (hinv : ∀ t : ℝ, 0 < t → shifted b t = shifted b (1 / t))
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    b (n + 1) ≤ series b t * exp (2 * π * (t + n / t)) := by
  have hi : b (n + 1) * exp (-2 * π * (1 / t) * ↑(n + 1)) ≤ series b (1 / t) :=
    (hs _ (one_div_pos.mpr ht)).le_tsum (n + 1)
      (fun k _ ↦ mul_nonneg (hb k) (exp_pos _).le)
  calc
    b (n + 1) =
        exp (2 * π * (1 / t)) * (b (n + 1) * exp (-2 * π * (1 / t) * ↑(n + 1))) *
          exp (2 * π * (n / t)) := by
      rw [← mul_assoc, mul_comm _ (b (n + 1)), mul_assoc (b (n + 1)),
        mul_assoc (b (n + 1)), ← exp_add, ← exp_add]
      push_cast
      rw [show 2 * π * (1 / t) + -2 * π * (1 / t) * (↑n + 1) + 2 * π * (n / t) = 0 by ring,
        exp_zero, mul_one]
    _ ≤ shifted b (1 / t) * exp (2 * π * (n / t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (exp_pos _).le) (exp_pos _).le
    _ = series b t * exp (2 * π * (t + n / t)) := by
      rw [← hinv t ht, shifted, mul_add, exp_add]
      ring

/-- The coefficient of qⁿ in the shifted series is at most F(1) exp(4π√n) for n ≥ 1. -/
theorem coefficient_bound (hb : ∀ k, 0 ≤ b k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k : ℕ ↦ b k * exp (-2 * π * t * k))
    (hinv : ∀ t : ℝ, 0 < t → shifted b t = shifted b (1 / t))
    (n : ℕ) (hn : 1 ≤ n) :
    b (n + 1) ≤ series b 1 * exp (4 * π * √(n : ℝ)) := by
  have h : 1 ≤ √(n : ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
  have ht : 0 < √(n : ℝ) := lt_of_lt_of_le zero_lt_one h
  refine (coefficient_le_at_height hb hs hinv n ht).trans ?_
  rw [Real.div_sqrt, show 2 * π * (√(n : ℝ) + √(n : ℝ)) = 4 * π * √(n : ℝ) by ring]
  exact mul_le_mul_of_nonneg_right (series_antitone hb hs zero_lt_one h) (exp_pos _).le

end SKEFTHawking.CardyCoefficientBound
