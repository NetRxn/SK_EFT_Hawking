import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Rational trigonometric enclosures for the Haldane chart

For a rational coefficient `q ∈ [-1, 1]`, degree-24 Maclaurin polynomials evaluated
at a rational approximation to `q * π` give sine and cosine enclosures. The error
budget includes the degree-24 Lagrange remainder, the use of a rational midpoint
for π, and a further rational approximation of at most `10⁻¹²`.
-/

namespace SKEFTHawking.TopologicalBand

open Set

/-- Midpoint of the two rational π bounds with 20 decimal places. -/
def haldanePiMidpoint : ℚ := (314159265358979323846 + 314159265358979323847) / (2 * 10 ^ 20)

private theorem abs_pi_sub_haldanePiMidpoint :
    |Real.pi - (haldanePiMidpoint : ℝ)| ≤ 1 / (2 * 10 ^ 20) := by
  have hmid : (haldanePiMidpoint : ℝ) = 3.141592653589793238465 := by
    norm_num [haldanePiMidpoint]
  rw [hmid, abs_le]
  constructor <;> linarith only [Real.pi_gt_d20, Real.pi_lt_d20]

private def sinCoefficient (k : ℕ) : ℚ := if k % 2 = 0 then 0 else (-1) ^ (k / 2)
private def cosCoefficient (k : ℕ) : ℚ := if k % 2 = 0 then (-1) ^ (k / 2) else 0

private theorem cast_sinCoefficient (k : ℕ) :
    (sinCoefficient k : ℝ) = iteratedDeriv k Real.sin 0 := by
  by_cases hk : k % 2 = 0
  · rw [sinCoefficient, if_pos hk]
    conv_rhs => rw [show k = 2 * (k / 2) by omega]
    simp [Real.iteratedDeriv_even_sin, Pi.mul_apply]
  · rw [sinCoefficient, if_neg hk]
    conv_rhs => rw [show k = 2 * (k / 2) + 1 by omega]
    simp [Pi.mul_apply, Pi.pow_apply]

private theorem cast_cosCoefficient (k : ℕ) :
    (cosCoefficient k : ℝ) = iteratedDeriv k Real.cos 0 := by
  by_cases hk : k % 2 = 0
  · rw [cosCoefficient, if_pos hk]
    conv_rhs => rw [show k = 2 * (k / 2) by omega]
    simp [Real.iteratedDeriv_even_cos, Pi.mul_apply, Pi.pow_apply]
  · rw [cosCoefficient, if_neg hk]
    conv_rhs => rw [show k = 2 * (k / 2) + 1 by omega]
    simp [Pi.mul_apply]

private def ratMaclaurin24 (coeff : ℕ → ℚ) (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range 25, (k.factorial : ℚ)⁻¹ * x ^ k * coeff k

/-- The rational sine polynomial at the midpoint approximation of `qπ`. -/
def haldaneSinPiApprox (q : ℚ) : ℚ := ratMaclaurin24 sinCoefficient (q * haldanePiMidpoint)

/-- The rational cosine polynomial at the midpoint approximation of `qπ`. -/
def haldaneCosPiApprox (q : ℚ) : ℚ := ratMaclaurin24 cosCoefficient (q * haldanePiMidpoint)

private theorem taylorWithinEval_zeroCenter_eq_sum {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {x : ℝ} (hx : 0 ≠ x) (n : ℕ) :
    taylorWithinEval f n (uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * x ^ k * iteratedDeriv k f 0 := by
  have hu : UniqueDiffOn ℝ (uIcc 0 x) := uniqueDiffOn_Icc (by grind)
  induction n with
  | zero => simp [taylor_within_zero_eval]
  | succ n ih =>
    rw [taylorWithinEval_succ, ih,
      iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le le_top) left_mem_uIcc]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, sub_zero, smul_eq_mul]

private theorem abs_sub_ratMaclaurin24_le {f : ℝ → ℝ} {coeff : ℕ → ℚ}
    (hf : ContDiff ℝ ⊤ f) (hcoeff : ∀ k, (coeff k : ℝ) = iteratedDeriv k f 0)
    (hderiv : ∀ y, |iteratedDeriv 25 f y| ≤ 1) (x : ℚ) :
    |f (x : ℝ) - (ratMaclaurin24 coeff x : ℝ)| ≤ |(x : ℝ)| ^ 25 / (↑(Nat.factorial 25) : ℝ) := by
  by_cases hx : (x : ℝ) = 0
  · have hxq : x = 0 := by exact_mod_cast hx
    subst x
    rw [ratMaclaurin24, Finset.sum_eq_single 0]
    · simp [hcoeff]
    · intro k _ hk
      simp [zero_pow hk]
    · simp
  · obtain ⟨y, _, hLag⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 24)
        (x₀ := 0) (x := (x : ℝ)) (Ne.symm hx) ((hf.of_le le_top).contDiffOn)
    have hTaylor :
        (ratMaclaurin24 coeff x : ℝ) = taylorWithinEval f 24 (uIcc 0 (x : ℝ)) 0 (x : ℝ) := by
      rw [taylorWithinEval_zeroCenter_eq_sum hf (Ne.symm hx), ratMaclaurin24]
      push_cast
      simp only [hcoeff]
    rw [hTaylor, hLag]
    have hden : 0 ≤ (↑(Nat.factorial 25) : ℝ) := by positivity
    simp only [sub_zero, abs_div, abs_mul, abs_pow, abs_of_nonneg hden]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) (hderiv y)) hden

private theorem abs_trig_sub_rounded_ratMaclaurin24_at_pi_le {f : ℝ → ℝ} {coeff : ℕ → ℚ}
    (hf : ContDiff ℝ ⊤ f) (hcoeff : ∀ k, (coeff k : ℝ) = iteratedDeriv k f 0)
    (hderiv : ∀ y, |iteratedDeriv 25 f y| ≤ 1) (hLipschitz : ∀ x y, |f x - f y| ≤ |x - y|)
    {q out : ℚ} (hq : |q| ≤ 1)
    (hround : |ratMaclaurin24 coeff (q * haldanePiMidpoint) - out| ≤ 1 / 10 ^ 12) :
    |f ((q : ℝ) * Real.pi) - (out : ℝ)| ≤ 1 / 10 ^ 9 := by
  have hqReal : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have hpiMidNonneg : 0 ≤ (haldanePiMidpoint : ℝ) := by norm_num [haldanePiMidpoint]
  have hpiMidLe : (haldanePiMidpoint : ℝ) ≤ 4 := by norm_num [haldanePiMidpoint]
  have hArg : |((q * haldanePiMidpoint : ℚ) : ℝ)| ≤ 4 := by
    rw [Rat.cast_mul, abs_mul, abs_of_nonneg hpiMidNonneg]
    exact (mul_le_of_le_one_left hpiMidNonneg hqReal).trans hpiMidLe
  have hShift : |f ((q : ℝ) * Real.pi) - f ((q * haldanePiMidpoint : ℚ) : ℝ)| ≤
      1 / (2 * 10 ^ 20) := by
    calc
      _ ≤ |(q : ℝ) * Real.pi - ((q * haldanePiMidpoint : ℚ) : ℝ)| := hLipschitz _ _
      _ = |(q : ℝ)| * |Real.pi - (haldanePiMidpoint : ℝ)| := by rw [Rat.cast_mul, ← mul_sub, abs_mul]
      _ ≤ _ := (mul_le_of_le_one_left (abs_nonneg _) hqReal).trans abs_pi_sub_haldanePiMidpoint
  have hSeries : |f ((q * haldanePiMidpoint : ℚ) : ℝ) -
      (ratMaclaurin24 coeff (q * haldanePiMidpoint) : ℝ)| ≤ 4 ^ 25 / (↑(Nat.factorial 25) : ℝ) :=
    (abs_sub_ratMaclaurin24_le hf hcoeff hderiv _).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hArg _) (by positivity))
  have hroundReal : |(ratMaclaurin24 coeff (q * haldanePiMidpoint) : ℝ) - (out : ℝ)| ≤
      1 / 10 ^ 12 := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hround
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
      Rat.cast_ofNat] using hcast
  exact (abs_sub_le _ _ _).trans
    ((add_le_add ((abs_sub_le _ _ _).trans (add_le_add hShift hSeries)) hroundReal).trans
      (by norm_num [Nat.factorial_succ]))

/-- With `|q| ≤ 1`, rounding the rational sine polynomial within `10⁻¹²` stays
within `10⁻⁹` of `sin(qπ)`. -/
theorem abs_sin_sub_haldaneSinPiApprox_le {q out : ℚ} (hq : |q| ≤ 1)
    (hround : |haldaneSinPiApprox q - out| ≤ 1 / 10 ^ 12) :
    |Real.sin ((q : ℝ) * Real.pi) - (out : ℝ)| ≤ 1 / 10 ^ 9 :=
  abs_trig_sub_rounded_ratMaclaurin24_at_pi_le Real.contDiff_sin cast_sinCoefficient
    (Real.abs_iteratedDeriv_sin_le_one 25) Real.abs_sin_sub_sin_le hq hround

/-- With `|q| ≤ 1`, rounding the rational cosine polynomial within `10⁻¹²` stays
within `10⁻⁹` of `cos(qπ)`. -/
theorem abs_cos_sub_haldaneCosPiApprox_le {q out : ℚ} (hq : |q| ≤ 1)
    (hround : |haldaneCosPiApprox q - out| ≤ 1 / 10 ^ 12) :
    |Real.cos ((q : ℝ) * Real.pi) - (out : ℝ)| ≤ 1 / 10 ^ 9 :=
  abs_trig_sub_rounded_ratMaclaurin24_at_pi_le Real.contDiff_cos cast_cosCoefficient
    (Real.abs_iteratedDeriv_cos_le_one 25) Real.abs_cos_sub_cos_le hq hround

-- These nonzero chart angles exercise the signed polynomial terms and rounding allowance.
example : |haldaneSinPiApprox (1 / 2) - 1| ≤ 1 / 10 ^ 12 := by
  decide +kernel

example : |haldaneCosPiApprox (-1) - (-1)| ≤ 1 / 10 ^ 12 := by
  decide +kernel

end SKEFTHawking.TopologicalBand
