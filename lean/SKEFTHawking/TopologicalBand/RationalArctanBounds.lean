import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Directed rational arctangent bounds

The alternating polynomial and its integral remainder give one-sided bounds.
Oddness, inversion and addition around `π / 4` reduce a rational input before
evaluating the polynomial. For a complex number in the right half-plane the
arctangent enclosure applies to its principal argument.
-/

namespace SKEFTHawking.TopologicalBand

open Finset

/-- The twelve-term alternating arctangent polynomial over an executable rational field. -/
def arctanPolynomial {R : Type*} [Field R] (x : R) : R :=
  ∑ k ∈ range 12, (-1 : R) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : R)

private theorem hasDerivAt_arctanPolynomial (x : ℝ) :
    HasDerivAt arctanPolynomial (∑ k ∈ range 12, (-x ^ 2) ^ k) x := by
  apply HasDerivAt.fun_sum
  intro k _
  have hk : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hd := ((((hasDerivAt_id' x).pow (2 * k + 1)).const_mul ((-1 : ℝ) ^ k)).div_const
    ((2 * k + 1 : ℕ) : ℝ))
  refine hd.congr_deriv ?_
  rw [show -(x ^ 2) = (-1 : ℝ) * x ^ 2 by ring, mul_pow]
  simp only [Nat.add_sub_cancel, pow_mul, mul_one]
  field_simp [hk.ne']

private theorem hasDerivAt_arctan_remainder (x : ℝ) :
    HasDerivAt (fun z => Real.arctan z - arctanPolynomial z) (x ^ 24 / (1 + x ^ 2)) x := by
  refine ((Real.hasDerivAt_arctan x).sub (hasDerivAt_arctanPolynomial x)).congr_deriv ?_
  have hn : 0 < 1 + x ^ 2 := by positivity
  have hg := geom_sum_mul_neg (-x ^ 2) 12
  have hg' : (∑ k ∈ range 12, (-x ^ 2) ^ k) * (1 + x ^ 2) = 1 - x ^ 24 := by
    rw [show 1 + x ^ 2 = 1 - (-x ^ 2) by ring]
    simpa only [Even.neg_pow (by decide : Even 12), ← pow_mul] using hg
  field_simp [hn.ne']
  linarith only [hg']

/-- Directed polynomial bounds for a nonnegative argument. Range reduction can
keep `x ≤ 1/2` for small rational errors. -/
theorem arctanPolynomial_bounds {x : ℝ} (hx : 0 ≤ x) :
    arctanPolynomial x ≤ Real.arctan x ∧
      Real.arctan x ≤ arctanPolynomial x + x ^ 25 / 25 := by
  let f := fun y : ℝ => y ^ 24 / (1 + y ^ 2)
  have hf : Continuous f := by
    exact (continuous_id.pow 24).div (continuous_const.add (continuous_id.pow 2))
      (fun y => ne_of_gt (show 0 < 1 + y ^ 2 by positivity))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => Real.arctan y - arctanPolynomial y)
    (fun y _ => hasDerivAt_arctan_remainder y) (hf.intervalIntegrable 0 x)
  have h0 : arctanPolynomial (0 : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [zero_pow (show 2 * k + 1 ≠ 0 by omega)]
  rw [Real.arctan_zero, h0, sub_self, sub_zero] at hi
  have hlo : 0 ≤ ∫ y in (0 : ℝ)..x, f y :=
    intervalIntegral.integral_nonneg_of_forall hx (fun y => by dsimp [f]; positivity)
  have hhi : (∫ y in (0 : ℝ)..x, f y) ≤ ∫ y in (0 : ℝ)..x, y ^ 24 :=
    intervalIntegral.integral_mono_on hx (hf.intervalIntegrable 0 x)
      ((continuous_id.pow 24).intervalIntegrable 0 x)
      (fun y _ => div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg y)))
  rw [integral_pow] at hhi
  norm_num at hhi
  change 0 ≤ ∫ y in (0 : ℝ)..x, y ^ 24 / (1 + y ^ 2) at hlo
  change (∫ y in (0 : ℝ)..x, y ^ 24 / (1 + y ^ 2)) ≤ x ^ 25 / 25 at hhi
  constructor <;> linarith only [hi, hlo, hhi]

private def atanSmallBounds (q : ℚ) : ℚ × ℚ :=
  let p := arctanPolynomial |q|
  let e := |q| ^ 25 / 25
  if q < 0 then (-(p + e), -p) else (p, p + e)

private theorem cast_arctanPolynomial (q : ℚ) :
    ((arctanPolynomial q : ℚ) : ℝ) = arctanPolynomial (q : ℝ) := by
  simp [arctanPolynomial, Rat.cast_sum]

private theorem atanSmallBounds_sound (q : ℚ) :
    ((atanSmallBounds q).1 : ℝ) ≤ Real.arctan q ∧
      Real.arctan q ≤ ((atanSmallBounds q).2 : ℝ) := by
  have h := arctanPolynomial_bounds (abs_nonneg (q : ℝ))
  unfold atanSmallBounds
  split
  · rename_i hneg
    push_cast [cast_arctanPolynomial]
    have hq : (q : ℝ) < 0 := by exact_mod_cast hneg
    rw [abs_of_neg hq, Real.arctan_neg] at h
    rw [abs_of_neg hq]
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  · rename_i hnonneg
    push_cast [cast_arctanPolynomial]
    simpa [abs_of_nonneg (show (0 : ℝ) ≤ (q : ℝ) by exact_mod_cast (le_of_not_gt hnonneg))]
      using h

private def piLo : ℚ := 314159265358979323846 / 10 ^ 20
private def piHi : ℚ := 314159265358979323847 / 10 ^ 20

private theorem piLo_le : (piLo : ℝ) ≤ Real.pi := by
  have h : (piLo : ℝ) = 3.14159265358979323846 := by norm_num [piLo]
  rw [h]
  exact Real.pi_gt_d20.le

private theorem le_piHi : Real.pi ≤ (piHi : ℝ) := by
  have h : (piHi : ℝ) = 3.14159265358979323847 := by norm_num [piHi]
  rw [h]
  exact Real.pi_lt_d20.le

private theorem arctan_near_one {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x = Real.pi / 4 + Real.arctan ((x - 1) / (x + 1)) := by
  have hden : 0 < x + 1 := by positivity
  have hsmall : 1 * ((x - 1) / (x + 1)) < 1 := by
    rw [one_mul, div_lt_one hden]
    linarith
  have h := Real.arctan_add hsmall
  rw [Real.arctan_one] at h
  have hreduce : (1 + (x - 1) / (x + 1)) / (1 - 1 * ((x - 1) / (x + 1))) = x := by
    field_simp [hden.ne']
    ring
  rw [hreduce] at h
  exact h.symm

private def atanNonnegativeBounds (q : ℚ) : ℚ × ℚ :=
  if 2 < q then
    let p := atanSmallBounds q⁻¹
    (piLo / 2 - p.2, piHi / 2 - p.1)
  else if 1 / 2 < q then
    let p := atanSmallBounds ((q - 1) / (q + 1))
    (piLo / 4 + p.1, piHi / 4 + p.2)
  else atanSmallBounds q

private theorem atanNonnegativeBounds_sound {q : ℚ} (hq : 0 ≤ q) :
    ((atanNonnegativeBounds q).1 : ℝ) ≤ Real.arctan q ∧
      Real.arctan q ≤ ((atanNonnegativeBounds q).2 : ℝ) := by
  unfold atanNonnegativeBounds
  split
  · rename_i hgt
    have hpos : 0 < (q : ℝ) := by exact_mod_cast (lt_trans (by norm_num : (0 : ℚ) < 2) hgt)
    have h := atanSmallBounds_sound q⁻¹
    push_cast at h ⊢
    rw [Real.arctan_inv_of_pos hpos] at h
    exact ⟨by linarith only [h.2, piLo_le], by linarith only [h.1, le_piHi]⟩
  · split
    · have h := atanSmallBounds_sound ((q - 1) / (q + 1))
      push_cast at h ⊢
      rw [arctan_near_one (by exact_mod_cast hq : 0 ≤ (q : ℝ))]
      exact ⟨by linarith only [h.1, piLo_le], by linarith only [h.2, le_piHi]⟩
    · exact atanSmallBounds_sound q

/-- Directed rational arctangent enclosures using oddness, inversion,
and the addition formula around `π/4`. -/
def checkedArctanBounds (q : ℚ) : ℚ × ℚ :=
  if 0 ≤ q then atanNonnegativeBounds q else
    let p := atanNonnegativeBounds (-q)
    (-p.2, -p.1)

theorem checkedArctanBounds_sound (q : ℚ) :
    ((checkedArctanBounds q).1 : ℝ) ≤ Real.arctan q ∧
      Real.arctan q ≤ ((checkedArctanBounds q).2 : ℝ) := by
  unfold checkedArctanBounds
  split
  · rename_i hq
    exact atanNonnegativeBounds_sound hq
  · rename_i hq
    have h := atanNonnegativeBounds_sound (q := -q) (by linarith [lt_of_not_ge hq])
    push_cast at h ⊢
    rw [Real.arctan_neg] at h
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩

/-- Inside the right half plane the principal argument is the arctangent
of the imaginary-to-real ratio. -/
theorem arg_eq_arctan_of_positive_real {z : ℂ} (hr : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  rw [Complex.arg_of_re_nonneg hr.le, Real.arctan_eq_arcsin]
  have hs : 1 + (z.im / z.re) ^ 2 = Complex.normSq z / z.re ^ 2 := by
    rw [Complex.normSq_apply]
    field_simp [hr.ne']
  rw [hs, Real.sqrt_div (Complex.normSq_nonneg z), Real.sqrt_sq hr.le, ← Complex.norm_def]
  congr 1
  field_simp [hr.ne']

end SKEFTHawking.TopologicalBand
