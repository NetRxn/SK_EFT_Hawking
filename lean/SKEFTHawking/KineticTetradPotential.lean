import Mathlib

/-!
# The uniform-field potential of a tetrad that multiplies a kinetic term

`ADWEffectivePotential` treats the tetrad magnitude `C` as a mass gap and finds a critical coupling.
This module treats the other case. A fixed kinetic term with coefficient `e₀` and a uniform
isotropic tetrad `C` give the fermion operator `(e₀ + C) σ·p`. With a sharp cutoff `Λ`, `N`
two-component species and the auxiliary-field term `C² / (2G)`, the potential is, up to a constant,

`V(C) = C² / (2G) - b log |e₀ + C|`, with `b = N Λ⁴ / (16 π²)`.

* `loop_sub_loop`: the logarithm and the factor `Λ⁴ / (16 π²)` follow from the momentum integral.
  The factor `-N` is the fermion determinant of `N` species and is an input.
* `potential_minimizer_lt`: for `e₀ > 0` the potential has one global minimum, at
  `C = (√(e₀² + 4 G b) - e₀) / 2`. There is a second, higher local minimum at negative `C`.
* `potential_minimizer_lt_of_pos`: for `e₀ = 0` this point is the only minimum with `C > 0`. The
  potential is then even, with a mirror minimum at `-C`.
* `minimizer_pos`, `minimizer_strictMonoOn`, `minimizer_contDiffOn`: this point is positive at
  every coupling `G > 0`, grows with `G` and is a smooth function of `G`.

For `e₀ ≥ 0` and a cutoff on `p` that does not depend on `C`, this potential therefore has no
critical coupling. A cutoff on `(e₀ + C) p`, or an added term in `C`, gives a different potential,
which is not treated here. The theorems hold for every `b > 0`, so another count of field
components changes only the values of `G` and `b`.

For `e₀ > 0` the point `C = 0` is not stationary (`deriv_potential_zero`), so there is no symmetric
state to leave. These are statements about the potential of a uniform isotropic field. They do not
include fluctuations or other shapes of the tetrad.
-/

noncomputable section

namespace SKEFTHawking.KineticTetradPotential

open Real Set intervalIntegral

/-- The radial form of `∫ d⁴p / (2π)⁴ log (e² p²)` over `|p| < Λ`. -/
def loop (Λ e : ℝ) : ℝ := (1 / (8 * π ^ 2)) * ∫ p in (0 : ℝ)..Λ, p ^ 3 * log ((e * p) ^ 2)

/-- The momentum integral depends on the coefficient `e` only through a logarithm. -/
theorem loop_sub_loop {Λ e : ℝ} (he : e ≠ 0) :
    loop Λ e - loop Λ 1 = Λ ^ 4 / (16 * π ^ 2) * log |e| := by
  have hcont : Continuous fun p : ℝ => p ^ 3 * log ((1 * p) ^ 2) := by
    have h : (fun p : ℝ => p ^ 3 * log ((1 * p) ^ 2)) = fun p => 2 * p ^ 2 * (p * log p) := by
      funext p
      rw [one_mul, log_pow]
      push_cast
      ring
    rw [h]
    exact (continuous_const.mul (continuous_pow 2)).mul continuous_mul_log
  have h1 : ∀ p : ℝ, p ^ 3 * log ((e * p) ^ 2)
      = p ^ 3 * log ((1 * p) ^ 2) + p ^ 3 * (2 * log e) := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rw [mul_pow, log_mul (pow_ne_zero 2 he) (pow_ne_zero 2 hp), log_pow, one_mul]
      push_cast
      ring
  unfold loop
  rw [← mul_sub, integral_congr (fun p _ => h1 p),
    integral_add (hcont.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun p : ℝ => p ^ 3 * (2 * log e)).intervalIntegrable _ _),
    add_sub_cancel_left, integral_mul_const, integral_pow, log_abs]
  field_simp
  ring

/-- The potential for the tetrad magnitude `C`. `Real.log` is the logarithm of the absolute
value. -/
def potential (G b e₀ C : ℝ) : ℝ := C ^ 2 / (2 * G) - b * log (e₀ + C)

/-- The position of the minimum. -/
def minimizer (b e₀ G : ℝ) : ℝ := (√(e₀ ^ 2 + 4 * G * b) - e₀) / 2

variable {G b e₀ : ℝ}

/-- The point `minimizer` is positive for every coupling. For `e₀ < 0` it is the minimum only on the
side `e₀ + C > 0`. -/
theorem minimizer_pos (hG : 0 < G) (hb : 0 < b) : 0 < minimizer b e₀ G := by
  have h : e₀ < √(e₀ ^ 2 + 4 * G * b) :=
    lt_of_le_of_lt (le_abs_self e₀) (by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hG hb]))
  unfold minimizer
  linarith

/-- The stationarity condition. -/
theorem minimizer_mul (hG : 0 < G) (hb : 0 < b) :
    minimizer b e₀ G * (e₀ + minimizer b e₀ G) = G * b := by
  have h : √(e₀ ^ 2 + 4 * G * b) ^ 2 = e₀ ^ 2 + 4 * G * b :=
    sq_sqrt (by nlinarith [mul_pos hG hb, sq_nonneg e₀])
  unfold minimizer
  nlinarith

/-- **On the side of positive total coefficient the potential has one strict minimum.** -/
theorem potential_minimizer_lt_of_pos (hG : 0 < G) (hb : 0 < b) {C : ℝ} (hx : 0 < e₀ + C)
    (hC : C ≠ minimizer b e₀ G) :
    potential G b e₀ (minimizer b e₀ G) < potential G b e₀ C := by
  set D := minimizer b e₀ G with hD
  have hD0 : 0 < D := minimizer_pos hG hb
  have hm : D * (e₀ + D) = G * b := minimizer_mul hG hb
  have hy : 0 < e₀ + D := by
    by_contra h
    nlinarith [mul_pos hG hb]
  have hlog : log (e₀ + C) - log (e₀ + D) ≤ (C - D) / (e₀ + D) := by
    rw [← log_div hx.ne' hy.ne']
    refine (log_le_sub_one_of_pos (div_pos hx hy)).trans (le_of_eq ?_)
    field_simp
    ring
  have hb' : b * ((C - D) / (e₀ + D)) = D * (C - D) / G := by
    rw [mul_div_assoc', div_eq_div_iff hy.ne' hG.ne']
    linear_combination -(C - D) * hm
  have h1 := mul_le_mul_of_nonneg_left hlog hb.le
  rw [hb'] at h1
  have h2 : 0 < (C - D) ^ 2 / (2 * G) :=
    div_pos (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hC)) 2 |>.trans_eq (sq_abs _)) (by linarith)
  have h3 : C ^ 2 / (2 * G) - D ^ 2 / (2 * G) - D * (C - D) / G = (C - D) ^ 2 / (2 * G) := by
    field_simp
    ring
  unfold potential
  linarith

/-- **With a fixed kinetic term the minimum is global.** The values with `e₀ + C < 0` lie above
it. -/
theorem potential_minimizer_lt (hG : 0 < G) (hb : 0 < b) (he : 0 < e₀) {C : ℝ}
    (hx : e₀ + C ≠ 0) (hC : C ≠ minimizer b e₀ G) :
    potential G b e₀ (minimizer b e₀ G) < potential G b e₀ C := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  swap
  · exact potential_minimizer_lt_of_pos hG hb hpos hC
  set D := minimizer b e₀ G with hD
  have hD0 : 0 < D := minimizer_pos hG hb
  have hm : D * (e₀ + D) = G * b := minimizer_mul hG hb
  have hy : 0 < e₀ + D := by linarith
  have hlog : log (e₀ + C) - log (e₀ + D) ≤ (-(e₀ + C) - (e₀ + D)) / (e₀ + D) := by
    rw [← log_neg_eq_log (e₀ + C), ← log_div (by linarith) hy.ne']
    refine (log_le_sub_one_of_pos (div_pos (by linarith) hy)).trans (le_of_eq ?_)
    field_simp
  have hb' : b * ((-(e₀ + C) - (e₀ + D)) / (e₀ + D)) = D * (-(e₀ + C) - (e₀ + D)) / G := by
    rw [mul_div_assoc', div_eq_div_iff hy.ne' hG.ne']
    linear_combination -(-(e₀ + C) - (e₀ + D)) * hm
  have h1 := mul_le_mul_of_nonneg_left hlog hb.le
  rw [hb'] at h1
  have h2 : 0 < ((C + D) ^ 2 + 4 * D * e₀) / (2 * G) :=
    div_pos (by nlinarith [mul_pos hD0 he, sq_nonneg (C + D)]) (by linarith)
  have h3 : C ^ 2 / (2 * G) - D ^ 2 / (2 * G) - D * (-(e₀ + C) - (e₀ + D)) / G
      = ((C + D) ^ 2 + 4 * D * e₀) / (2 * G) := by
    field_simp
    ring
  unfold potential
  linarith

/-- The minimum grows with the coupling. -/
theorem minimizer_strictMonoOn (hb : 0 < b) : StrictMonoOn (minimizer b e₀) (Ioi 0) := by
  intro G hG G' _ hGG'
  have hG : 0 < G := hG
  have h := sqrt_lt_sqrt (x := e₀ ^ 2 + 4 * G * b) (y := e₀ ^ 2 + 4 * G' * b)
    (by nlinarith [mul_pos hG hb, sq_nonneg e₀]) (by nlinarith)
  unfold minimizer
  linarith

/-- **The minimum is a smooth function of the coupling at every `G > 0`.** -/
theorem minimizer_contDiffOn (hb : 0 < b) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (minimizer b e₀) (Ioi 0) := by
  intro G hG
  have hG : 0 < G := hG
  have h : e₀ ^ 2 + 4 * G * b ≠ 0 := by nlinarith [mul_pos hG hb, sq_nonneg e₀]
  unfold minimizer
  exact ((((contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_id).mul
    contDiffAt_const)).sqrt h).sub contDiffAt_const).div_const 2).contDiffWithinAt

/-- Without the fixed kinetic term the minimum is at `C² = G b`, for every coupling. -/
theorem minimizer_sq_of_zero (hG : 0 < G) (hb : 0 < b) : minimizer b 0 G ^ 2 = G * b := by
  have h := minimizer_mul (e₀ := 0) hG hb
  rw [zero_add] at h
  rw [sq, h]

/-- With a fixed kinetic term the potential has a slope at `C = 0`, so `C = 0` is not stationary. -/
theorem deriv_potential_zero (he : 0 < e₀) : deriv (potential G b e₀) 0 = -(b / e₀) := by
  have h1 : HasDerivAt (fun C : ℝ => log (e₀ + C)) (1 / (e₀ + 0)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add e₀).log (by simpa using he.ne')
  have h2 : HasDerivAt (fun C : ℝ => C ^ 2 / (2 * G)) (((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) / (2 * G))
      0 := ((hasDerivAt_id (0 : ℝ)).pow 2).div_const _
  have h3 := h2.sub (h1.const_mul b)
  have h4 : potential G b e₀ = fun C : ℝ => C ^ 2 / (2 * G) - b * log (e₀ + C) := rfl
  rw [h4]
  refine (HasDerivAt.deriv h3).trans ?_
  simp [div_eq_mul_inv]

end SKEFTHawking.KineticTetradPotential
