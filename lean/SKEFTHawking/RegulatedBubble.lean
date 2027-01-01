import SKEFTHawking.VestigialSusceptibility
import Mathlib

/-!
# The scalar bubble at zero momentum with a sharp cutoff

The integral is the Euclidean loop of two scalar propagators at zero external momentum, in four
dimensions, over the ball `|p| < Λ`:

`Π(r, Λ) = ∫_{|p| < Λ} d⁴p / (2π)⁴ · 1 / (p² + r)²`,

with the mass parameter `r > 0` (units of momentum squared) as the infrared scale. There is no
multiplicity, numerator or subtraction. `Π` is dimensionless.

* `setIntegral_ball_norm`: the angular factor in four dimensions, `2π²`.
* `regulatedBubble_eq`: `Π = (1 / 16π²) (log (1 + Λ²/r) - Λ² / (Λ² + r))`.
* `regulatedBubble_sub_bubble_integral`, `regulatedBubble_remainder`: the exact difference from the
  logarithm `bubble_integral` of `VestigialSusceptibility`, and its bounds. With `x = r / Λ²` it
  lies strictly between `(1 / 8π²) x / (1 + x)` and `(1 / 8π²) x`.
* `regulatedBubble_pos`, `bubble_integral_at_cutoff`: `Π` is positive for all `r, Λ > 0`. The
  logarithm is not: at `r = Λ²` it is `-1 / 16π²`. It approximates `Π` for `r ≪ Λ²` only.
* `hasDerivAt_regulatedBubble`, `regulatedBubble_strictAntiOn`, `regulatedBubble_strictMonoOn`:
  the derivative in `r`, and monotonicity in `r` and in `Λ`.
* `existsUnique_regulated_zero`, `regulated_zero_eq`, `regulated_zero_bounds`:
  `1 / u - c Π(r, Λ)` has exactly one positive zero, its exact ratio to the zero
  `vestigial_r_e_star` of the logarithmic form, and simple bounds on the ratio.

The integral is textbook material. The derivation follows `L1_REGULATED_SCALAR_BUBBLE.md` in
`docs/audits/2026-10-17-publication-substance-construction/`. Nothing here derives the propagator,
the cutoff or the couplings `u` and `c` from a microscopic model. Nonzero external momentum and
unequal masses of the two propagators are not covered. Nothing is said about a full loop
calculation, a metric channel, Newton's constant or the speed of gravitational waves.
-/

noncomputable section

namespace SKEFTHawking.RegulatedBubble

open MeasureTheory Set Filter Topology Real

/-- The scalar bubble at zero external momentum with a sharp cutoff,
`∫_{|p| < Λ} d⁴p / (2π)⁴ · 1 / (p² + r)²`. -/
def regulatedBubble (r Λ : ℝ) : ℝ :=
  ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) Λ, 1 / (2 * π) ^ 4 * (1 / (‖p‖ ^ 2 + r) ^ 2)

/-! ### The radial integral -/

/-- **Spherical coordinates in four dimensions**: the integral of a function of `|p|` over the ball
of radius `Λ` is `2π² ∫₀^Λ y³ f(y) dy`. -/
theorem setIntegral_ball_norm (f : ℝ → ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) Λ, f ‖p‖ =
      2 * π ^ 2 * ∫ y in (0 : ℝ)..Λ, y ^ 3 * f y := by
  have h1 : ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) Λ, f ‖p‖ =
      ∫ p : EuclideanSpace ℝ (Fin 4), (Iio Λ).indicator f ‖p‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    by_cases hp : ‖p‖ < Λ
    · simp only [indicator, mem_ball_zero_iff, mem_Iio, hp, ite_true]
    · simp only [indicator, mem_ball_zero_iff, mem_Iio, hp, ite_false]
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1) =
      π ^ 2 / 2 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
    have : (0 : ℝ) ≤ π ^ 2 / 2 := by positivity
    simpa [Nat.factorial] using this
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) - 1) •
      (Iio Λ).indicator f y = ∫ y in (0 : ℝ)..Λ, y ^ 3 * f y := by
    have h3 : ∀ y : ℝ, y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) - 1) •
        (Iio Λ).indicator f y = (Iio Λ).indicator (fun y => y ^ 3 * f y) y := by
      intro y
      rw [finrank_euclideanSpace_fin, smul_eq_mul, indicator, indicator]
      split_ifs <;> simp
    simp_rw [h3]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hΛ]
  rw [h1, integral_fun_norm_addHaar, h2, hball, finrank_euclideanSpace_fin, smul_eq_mul,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The radial form**: `Π(r, Λ) = (1 / 8π²) ∫₀^Λ p³ / (p² + r)² dp`. -/
theorem regulatedBubble_eq_radial (r : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    regulatedBubble r Λ = 1 / (8 * π ^ 2) * ∫ p in (0 : ℝ)..Λ, p ^ 3 / (p ^ 2 + r) ^ 2 := by
  have hpi := pi_pos
  rw [regulatedBubble, integral_const_mul,
    setIntegral_ball_norm (fun y => 1 / (y ^ 2 + r) ^ 2) hΛ, ← mul_assoc]
  congr 1
  · field_simp
    norm_num
  · refine intervalIntegral.integral_congr fun p _ => ?_
    simp only [mul_one_div]

/-- **Exact value of the bubble** for every `r > 0` and `Λ ≥ 0`:
`Π(r, Λ) = (1 / 16π²) (log (1 + Λ²/r) - Λ² / (Λ² + r))`. -/
theorem regulatedBubble_eq {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 ≤ Λ) :
    regulatedBubble r Λ =
      1 / (16 * π ^ 2) * (log (1 + Λ ^ 2 / r) - Λ ^ 2 / (Λ ^ 2 + r)) := by
  have hpi := pi_pos
  have hd : ∀ p ∈ uIcc 0 Λ, HasDerivAt
      (fun p : ℝ => (log (p ^ 2 + r) + r / (p ^ 2 + r)) / 2) (p ^ 3 / (p ^ 2 + r) ^ 2) p := by
    intro p _
    have h0 : p ^ 2 + r ≠ 0 := by positivity
    have h1 : HasDerivAt (fun p : ℝ => p ^ 2 + r) (2 * p) p := by
      simpa using (hasDerivAt_pow 2 p).add_const r
    refine ((h1.log h0).add ((hasDerivAt_const p r).div h1 h0)).div_const 2 |>.congr_deriv ?_
    field_simp
    ring
  have hc : Continuous fun p : ℝ => p ^ 3 / (p ^ 2 + r) ^ 2 :=
    (by fun_prop : Continuous fun p : ℝ => p ^ 3).div (by fun_prop) fun p => by positivity
  rw [regulatedBubble_eq_radial r hΛ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have h2 : 1 + Λ ^ 2 / r = (Λ ^ 2 + r) / r := by field_simp; ring
  have h3 : Λ ^ 2 + r ≠ 0 := by positivity
  rw [h2, log_div h3 hr.ne', zero_pow two_ne_zero, zero_add, div_self hr.ne']
  field_simp
  ring

/-! ### The logarithm and its remainder -/

/-- **Exact remainder of the logarithmic form.** With `x = r / Λ²`, the bubble exceeds
`(1 / 16π²) (log (Λ²/r) - 1)` by `(1 / 16π²) (log (1 + x) + x / (1 + x))`. -/
theorem regulatedBubble_sub_bubble_integral {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) :
    regulatedBubble r Λ - bubble_integral r Λ =
      1 / (16 * π ^ 2) * (log (1 + r / Λ ^ 2) + r / Λ ^ 2 / (1 + r / Λ ^ 2)) := by
  have h1 : 1 + Λ ^ 2 / r = Λ ^ 2 / r * (1 + r / Λ ^ 2) := by field_simp; ring
  have h2 : log (1 + Λ ^ 2 / r) = log (Λ ^ 2 / r) + log (1 + r / Λ ^ 2) := by
    rw [h1, log_mul (by positivity) (by positivity)]
  have h3 : Λ ^ 2 / (Λ ^ 2 + r) = 1 - r / Λ ^ 2 / (1 + r / Λ ^ 2) := by
    field_simp
    ring
  rw [regulatedBubble_eq hr hΛ.le, bubble_integral, h2, h3]
  ring

/-- **Bounds on the remainder**, strict and valid for all `r, Λ > 0`. At fixed `r` the remainder is
of the order `r / Λ²` as the cutoff grows. -/
theorem regulatedBubble_remainder {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) :
    1 / (8 * π ^ 2) * (r / (Λ ^ 2 + r)) < regulatedBubble r Λ - bubble_integral r Λ ∧
      regulatedBubble r Λ - bubble_integral r Λ < 1 / (8 * π ^ 2) * (r / Λ ^ 2) := by
  have hpi := pi_pos
  have hx : 0 < r / Λ ^ 2 := by positivity
  have hC : 0 < 1 / (16 * π ^ 2) := by positivity
  have e : r / (Λ ^ 2 + r) = r / Λ ^ 2 / (1 + r / Λ ^ 2) := by field_simp
  rw [regulatedBubble_sub_bubble_integral hr hΛ, e]
  set x := r / Λ ^ 2
  have h1 : log (1 + x) < x := by
    have := log_lt_sub_one_of_pos (by positivity : 0 < 1 + x) (by linarith)
    linarith
  have h2 : x / (1 + x) < log (1 + x) := by
    have h3 := log_lt_sub_one_of_pos (by positivity : 0 < (1 + x)⁻¹)
      (inv_ne_one.2 (by linarith))
    rw [log_inv] at h3
    have h4 : x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp; ring
    linarith
  have h5 : x / (1 + x) < x := div_lt_self hx (by linarith)
  have h6 : ∀ y : ℝ, 1 / (8 * π ^ 2) * y = 1 / (16 * π ^ 2) * (y + y) := fun y => by
    field_simp
    ring
  rw [h6, h6]
  exact ⟨mul_lt_mul_of_pos_left (by linarith) hC, mul_lt_mul_of_pos_left (by linarith) hC⟩

/-- At fixed `r` the difference between the bubble and its logarithmic form vanishes as the cutoff
grows. `regulatedBubble_remainder` gives the rate. -/
theorem tendsto_regulatedBubble_sub {r : ℝ} (hr : 0 < r) :
    Tendsto (fun Λ => regulatedBubble r Λ - bubble_integral r Λ) atTop (𝓝 0) := by
  have h : Tendsto (fun Λ : ℝ => 1 / (8 * π ^ 2) * (r / Λ ^ 2)) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_div_atTop r).const_mul
      (1 / (8 * π ^ 2))
    rwa [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with Λ hΛ
    exact (by positivity : (0 : ℝ) ≤ 1 / (8 * π ^ 2) * (r / (Λ ^ 2 + r))).trans
      (regulatedBubble_remainder hr hΛ).1.le
  · filter_upwards [eventually_gt_atTop 0] with Λ hΛ
    exact (regulatedBubble_remainder hr hΛ).2.le

/-! ### Sign and monotonicity -/

/-- The bubble is positive for every mass parameter and cutoff. -/
theorem regulatedBubble_pos {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) : 0 < regulatedBubble r Λ := by
  have hpi := pi_pos
  rw [regulatedBubble_eq_radial r hΛ.le]
  refine mul_pos (by positivity) (intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ hΛ)
  · exact ((by fun_prop : Continuous fun p : ℝ => p ^ 3).div (by fun_prop)
      fun p => by positivity).intervalIntegrable _ _
  · intro p hp
    have := hp.1
    positivity

/-- **The logarithm is not the integral at large mass parameter.** At `r = Λ²` the logarithmic form
is `-1 / 16π²`, and the bubble is `(1 / 16π²) (log 2 - 1/2)`, which is positive. -/
theorem bubble_integral_at_cutoff {Λ : ℝ} (hΛ : 0 < Λ) :
    bubble_integral (Λ ^ 2) Λ = -(1 / (16 * π ^ 2)) ∧
      regulatedBubble (Λ ^ 2) Λ = 1 / (16 * π ^ 2) * (log 2 - 1 / 2) := by
  have h0 : Λ ^ 2 ≠ 0 := by positivity
  constructor
  · rw [bubble_integral, div_self h0, log_one]
    ring
  · rw [regulatedBubble_eq (by positivity) hΛ.le, div_self h0, one_add_one_eq_two,
      show Λ ^ 2 / (Λ ^ 2 + Λ ^ 2) = 1 / 2 by field_simp; norm_num]

/-- The derivative of the bubble in the mass parameter, `-Λ⁴ / (16π² r (Λ² + r)²)`. -/
theorem hasDerivAt_regulatedBubble {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 ≤ Λ) :
    HasDerivAt (fun r => regulatedBubble r Λ)
      (-(Λ ^ 4 / (16 * π ^ 2 * r * (Λ ^ 2 + r) ^ 2))) r := by
  have hpi := pi_pos
  have h0 : Λ ^ 2 + r ≠ 0 := by positivity
  have h1 : 1 + Λ ^ 2 / r ≠ 0 := by positivity
  have h2 : HasDerivAt (fun r : ℝ => 1 + Λ ^ 2 / r) (-(Λ ^ 2 / r ^ 2)) r := by
    refine (((hasDerivAt_const r (Λ ^ 2)).div (hasDerivAt_id r) hr.ne').const_add 1).congr_deriv ?_
    simp [neg_div]
  have h3 : HasDerivAt (fun r : ℝ => Λ ^ 2 / (Λ ^ 2 + r)) (-(Λ ^ 2 / (Λ ^ 2 + r) ^ 2)) r := by
    refine ((hasDerivAt_const r (Λ ^ 2)).div
      ((hasDerivAt_id r).const_add (Λ ^ 2)) h0).congr_deriv ?_
    simp [neg_div]
  refine ((((h2.log h1).sub h3).const_mul (1 / (16 * π ^ 2))).congr_of_eventuallyEq
    (?_ : _ =ᶠ[𝓝 r] _)).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hr] with s hs
    exact regulatedBubble_eq hs hΛ
  · have h4 : r + Λ ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- The bubble decreases strictly in the mass parameter. -/
theorem regulatedBubble_strictAntiOn {Λ : ℝ} (hΛ : 0 < Λ) :
    StrictAntiOn (fun r => regulatedBubble r Λ) (Ioi 0) := by
  have hpi := pi_pos
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun r hr => (hasDerivAt_regulatedBubble hr hΛ.le).continuousAt.continuousWithinAt) ?_
  intro r hr
  rw [interior_Ioi] at hr
  have hr' : 0 < r := hr
  rw [(hasDerivAt_regulatedBubble hr' hΛ.le).deriv, neg_lt_zero]
  positivity

/-- The bubble increases strictly with the cutoff. -/
theorem regulatedBubble_strictMonoOn {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (regulatedBubble r) (Ici 0) := by
  have hpi := pi_pos
  intro a ha b hb hab
  have hc : Continuous fun p : ℝ => p ^ 3 / (p ^ 2 + r) ^ 2 :=
    (by fun_prop : Continuous fun p : ℝ => p ^ 3).div (by fun_prop) fun p => by positivity
  have h1 : 0 < ∫ p in a..b, p ^ 3 / (p ^ 2 + r) ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) ?_ hab
    intro p hp
    have : 0 < p := lt_of_le_of_lt ha hp.1
    positivity
  rw [regulatedBubble_eq_radial r ha, regulatedBubble_eq_radial r hb,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable a b)]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- At large mass parameter the bubble falls at least as fast as `Λ⁴ / (32π² r²)`. -/
theorem regulatedBubble_le {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 ≤ Λ) :
    regulatedBubble r Λ ≤ Λ ^ 4 / (32 * π ^ 2 * r ^ 2) := by
  have hpi := pi_pos
  have hc : Continuous fun p : ℝ => p ^ 3 / (p ^ 2 + r) ^ 2 :=
    (by fun_prop : Continuous fun p : ℝ => p ^ 3).div (by fun_prop) fun p => by positivity
  have h1 : ∫ p in (0 : ℝ)..Λ, p ^ 3 / (p ^ 2 + r) ^ 2 ≤ ∫ p in (0 : ℝ)..Λ, p ^ 3 / r ^ 2 := by
    refine intervalIntegral.integral_mono_on hΛ (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun p : ℝ => p ^ 3 / r ^ 2).intervalIntegrable _ _) ?_
    intro p hp
    have := hp.1
    gcongr
    nlinarith
  rw [intervalIntegral.integral_div, integral_pow] at h1
  rw [regulatedBubble_eq_radial r hΛ]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp
  norm_num
  ring

/-! ### The zero of the inverse response -/

/-- **Exactly one zero.** For positive `u`, `c` and `Λ` the inverse response `1 / u - c Π(r, Λ)` has
exactly one zero at positive `r`. The form of the response and the numbers `u` and `c` are
inputs. -/
theorem existsUnique_regulated_zero {u c Λ : ℝ} (hu : 0 < u) (hc : 0 < c) (hΛ : 0 < Λ) :
    ∃! r : ℝ, 0 < r ∧ 1 / u - c * regulatedBubble r Λ = 0 := by
  have hpi := pi_pos
  have hK : 0 < 1 / (u * c) := by positivity
  have hiff : ∀ r, 1 / u - c * regulatedBubble r Λ = 0 ↔ regulatedBubble r Λ = 1 / (u * c) := by
    intro r
    rw [sub_eq_zero, eq_div_iff (by positivity), div_eq_iff hu.ne']
    constructor <;> intro h <;> linarith
  simp only [hiff]
  have hanti := regulatedBubble_strictAntiOn hΛ
  -- a small mass parameter where the bubble is large
  obtain ⟨a, ha0, ha⟩ : ∃ a, 0 < a ∧ 1 / (u * c) < regulatedBubble a Λ := by
    have h := ((bubble_integral_diverges Λ hΛ).eventually_gt_atTop (1 / (u * c))).and
      self_mem_nhdsWithin
    obtain ⟨a, h1, h2⟩ := h.exists
    have h2' : 0 < a := h2
    refine ⟨a, h2', h1.trans ?_⟩
    have h3 := (regulatedBubble_remainder h2' hΛ).1
    have h4 : 0 < 1 / (8 * π ^ 2) * (a / (Λ ^ 2 + a)) := by positivity
    linarith
  -- a large one where it is small
  obtain ⟨b, hb0, hb⟩ : ∃ b, 0 < b ∧ regulatedBubble b Λ < 1 / (u * c) := by
    have h : Tendsto (fun r : ℝ => Λ ^ 4 / (32 * π ^ 2 * r ^ 2)) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop
        (by positivity : 0 < 32 * π ^ 2)).const_div_atTop _
    obtain ⟨b, h1, h2⟩ := ((h.eventually_lt_const hK).and (eventually_gt_atTop 0)).exists
    exact ⟨b, h2, (regulatedBubble_le h2 hΛ.le).trans_lt h1⟩
  have hab : a < b := (hanti.lt_iff_gt hb0 ha0).1 (hb.trans ha)
  have hcont : ContinuousOn (fun r => regulatedBubble r Λ) (Icc a b) := fun r hr =>
    (hasDerivAt_regulatedBubble (ha0.trans_le hr.1) hΛ.le).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  refine ⟨r, ⟨ha0.trans_le hr.1, hr'⟩, fun s hs => ?_⟩
  exact hanti.injOn hs.1 (ha0.trans_le hr.1) (hs.2.trans hr'.symm)

/-- **The exact ratio of the two zeros.** If `r` is the zero for the exact integral and
`x = r / Λ²`, then `r = r* (1 + x) exp (x / (1 + x))`, where `r*` is the zero `vestigial_r_e_star`
of the logarithmic form. -/
theorem regulated_zero_eq {u c Λ r : ℝ} (hu : 0 < u) (hc : 0 < c) (hΛ : 0 < Λ) (hr : 0 < r)
    (h : 1 / u - c * regulatedBubble r Λ = 0) :
    r = vestigial_r_e_star u c Λ *
      ((1 + r / Λ ^ 2) * exp (r / Λ ^ 2 / (1 + r / Λ ^ 2))) := by
  have hpi := pi_pos
  have hP : regulatedBubble r Λ = 1 / (c * u) := by
    rw [sub_eq_zero, div_eq_iff hu.ne'] at h
    rw [eq_div_iff (by positivity)]
    linarith
  have h1 := regulatedBubble_sub_bubble_integral hr hΛ
  have hlog : log (Λ ^ 2 / r) = -log (r / Λ ^ 2) := by rw [← log_inv, inv_div]
  rw [hP, bubble_integral, hlog] at h1
  have hx : 0 < r / Λ ^ 2 := by positivity
  have hr' : r = Λ ^ 2 * (r / Λ ^ 2) := by field_simp
  rw [vestigial_r_e_star]
  conv_lhs => rw [hr']
  generalize r / Λ ^ 2 = x at h1 hx ⊢
  have h2 : log x = -16 * π ^ 2 / (c * u) - 1 + log (1 + x) + x / (1 + x) := by
    have h3 : 16 * π ^ 2 * (1 / (16 * π ^ 2)) = 1 := by field_simp
    linear_combination 16 * π ^ 2 * h1 + (-log x - 1 + log (1 + x) + x / (1 + x)) * h3
  rw [mul_assoc]
  congr 1
  refine (exp_log hx).symm.trans ((congrArg exp h2).trans ?_)
  rw [exp_add, exp_add, exp_log (by positivity), mul_assoc]

/-- **The zero of the logarithmic form is too small**, by a factor below `exp (2r / Λ²)`, where `r`
is the zero for the exact integral. The two agree in the limit `r ≪ Λ²`. The factor says little
when `r / Λ²` is not small; `regulated_zero_eq` gives the exact ratio. -/
theorem regulated_zero_bounds {u c Λ r : ℝ} (hu : 0 < u) (hc : 0 < c) (hΛ : 0 < Λ) (hr : 0 < r)
    (h : 1 / u - c * regulatedBubble r Λ = 0) :
    vestigial_r_e_star u c Λ < r ∧
      r < vestigial_r_e_star u c Λ * exp (2 * (r / Λ ^ 2)) := by
  have hpi := pi_pos
  obtain ⟨h1, h2⟩ := regulatedBubble_remainder hr hΛ
  have h3 : 0 < 1 / (8 * π ^ 2) * (r / (Λ ^ 2 + r)) := by positivity
  have hP : regulatedBubble r Λ = 1 / (c * u) := by
    rw [sub_eq_zero, div_eq_iff hu.ne'] at h
    rw [eq_div_iff (by positivity)]
    linarith
  have hB : bubble_integral r Λ = 1 / (16 * π ^ 2) * (-log (r / Λ ^ 2) - 1) := by
    rw [bubble_integral, ← log_inv, inv_div]
  have e : 16 * π ^ 2 * bubble_integral r Λ = -log (r / Λ ^ 2) - 1 := by
    rw [hB]
    field_simp
  have e1 : 16 * π ^ 2 * (1 / (c * u)) = -(-16 * π ^ 2 / (c * u)) := by ring
  have e2 : 16 * π ^ 2 * (1 / (8 * π ^ 2) * (r / Λ ^ 2)) = 2 * (r / Λ ^ 2) := by
    field_simp
    norm_num
  have hpos : 0 < 16 * π ^ 2 := by positivity
  have h4 : -log (r / Λ ^ 2) - 1 < -(-16 * π ^ 2 / (c * u)) := by
    rw [← e, ← e1, ← hP]
    exact mul_lt_mul_of_pos_left (by linarith) hpos
  have h5 : -(-16 * π ^ 2 / (c * u)) - (-log (r / Λ ^ 2) - 1) < 2 * (r / Λ ^ 2) := by
    rw [← e, ← e1, ← hP, ← e2, ← mul_sub]
    exact mul_lt_mul_of_pos_left h2 hpos
  have hx : 0 < r / Λ ^ 2 := by positivity
  have hr' : r = Λ ^ 2 * exp (log (r / Λ ^ 2)) := by
    rw [exp_log hx]
    field_simp
  rw [vestigial_r_e_star, mul_assoc, ← exp_add]
  constructor
  · conv_rhs => rw [hr']
    exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) (by positivity)
  · conv_lhs => rw [hr']
    exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) (by positivity)

end SKEFTHawking.RegulatedBubble
