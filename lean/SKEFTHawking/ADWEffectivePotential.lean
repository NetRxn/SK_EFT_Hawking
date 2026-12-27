import SKEFTHawking.TetradGapEquation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The one-loop potential behind the tetrad gap equation

`TetradGapEquation` studies the fixed points of `Δ = G·N·Δ·I(Δ)` with a sharp momentum cutoff
`Λ`. This file gives the potential whose stationary points they are,

  `V(C) = C²/(2G) − N/(32π²)·[Λ²C² + Λ⁴·log(1 + C²/Λ²) − C⁴·log(1 + Λ²/C²)]`,

and finds its minimum. With `u = (C/Λ)²` and the critical coupling `G_c` a stationary point
satisfies `u·log(1/u + 1) = 1 − G_c/G`, so `C/Λ` depends on `G/G_c` alone.

## Main results

* `effectivePotential_eq_integral`: the bracket is the regulated fermion loop
  `4·∫₀^Λ p³·log(1 + C²/p²) dp`.
* `hasDerivAt_effectivePotential`: `V'(C) = C·(1/G − N·I(C))`.
* `deriv_eq_zero_iff_gap`: a positive magnitude is stationary exactly when it solves the gap
  equation.
* `effectivePotential_pos_of_le`, `not_gap_of_le`: at or below the critical coupling the
  potential is positive away from the origin and has no other stationary point.
* `existsUnique_minimum`: above the critical coupling the gap equation has exactly one positive
  solution. The potential is negative there and larger at every other magnitude.
* `depth_eq`: the depth at the minimum.
* `lt_cutoff_iff`: the minimum lies below the cutoff exactly when `1 − G_c/G < log 2`, which is
  `G` below about `3.26·G_c`.
* `minimum_at_twice_critical`: at `G = 2·G_c` the minimum lies between `0.63·Λ` and `0.64·Λ`.

## Scope

The potential is a mean-field model with a sharp cutoff. The coefficient `N/(32π²)` is the one
that belongs to `I` and to `G_c = 8π²/(NΛ²)`. These theorems do not derive the model from the
lattice theory, and its depth is not a dark-energy density.
-/

noncomputable section
open Real Set intervalIntegral

namespace SKEFTHawking.ADWEffectivePotential
open ADWMechanism (critical_coupling)
open TetradGapEquation (gapIntegral gapOperator c₄)

/-- The regulated one-loop potential of the magnitude `C`. -/
def effectivePotential (G Λ N C : ℝ) : ℝ :=
  C ^ 2 / (2 * G) - N / (32 * π ^ 2) *
    (Λ ^ 2 * C ^ 2 + Λ ^ 4 * log (1 + C ^ 2 / Λ ^ 2) - C ^ 4 * log (1 + Λ ^ 2 / C ^ 2))

/-! ## The fermion loop -/

/-- The regulated loop integral in closed form. -/
theorem integral_loop {Λ C : ℝ} (hΛ : 0 < Λ) (hC : C ≠ 0) :
    ∫ p in (0)..Λ, p ^ 3 * log (1 + C ^ 2 / p ^ 2) =
      (Λ ^ 2 * C ^ 2 + Λ ^ 4 * log (1 + C ^ 2 / Λ ^ 2) - C ^ 4 * log (1 + Λ ^ 2 / C ^ 2)) / 4 := by
  have hC2 : 0 < C ^ 2 := by positivity
  have hs : ∀ p : ℝ, p ^ 2 + C ^ 2 ≠ 0 := fun p => by positivity
  have split : ∀ p : ℝ, 0 < p → log (1 + C ^ 2 / p ^ 2) = log (p ^ 2 + C ^ 2) - 2 * log p :=
    fun p hp => by
      rw [one_add_div (by positivity), log_div (hs p) (by positivity), log_pow]; norm_num
  let F : ℝ → ℝ := fun p => ((p ^ 4 - C ^ 4) * log (p ^ 2 + C ^ 2) - 2 * p ^ 3 * (p * log p) +
    C ^ 2 * p ^ 2) / 4
  have hlog : Continuous fun p : ℝ => log (p ^ 2 + C ^ 2) :=
    (by fun_prop : Continuous fun p : ℝ => p ^ 2 + C ^ 2).log hs
  have hF : Continuous F := by
    have := continuous_mul_log
    fun_prop
  have hint : IntervalIntegrable (fun p => p ^ 3 * log (1 + C ^ 2 / p ^ 2))
      MeasureTheory.volume 0 Λ := by
    have hg : Continuous fun p : ℝ => p ^ 3 * log (p ^ 2 + C ^ 2) - 2 * p ^ 2 * (p * log p) := by
      have := continuous_mul_log
      fun_prop
    refine (hg.intervalIntegrable 0 Λ).congr fun p hp => ?_
    rw [uIoc_of_le hΛ.le] at hp
    rw [split p hp.1]; ring
  rw [integral_eq_sub_of_hasDerivAt_of_le hΛ.le hF.continuousOn (fun p hp => ?_) hint]
  · have e : log (1 + Λ ^ 2 / C ^ 2) = log (Λ ^ 2 + C ^ 2) - log (C ^ 2) := by
      rw [one_add_div hC2.ne', log_div (by positivity) hC2.ne', add_comm]
    rw [split Λ hΛ, e]
    simp only [F]
    norm_num
    ring
  · have hp0 := hp.1
    have h1 : HasDerivAt (fun p : ℝ => log (p ^ 2 + C ^ 2)) (2 * p / (p ^ 2 + C ^ 2)) p := by
      have := ((hasDerivAt_pow 2 p).add_const (C ^ 2)).log (hs p)
      simpa using this
    have h2 := (hasDerivAt_id' p).mul (hasDerivAt_log hp0.ne')
    have h := ((((hasDerivAt_pow 4 p).sub_const (C ^ 4)).mul h1).sub
      (((hasDerivAt_pow 3 p).const_mul 2).mul h2)).add ((hasDerivAt_pow 2 p).const_mul (C ^ 2))
    refine (h.div_const 4).congr_deriv ?_
    rw [split p hp0, show ((fun x : ℝ => x) * log) p = p * log p from rfl]
    have := hs p
    field_simp
    push_cast
    ring

/-- **The potential is the tree term minus the regulated fermion loop.** -/
theorem effectivePotential_eq_integral (G N : ℝ) {Λ C : ℝ} (hΛ : 0 < Λ) (hC : C ≠ 0) :
    effectivePotential G Λ N C =
      C ^ 2 / (2 * G) - N / (8 * π ^ 2) * ∫ p in (0)..Λ, p ^ 3 * log (1 + C ^ 2 / p ^ 2) := by
  rw [integral_loop hΛ hC, effectivePotential]; ring

/-! ## The shape function -/

/-- The potential in units of `NΛ⁴/(32π²)`, with `u = (C/Λ)²` and `a = 1 − G_c/G`. -/
def shape (a u : ℝ) : ℝ := u ^ 2 * log (1 / u + 1) + u - log (1 + u) - 2 * a * u

/-- Half the derivative of `shape a` is `slope u − a`. -/
def slope (u : ℝ) : ℝ := u * log (1 / u + 1)

/-- The potential is its shape function times `NΛ⁴/(32π²)`. -/
theorem effectivePotential_eq_shape {G Λ N : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N)
    (C : ℝ) :
    effectivePotential G Λ N C =
      N * Λ ^ 4 / (32 * π ^ 2) *
        shape (1 - critical_coupling Λ N / G) ((C / Λ) ^ 2) := by
  have hπ := pi_pos
  rcases eq_or_ne C 0 with rfl | hC
  · simp [effectivePotential, shape]
  have h : 1 / (C / Λ) ^ 2 + 1 = 1 + Λ ^ 2 / C ^ 2 := by
    field_simp; ring
  have h' : 1 + (C / Λ) ^ 2 = 1 + C ^ 2 / Λ ^ 2 := by rw [div_pow]
  unfold effectivePotential shape critical_coupling
  rw [h, h']
  field_simp
  ring

theorem one_sub_inv_lt_log {y : ℝ} (hy : 0 < y) (h1 : y ≠ 1) : 1 - y⁻¹ < log y := by
  have := log_lt_sub_one_of_pos (inv_pos.2 hy) (inv_ne_one.2 h1)
  rw [log_inv] at this
  linarith

/-- The first term of the logarithm series bounds it from below. -/
theorem log_gt {u : ℝ} (hu : 0 < u) : 1 / (u + 1) < log (1 / u + 1) := by
  have h := one_sub_inv_lt_log (show 0 < 1 / u + 1 by positivity) (by
    have : 0 < 1 / u := by positivity
    linarith)
  have e : 1 - (1 / u + 1)⁻¹ = 1 / (u + 1) := by field_simp; ring
  rwa [e] at h

theorem hasDerivAt_log_term {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => log (1 / u + 1)) (-1 / (u * (u + 1))) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 / u + 1) (-1 / u ^ 2) u := by
    simpa [neg_div, one_div] using (hasDerivAt_inv hu.ne').add_const 1
  convert h1.log (by positivity) using 1
  field_simp
  ring

theorem hasDerivAt_shape (a : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (shape a) (2 * (slope u - a)) u := by
  have h1 : HasDerivAt (fun u : ℝ => log (1 + u)) (1 / (1 + u)) u :=
    ((hasDerivAt_id' u).const_add 1).log (by positivity)
  have h := ((((hasDerivAt_pow 2 u).mul (hasDerivAt_log_term hu)).add (hasDerivAt_id' u)).sub
    h1).sub ((hasDerivAt_id' u).const_mul (2 * a))
  refine h.congr_deriv ?_
  rw [slope]
  field_simp
  push_cast
  ring

theorem hasDerivAt_slope {u : ℝ} (hu : 0 < u) :
    HasDerivAt slope (log (1 / u + 1) - 1 / (u + 1)) u := by
  refine ((hasDerivAt_id' u).mul (hasDerivAt_log_term hu)).congr_deriv ?_
  field_simp
  ring

/-- The slope is strictly increasing, so a stationary point is unique. -/
theorem slope_strictMonoOn : StrictMonoOn slope (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu => (hasDerivAt_slope hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_slope hu).deriv]
  linarith [log_gt hu]

theorem lt_slope {u : ℝ} (hu : 0 < u) : u / (u + 1) < slope u := by
  have h := mul_lt_mul_of_pos_left (log_gt hu) hu
  rwa [mul_one_div] at h

/-- A stationary point of the shape function is its strict minimum on the positive axis. -/
theorem shape_lt_of_slope_eq {a u₀ u : ℝ} (h₀ : 0 < u₀) (hs : slope u₀ = a) (hu : 0 < u)
    (hne : u ≠ u₀) : shape a u₀ < shape a u := by
  have hc : ContinuousOn (shape a) (Ioi 0) := fun x hx =>
    (hasDerivAt_shape a hx).continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with h | h
  · refine strictAntiOn_of_deriv_neg (convex_Icc u u₀)
      (hc.mono fun x hx => hu.trans_le hx.1) (fun x hx => ?_)
      (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h
    rw [interior_Icc] at hx
    have hx0 := hu.trans hx.1
    rw [(hasDerivAt_shape a hx0).deriv, ← hs]
    linarith [slope_strictMonoOn hx0 h₀ hx.2]
  · refine strictMonoOn_of_deriv_pos (convex_Icc u₀ u)
      (hc.mono fun x hx => h₀.trans_le hx.1) (fun x hx => ?_)
      (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h
    rw [interior_Icc] at hx
    have hx0 := h₀.trans hx.1
    rw [(hasDerivAt_shape a hx0).deriv, ← hs]
    linarith [slope_strictMonoOn h₀ hx0 hx.1]

theorem shape_eq_of_slope_eq {a u : ℝ} (hs : slope u = a) :
    shape a u = -(log (1 + u) - (1 - a) * u) := by
  rw [← hs, shape, slope]; ring

theorem shape_neg_of_slope_eq {a u : ℝ} (hu : 0 < u) (hs : slope u = a) : shape a u < 0 := by
  have h1 := lt_slope hu
  have h2 := one_sub_inv_lt_log (show 0 < 1 + u by positivity) (by linarith)
  have h3 : (1 - u / (u + 1)) * u = 1 - (1 + u)⁻¹ := by field_simp; ring
  have h4 := mul_lt_mul_of_pos_right (sub_lt_sub_left (hs ▸ h1) 1) hu
  rw [shape_eq_of_slope_eq hs]
  linarith

theorem shape_pos {a u : ℝ} (ha : a ≤ 0) (hu : 0 < u) : 0 < shape a u := by
  have h1 : 0 < log (1 / u + 1) := (by positivity : 0 < 1 / (u + 1)).trans (log_gt hu)
  have h2 : 0 < u ^ 2 * log (1 / u + 1) := by positivity
  have h3 := log_le_sub_one_of_pos (show 0 < 1 + u by positivity)
  rw [shape]; nlinarith

/-! ## The gap equation -/

/-- The gap integral in terms of the slope. -/
theorem gapIntegral_eq_slope {Λ C : ℝ} (hΛ : 0 < Λ) (hC : C ≠ 0) :
    gapIntegral C Λ = Λ ^ 2 / (8 * π ^ 2) * (1 - slope ((C / Λ) ^ 2)) := by
  have hπ := pi_pos
  have h : 1 / (C / Λ) ^ 2 + 1 = 1 + Λ ^ 2 / C ^ 2 := by
    field_simp; ring
  rw [gapIntegral, ite_eq_right hC, slope, h, c₄]
  field_simp
  ring

/-- A positive magnitude solves the gap equation exactly when `slope` takes the value
    `1 − G_c/G`. -/
theorem gap_iff_slope {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N) (hC : 0 < C) :
    gapOperator G N Λ C = C ↔ slope ((C / Λ) ^ 2) = 1 - critical_coupling Λ N / G := by
  have hπ := pi_pos
  rw [gapOperator, gapIntegral_eq_slope hΛ hC.ne', critical_coupling]
  constructor
  · intro h
    have h' : G * N * (Λ ^ 2 / (8 * π ^ 2) * (1 - slope ((C / Λ) ^ 2))) = 1 :=
      mul_left_cancel₀ hC.ne' (by linear_combination h)
    field_simp at h' ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- **The derivative of the potential contains the gap integral.** -/
theorem hasDerivAt_effectivePotential {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N)
    (hC : C ≠ 0) :
    HasDerivAt (effectivePotential G Λ N) (C * (1 / G - N * gapIntegral C Λ)) C := by
  have hπ := pi_pos
  have hu : 0 < (C / Λ) ^ 2 := by positivity
  have h1 : HasDerivAt (fun C : ℝ => (C / Λ) ^ 2) (2 * C / Λ ^ 2) C := by
    refine (((hasDerivAt_id' C).div_const Λ).pow 2).congr_deriv ?_
    push_cast; field_simp
  have h := ((hasDerivAt_shape (1 - critical_coupling Λ N / G) hu).comp C h1).const_mul
    (N * Λ ^ 4 / (32 * π ^ 2))
  have e : effectivePotential G Λ N = fun C => N * Λ ^ 4 / (32 * π ^ 2) *
      (shape (1 - critical_coupling Λ N / G) ∘ fun C : ℝ => (C / Λ) ^ 2) C :=
    funext (effectivePotential_eq_shape hG hΛ hN)
  rw [e]
  refine h.congr_deriv ?_
  rw [gapIntegral_eq_slope hΛ hC, critical_coupling]
  field_simp
  ring

/-- **The stationary points of the potential are the solutions of the gap equation.** -/
theorem deriv_eq_zero_iff_gap {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N)
    (hC : 0 < C) : deriv (effectivePotential G Λ N) C = 0 ↔ gapOperator G N Λ C = C := by
  rw [(hasDerivAt_effectivePotential hG hΛ hN hC.ne').deriv, mul_eq_zero, or_iff_right hC.ne',
    sub_eq_zero, gapOperator]
  constructor
  · intro h
    field_simp at h
    linear_combination (-C) * h
  · intro h
    have h' : G * N * gapIntegral C Λ = 1 := mul_left_cancel₀ hC.ne' (by linear_combination h)
    field_simp
    linarith

/-! ## The minimum -/

/-- At or below the critical coupling the gap equation has no positive solution. -/
theorem not_gap_of_le {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N)
    (hle : G ≤ critical_coupling Λ N) (hC : 0 < C) : gapOperator G N Λ C ≠ C := by
  have : 1 ≤ critical_coupling Λ N / G := (one_le_div hG).2 hle
  have hu : 0 < (C / Λ) ^ 2 := by positivity
  have := lt_slope hu
  have : 0 < (C / Λ) ^ 2 / ((C / Λ) ^ 2 + 1) := by positivity
  rw [Ne, gap_iff_slope hG hΛ hN hC]
  intro h
  linarith

/-- **At or below the critical coupling the origin is the only global minimum.** -/
theorem effectivePotential_pos_of_le {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N)
    (hle : G ≤ critical_coupling Λ N) (hC : C ≠ 0) : 0 < effectivePotential G Λ N C := by
  have hπ := pi_pos
  rw [effectivePotential_eq_shape hG hΛ hN]
  have : 1 ≤ critical_coupling Λ N / G := (one_le_div hG).2 hle
  exact mul_pos (by positivity) (shape_pos (by linarith) (by positivity))

/-- A positive solution of the gap equation is the global minimum, with negative depth. -/
theorem minimum_of_gap {G Λ N C₀ : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N) (h₀ : 0 < C₀)
    (hgap : gapOperator G N Λ C₀ = C₀) :
    effectivePotential G Λ N C₀ < 0 ∧
      ∀ C, |C| ≠ C₀ → effectivePotential G Λ N C₀ < effectivePotential G Λ N C := by
  have hπ := pi_pos
  have hs := (gap_iff_slope hG hΛ hN h₀).1 hgap
  have hk : 0 < N * Λ ^ 4 / (32 * π ^ 2) := by positivity
  have hu : 0 < (C₀ / Λ) ^ 2 := by positivity
  have hneg : effectivePotential G Λ N C₀ < 0 := by
    rw [effectivePotential_eq_shape hG hΛ hN]
    exact mul_neg_of_pos_of_neg hk (shape_neg_of_slope_eq hu hs)
  refine ⟨hneg, fun C hC => ?_⟩
  rcases eq_or_ne C 0 with rfl | h0
  · simpa [effectivePotential] using hneg
  rw [effectivePotential_eq_shape hG hΛ hN, effectivePotential_eq_shape hG hΛ hN]
  refine mul_lt_mul_of_pos_left (shape_lt_of_slope_eq hu hs (by positivity) fun h => hC ?_) hk
  have := (sq_eq_sq_iff_abs_eq_abs _ _).1 h
  rwa [abs_div, abs_div, abs_of_pos hΛ, abs_of_pos h₀, div_left_inj₀ hΛ.ne'] at this

/-- **Above the critical coupling the gap equation has exactly one positive solution, and it is
    the global minimum of the potential.** -/
theorem existsUnique_minimum {G Λ N : ℝ} (hΛ : 0 < Λ) (hN : 0 < N)
    (hlt : critical_coupling Λ N < G) :
    ∃! C₀, 0 < C₀ ∧ gapOperator G N Λ C₀ = C₀ ∧ effectivePotential G Λ N C₀ < 0 ∧
      ∀ C, |C| ≠ C₀ → effectivePotential G Λ N C₀ < effectivePotential G Λ N C := by
  have hG := (ADWMechanism.critical_coupling_pos hΛ hN).trans hlt
  obtain ⟨C₀, h₀, hgap⟩ := TetradGapEquation.gap_nontrivial_exists G N Λ hG hN hΛ
    (by rwa [TetradGapEquation.criticalCoupling_eq_adw Λ N hΛ hN])
  have hmin := minimum_of_gap hG hΛ hN h₀ hgap
  refine ⟨C₀, ⟨h₀, hgap, hmin⟩, fun C ⟨hC, _, _, h⟩ => ?_⟩
  by_contra hne
  exact lt_asymm (h C₀ (by rw [abs_of_pos h₀]; exact Ne.symm hne))
    (hmin.2 C (by rwa [abs_of_pos hC]))

/-- The depth at the minimum. -/
theorem depth_eq {G Λ N C₀ : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N) (h₀ : 0 < C₀)
    (hgap : gapOperator G N Λ C₀ = C₀) :
    effectivePotential G Λ N C₀ =
      -(N * Λ ^ 4 / (32 * π ^ 2) *
        (log (1 + C₀ ^ 2 / Λ ^ 2) - critical_coupling Λ N / G * (C₀ ^ 2 / Λ ^ 2))) := by
  rw [effectivePotential_eq_shape hG hΛ hN,
    shape_eq_of_slope_eq ((gap_iff_slope hG hΛ hN h₀).1 hgap), div_pow]
  ring

/-- The minimum lies below the cutoff exactly when the coupling is not too strong. -/
theorem lt_cutoff_iff {G Λ N C₀ : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N) (h₀ : 0 < C₀)
    (hgap : gapOperator G N Λ C₀ = C₀) :
    C₀ < Λ ↔ 1 - critical_coupling Λ N / G < log 2 := by
  have e : slope 1 = log 2 := by norm_num [slope]
  have hu : 0 < (C₀ / Λ) ^ 2 := by positivity
  have h := slope_strictMonoOn.lt_iff_lt (mem_Ioi.2 hu) (mem_Ioi.2 one_pos)
  rw [← (gap_iff_slope hG hΛ hN h₀).1 hgap, ← e, h, sq_lt_one_iff₀ (by positivity), div_lt_one hΛ]

/-- At twice the critical coupling the minimum lies between `0.63·Λ` and `0.64·Λ`. -/
theorem minimum_at_twice_critical {Λ N C₀ : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (h₀ : 0 < C₀)
    (hgap : gapOperator (2 * critical_coupling Λ N) N Λ C₀ = C₀) :
    0.63 * Λ < C₀ ∧ C₀ < 0.64 * Λ := by
  have hc := ADWMechanism.critical_coupling_pos hΛ hN
  have hs := (gap_iff_slope (by positivity) hΛ hN h₀).1 hgap
  have hhalf : 1 - critical_coupling Λ N / (2 * critical_coupling Λ N) = 1 / 2 := by
    field_simp; norm_num
  rw [hhalf] at hs
  have hu : 0 < (C₀ / Λ) ^ 2 := by positivity
  have he : exp 5 = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
  have h5 := exp_pos (5 : ℝ)
  have hlo : (148.4 : ℝ) < exp 5 := by
    rw [he]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5)
  have hhi : exp 5 < 148.5 := by
    rw [he]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 5) (by norm_num)
  -- `4·log y = 5 + log (y⁴/e⁵)`
  have hsplit : ∀ y : ℝ, 0 < y → 4 * log y = 5 + log (y ^ 4 / exp 5) := fun y hy => by
    rw [log_div (by positivity) h5.ne', log_exp, log_pow]; push_cast; ring
  have h1 : slope (0.63 ^ 2) < 1 / 2 := by
    have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 3.5196 ^ 4 / exp 5 by positivity)
    have h3 : (3.5196 : ℝ) ^ 4 / exp 5 < 1.0342 := by
      rw [div_lt_iff₀ h5]; norm_num; linarith
    have h4 := hsplit 3.5196 (by norm_num)
    have h6 : log (1 / 0.63 ^ 2 + 1) ≤ log 3.5196 := log_le_log (by norm_num) (by norm_num)
    rw [slope]
    norm_num at h2 h3 h4 h6 ⊢
    linarith
  have h2 : 1 / 2 < slope (0.64 ^ 2) := by
    have h2 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3.44 ^ 4 / exp 5 by positivity)
    have h3 : ((3.44 : ℝ) ^ 4 / exp 5)⁻¹ < 1.07 := by
      rw [inv_div, div_lt_iff₀ (by norm_num)]; norm_num; linarith
    have h4 := hsplit 3.44 (by norm_num)
    have h6 : log 3.44 ≤ log (1 / 0.64 ^ 2 + 1) := log_le_log (by norm_num) (by norm_num)
    rw [slope]
    norm_num at h2 h3 h4 h6 ⊢
    linarith
  rw [← hs] at h1 h2
  have g1 := (slope_strictMonoOn.lt_iff_lt (show (0 : ℝ) < 0.63 ^ 2 by norm_num) hu).1 h1
  have g2 := (slope_strictMonoOn.lt_iff_lt hu (show (0 : ℝ) < 0.64 ^ 2 by norm_num)).1 h2
  exact ⟨(lt_div_iff₀ hΛ).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) g1),
    (div_lt_iff₀ hΛ).1 (lt_of_pow_lt_pow_left₀ 2 (by norm_num) g2)⟩

end SKEFTHawking.ADWEffectivePotential
