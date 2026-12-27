import SKEFTHawking.ADWMechanism
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The minimum of the tetrad mean-field potential

The program studies tetrad condensation with the regulated potential

  `V(C) = C²/(2G) − (N/16π²)·[Λ²C² − C⁴·log(Λ²/C² + 1)]`,

where `C` is the tetrad magnitude, `Λ` the cutoff, `N` the number of fermion species and `G`
the coupling. `formulas.adw_effective_potential` computes it. With `u = (C/Λ)²` and the
critical coupling `G_c` it equals `NΛ⁴/(16π²)·(u²·log(1/u + 1) − (1 − G_c/G)·u)`, so its
shape depends on `G_c/G` alone.

## Main results

* `effectivePotential_pos_of_le`: at or below the critical coupling the potential is positive
  away from the origin, so the origin is its only minimum.
* `exists_minimum`: above the critical coupling there is one positive minimum. Its value is
  negative, and `V` is larger at every other magnitude.
* `depth_eq`: the depth at a stationary point, without the logarithm.
* `lt_cutoff_iff`: the minimum lies below the cutoff exactly when
  `1 − G_c/G < 2·log 2 − 1/2`, which is `G < 8.8·G_c`.
* `minimum_at_twice_critical`: at `G = 2·G_c` the minimum lies between `0.40·Λ` and `0.41·Λ`.

## Scope

The potential is a mean-field model with a sharp cutoff. These theorems describe that function.
They do not derive it from the lattice theory, and its depth is not a dark-energy density.
-/

noncomputable section
open Real Set

namespace SKEFTHawking.ADWEffectivePotential
open ADWMechanism (critical_coupling)

/-- The regulated mean-field potential of the tetrad magnitude `C`. -/
def effectivePotential (G Λ N C : ℝ) : ℝ :=
  C ^ 2 / (2 * G) -
    N / (16 * π ^ 2) * (Λ ^ 2 * C ^ 2 - C ^ 4 * log (Λ ^ 2 / C ^ 2 + 1))

/-- The potential in units of `NΛ⁴/(16π²)`, with `u = (C/Λ)²` and `a = 1 − G_c/G`. -/
def shape (a u : ℝ) : ℝ := u ^ 2 * log (1 / u + 1) - a * u

/-- The derivative of `shape a` is `slope u − a`. -/
def slope (u : ℝ) : ℝ := 2 * u * log (1 / u + 1) - u / (u + 1)

/-- The potential is its shape function times `NΛ⁴/(16π²)`. -/
theorem effectivePotential_eq_shape {G Λ N : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N)
    (C : ℝ) :
    effectivePotential G Λ N C =
      N * Λ ^ 4 / (16 * π ^ 2) *
        shape (1 - critical_coupling Λ N / G) ((C / Λ) ^ 2) := by
  have hπ := pi_pos
  rcases eq_or_ne C 0 with rfl | hC
  · simp [effectivePotential, shape]
  have h : 1 / (C / Λ) ^ 2 = Λ ^ 2 / C ^ 2 := by field_simp
  unfold effectivePotential shape critical_coupling
  rw [h]
  field_simp
  ring

/-- The first two terms of the logarithm series bound it from below. -/
theorem log_gt {u : ℝ} (hu : 0 < u) :
    1 / (u + 1) + 1 / (u + 1) ^ 2 / 2 < log (1 / u + 1) := by
  set t := 1 / (u + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  have h := sum_le_hasSum (Finset.range 3) (fun i _ => by positivity)
    (hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, ht1⟩))
  have e : 1 / u + 1 = (1 - t)⁻¹ := by
    have : 1 - t = u / (u + 1) := by rw [ht]; field_simp; ring
    rw [this]; field_simp; ring
  rw [e, log_inv, ← one_div_pow, ← ht]
  norm_num [Finset.sum_range_succ] at h
  have : 0 < t ^ 3 := by positivity
  linarith

theorem hasDerivAt_log_term {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => log (1 / u + 1)) (-1 / (u * (u + 1))) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 / u + 1) (-1 / u ^ 2) u := by
    simpa [neg_div, one_div] using (hasDerivAt_inv hu.ne').add_const 1
  convert h1.log (by positivity) using 1
  field_simp
  ring

theorem hasDerivAt_shape (a : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (shape a) (slope u - a) u := by
  have h := ((hasDerivAt_pow 2 u).mul (hasDerivAt_log_term hu)).sub ((hasDerivAt_id' u).const_mul a)
  refine h.congr_deriv ?_
  rw [slope]
  field_simp
  push_cast
  ring

theorem hasDerivAt_slope {u : ℝ} (hu : 0 < u) :
    HasDerivAt slope (2 * (log (1 / u + 1) - 1 / (u + 1) - 1 / (u + 1) ^ 2 / 2)) u := by
  have h1 := ((hasDerivAt_id' u).const_mul 2).mul (hasDerivAt_log_term hu)
  have h2 := (hasDerivAt_id' u).div ((hasDerivAt_id' u).add_const 1) (by positivity)
  refine (h1.sub h2).congr_deriv ?_
  field_simp
  ring

/-- The slope is strictly increasing, so a stationary point is unique. -/
theorem slope_strictMonoOn : StrictMonoOn slope (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu => (hasDerivAt_slope hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_slope hu).deriv]
  linarith [log_gt hu]

theorem slope_pos {u : ℝ} (hu : 0 < u) : 0 < slope u := by
  have h := mul_lt_mul_of_pos_left (log_gt hu) hu
  have e : u * (1 / (u + 1) + 1 / (u + 1) ^ 2 / 2) = u / (u + 1) + u / (u + 1) ^ 2 / 2 := by ring
  have : 0 < u / (u + 1) := by positivity
  have : 0 < u / (u + 1) ^ 2 := by positivity
  rw [slope]; linarith

/-- The slope takes every value between zero and one. -/
theorem exists_slope_eq {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : ∃ u, 0 < u ∧ slope u = a := by
  -- a small argument where the slope is below `a`
  have hs : slope (a ^ 2 / 64) < a := by
    set u := a ^ 2 / 64 with hu
    have hu0 : 0 < u := by positivity
    have hl : log (1 / u + 1) ≤ 2 * √(1 / u + 1) := by
      have := log_le_self (sqrt_nonneg (1 / u + 1))
      rw [log_sqrt (by positivity)] at this; linarith
    have hq : u * √(1 / u + 1) ≤ a / 5 := by
      rw [← sqrt_sq hu0.le, ← sqrt_mul (by positivity), sqrt_sq hu0.le]
      refine sqrt_le_left (by positivity) |>.2 ?_
      have : u ^ 2 * (1 / u + 1) = u + u ^ 2 := by field_simp
      have h2 : a ^ 2 ≤ 1 := by nlinarith
      rw [this, hu]; nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 h2)]
    have : 0 < u / (u + 1) := by positivity
    have := mul_le_mul_of_nonneg_left hl hu0.le
    rw [slope]; linarith
  have hb : a < slope (1 / (1 - a)) := by
    have h1a : 0 < 1 - a := by linarith
    set u := 1 / (1 - a) with hu
    have hu0 : 0 < u := by positivity
    have h := mul_lt_mul_of_pos_left (log_gt hu0) hu0
    have e : 2 * (u * (1 / (u + 1) + 1 / (u + 1) ^ 2 / 2)) - u / (u + 1) =
        1 - 1 / (u + 1) ^ 2 := by field_simp; ring
    have hlt : 1 / (u + 1) ^ 2 < 1 - a := by
      have : 1 - a = 1 / u := by rw [hu, one_div_one_div]
      rw [this]
      exact one_div_lt_one_div_of_lt hu0 (by nlinarith)
    rw [slope]; linarith
  have ha0 : 0 < a ^ 2 / 64 := by positivity
  have hb0 : 0 < 1 / (1 - a) := by have : 0 < 1 - a := by linarith
                                   positivity
  have hle := (slope_strictMonoOn.lt_iff_lt ha0 hb0).1 (hs.trans hb)
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hle.le
    (fun u hu => (hasDerivAt_slope (ha0.trans_le hu.1)).continuousAt.continuousWithinAt)
    ⟨hs.le, hb.le⟩
  exact ⟨u, ha0.trans_le hu.1, rfl⟩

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
    exact sub_neg.2 (slope_strictMonoOn hx0 h₀ hx.2)
  · refine strictMonoOn_of_deriv_pos (convex_Icc u₀ u)
      (hc.mono fun x hx => h₀.trans_le hx.1) (fun x hx => ?_)
      (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h
    rw [interior_Icc] at hx
    have hx0 := h₀.trans hx.1
    rw [(hasDerivAt_shape a hx0).deriv, ← hs]
    exact sub_pos.2 (slope_strictMonoOn h₀ hx0 hx.1)

theorem shape_eq_of_slope_eq {a u : ℝ} (hs : slope u = a) :
    shape a u = -(u / 2 * (a - u / (u + 1))) := by
  rw [← hs, shape, slope]; ring

theorem lt_of_slope_eq {a u : ℝ} (hu : 0 < u) (hs : slope u = a) : u / (u + 1) < a := by
  have h := mul_lt_mul_of_pos_left (log_gt hu) hu
  have e : u * (1 / (u + 1) + 1 / (u + 1) ^ 2 / 2) = u / (u + 1) + u / (u + 1) ^ 2 / 2 := by ring
  have : 0 < u / (u + 1) ^ 2 := by positivity
  rw [← hs, slope]; linarith

theorem shape_pos {a u : ℝ} (ha : a ≤ 0) (hu : 0 < u) : 0 < shape a u := by
  have : 0 < log (1 / u + 1) := log_pos (by have : 0 < 1 / u := by positivity
                                            linarith)
  have : 0 < u ^ 2 * log (1 / u + 1) := by positivity
  rw [shape]; nlinarith

/-! ## The potential -/

/-- **At or below the critical coupling the origin is the only minimum.** -/
theorem effectivePotential_pos_of_le {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N)
    (hle : G ≤ critical_coupling Λ N) (hC : C ≠ 0) : 0 < effectivePotential G Λ N C := by
  rw [effectivePotential_eq_shape hG hΛ hN]
  have : 1 ≤ critical_coupling Λ N / G := (one_le_div hG).2 hle
  exact mul_pos (by positivity) (shape_pos (by linarith) (by positivity))

/-- **Above the critical coupling there is exactly one positive minimum, of negative depth.** -/
theorem exists_minimum {G Λ N : ℝ} (hΛ : 0 < Λ) (hN : 0 < N)
    (hlt : critical_coupling Λ N < G) :
    ∃ C₀, 0 < C₀ ∧ slope ((C₀ / Λ) ^ 2) = 1 - critical_coupling Λ N / G ∧
      effectivePotential G Λ N C₀ < 0 ∧
      ∀ C, |C| ≠ C₀ → effectivePotential G Λ N C₀ < effectivePotential G Λ N C := by
  have hc := ADWMechanism.critical_coupling_pos hΛ hN
  have hG := hc.trans hlt
  have hq0 : 0 < critical_coupling Λ N / G := div_pos hc hG
  have hq1 : critical_coupling Λ N / G < 1 := (div_lt_one hG).2 hlt
  obtain ⟨u, hu, hs⟩ := exists_slope_eq (a := 1 - critical_coupling Λ N / G)
    (by linarith) (by linarith)
  have hk : 0 < N * Λ ^ 4 / (16 * π ^ 2) := by have := pi_pos; positivity
  have e : (Λ * √u / Λ) ^ 2 = u := by rw [mul_div_cancel_left₀ _ hΛ.ne', sq_sqrt hu.le]
  have hneg : effectivePotential G Λ N (Λ * √u) < 0 := by
    rw [effectivePotential_eq_shape hG hΛ hN, e, shape_eq_of_slope_eq hs]
    have := lt_of_slope_eq hu hs
    exact mul_neg_of_pos_of_neg hk (neg_neg_of_pos (mul_pos (by positivity) (by linarith)))
  refine ⟨Λ * √u, by positivity, by rw [e]; exact hs, hneg, fun C hC => ?_⟩
  rcases eq_or_ne C 0 with rfl | h0
  · simpa [effectivePotential] using hneg
  rw [effectivePotential_eq_shape hG hΛ hN, effectivePotential_eq_shape hG hΛ hN, e]
  refine mul_lt_mul_of_pos_left (shape_lt_of_slope_eq hu hs (by positivity) fun h => hC ?_) hk
  rw [← h, sqrt_sq_eq_abs, abs_div, abs_of_pos hΛ, mul_div_cancel₀ _ hΛ.ne']

/-- The depth at a stationary point. -/
theorem depth_eq {G Λ N C₀ : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N)
    (hs : slope ((C₀ / Λ) ^ 2) = 1 - critical_coupling Λ N / G) :
    effectivePotential G Λ N C₀ =
      -(N * Λ ^ 2 * C₀ ^ 2 / (32 * π ^ 2) *
        (1 - critical_coupling Λ N / G - C₀ ^ 2 / (C₀ ^ 2 + Λ ^ 2))) := by
  have : (C₀ / Λ) ^ 2 / ((C₀ / Λ) ^ 2 + 1) = C₀ ^ 2 / (C₀ ^ 2 + Λ ^ 2) := by field_simp
  rw [effectivePotential_eq_shape hG hΛ hN, shape_eq_of_slope_eq hs, this]
  have := pi_pos
  field_simp
  ring

/-- The minimum lies below the cutoff exactly when the coupling is not too strong. -/
theorem lt_cutoff_iff {G Λ N C₀ : ℝ} (hΛ : 0 < Λ) (hC : 0 < C₀)
    (hs : slope ((C₀ / Λ) ^ 2) = 1 - critical_coupling Λ N / G) :
    C₀ < Λ ↔ 1 - critical_coupling Λ N / G < 2 * log 2 - 1 / 2 := by
  have e : slope 1 = 2 * log 2 - 1 / 2 := by norm_num [slope]
  have hu : 0 < (C₀ / Λ) ^ 2 := by positivity
  have h := slope_strictMonoOn.lt_iff_lt (mem_Ioi.2 hu) (mem_Ioi.2 one_pos)
  rw [← hs, ← e, h, sq_lt_one_iff₀ (by positivity), div_lt_one hΛ]

/-- At twice the critical coupling the minimum lies between `0.40·Λ` and `0.41·Λ`. -/
theorem minimum_at_twice_critical {Λ N C₀ : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hC : 0 < C₀)
    (hs : slope ((C₀ / Λ) ^ 2) = 1 - critical_coupling Λ N / (2 * critical_coupling Λ N)) :
    0.40 * Λ < C₀ ∧ C₀ < 0.41 * Λ := by
  have hc := ADWMechanism.critical_coupling_pos hΛ hN
  have hhalf : 1 - critical_coupling Λ N / (2 * critical_coupling Λ N) = 1 / 2 := by
    field_simp; norm_num
  rw [hhalf] at hs
  have hu : 0 < (C₀ / Λ) ^ 2 := by positivity
  have he : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  have he1 := exp_one_gt_d9
  have he2 := exp_one_lt_d9
  have h2pos := exp_pos (2 : ℝ)
  -- `log y = 2 + log (y / e²)`
  have hsplit : ∀ y : ℝ, 0 < y → log y = 2 + log (y / exp 2) := fun y hy => by
    rw [log_div hy.ne' h2pos.ne', log_exp]; ring
  have h1 : slope 0.16 < 1 / 2 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 7.25 / exp 2 by positivity)
    have h3 : (7.25 : ℝ) / exp 2 < 0.99 := by rw [div_lt_iff₀ h2pos, he]; nlinarith
    have h4 := hsplit 7.25 (by norm_num)
    norm_num [slope] at h3 h4 this ⊢
    linarith
  have h2 : 1 / 2 < slope (0.41 ^ 2) := by
    have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 6.94 / exp 2 by positivity)
    have h3 : (6.94 / exp 2 : ℝ)⁻¹ < 1.07 := by
      rw [inv_div, div_lt_iff₀ (by norm_num), he]; nlinarith
    have h4 := hsplit 6.94 (by norm_num)
    have h5 : log 6.94 ≤ log (1 / 0.41 ^ 2 + 1) := log_le_log (by norm_num) (by norm_num)
    rw [slope]
    norm_num at h3 h4 h5 this ⊢
    linarith
  rw [← hs] at h1 h2
  have g1 := (slope_strictMonoOn.lt_iff_lt (show (0 : ℝ) < 0.16 by norm_num) hu).1 h1
  have g2 := (slope_strictMonoOn.lt_iff_lt hu (show (0 : ℝ) < 0.41 ^ 2 by norm_num)).1 h2
  rw [show (0.16 : ℝ) = 0.40 ^ 2 by norm_num] at g1
  exact ⟨(lt_div_iff₀ hΛ).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) g1),
    (div_lt_iff₀ hΛ).1 (lt_of_pow_lt_pow_left₀ 2 (by norm_num) g2)⟩

end SKEFTHawking.ADWEffectivePotential
