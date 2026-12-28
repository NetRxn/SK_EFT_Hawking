import Mathlib

/-!
# Sound that leaves a damped horizon in a warm fluid

A massless field in one dimension moves in a stationary flow with a horizon. An environment that moves with the flow
damps a wave of wave number `k` at the amplitude rate `Γ k` and has the temperature `T`. Near the horizon the wave
number falls as `exp (-κ t)`. The number of quanta of a wave falls by the factor `exp (-A k)` on its way from wave
number `k` to small wave numbers, with `A k = 2 ∫₀ᵏ Γ q / (κ q) dq`. The environment adds quanta at the rate given by detailed balance.
At low frequency and to leading order in the damping the outgoing sound has the temperature

`T_out / T_H = ∫₀^∞ A' k * exp (-A k) * coth (k / (2 T)) dk`

in units with speed of sound, `κ`, `ħ` and `k_B` equal to 1. The formula drops the corrections of order `γ` that do not
depend on `T`. They are the terms without `t` in `DampedHorizonTemperature.shiftCoefficient` and can have either sign.
So the statements below compare with the cold value of this formula, not with the exact temperature.

* `outgoing_cold`, `outgoing_tendsto_cold`: the integral with `coth = 1` is 1, and the ratio tends to 1 for `T → 0`. To
  leading order a cold environment leaves the Hawking temperature, for every damping law that absorbs the incoming
  waves completely.
* `one_le_outgoing`: in this formula a warm environment gives at least the cold value.
* `outgoing_le`, `le_outgoing`: with `m = ∫ A' k * exp (-A k) / k dk` the ratio lies between `2 T m` and `1 + 2 T m`.
* `quadratic_mean`, `quadratic_bounds`: `m = √(π γ)` for `Γ k = γ k²`, and the outgoing temperature lies between
  `T √(γ/π)` and `T √(γ/π) + T_H`.

The bounds and the limit `T → 0` assume that `A' k * exp (-A k) / k` is integrable, which holds for `Γ k = γ k²` (`quadratic_integrable`).

**What is an input.** The formula for `T_out` is the definition `outgoing`. Its derivation from the wave equation is not
proved here. Numerical solutions of the wave equation approach the formula for weak damping. For `Γ k = γ k²` the hot
limit is known from Adamek, Busch and Parentani, Phys. Rev. D 87, 124039.
-/

namespace SKEFTHawking.HotDampedHorizon

open Real MeasureTheory Set Filter Topology

/-- `coth (x / 2)`, written with the number of quanta `1 / (exp x - 1)`. -/
noncomputable def thermal (x : ℝ) : ℝ := 1 + 2 / (exp x - 1)

theorem exp_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < exp x - 1 := by
  have := add_one_lt_exp hx.ne'
  linarith

theorem one_le_thermal {x : ℝ} (hx : 0 < x) : 1 ≤ thermal x := by
  have := div_nonneg zero_le_two (exp_sub_one_pos hx).le
  unfold thermal
  linarith

theorem thermal_le {x : ℝ} (hx : 0 < x) : thermal x ≤ 1 + 2 / x := by
  have h : x ≤ exp x - 1 := by linarith [add_one_le_exp x]
  unfold thermal
  gcongr

/-- `tanh y ≤ y` for `x = 2 y`. -/
theorem le_thermal {x : ℝ} (hx : 0 < x) : 2 / x ≤ thermal x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => y * (exp y + 1) - 2 * (exp y - 1)) (exp y * (y - 1) + 1) y := by
    intro y
    have h1 := (hasDerivAt_id y).mul ((Real.hasDerivAt_exp y).add_const 1)
    have h2 := ((Real.hasDerivAt_exp y).sub_const 1).const_mul 2
    refine (h1.sub h2).congr_deriv ?_
    simp only [id_eq]
    ring
  have hm : Monotone (fun y : ℝ => y * (exp y + 1) - 2 * (exp y - 1)) := by
    refine monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => ?_
    rw [(hd y).deriv]
    have h : 1 - y ≤ exp (-y) := by linarith [add_one_le_exp (-y)]
    have h' : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h (exp_pos y).le]
  have h0 : 0 ≤ x * (exp x + 1) - 2 * (exp x - 1) := by simpa using hm hx.le
  have hp := exp_sub_one_pos hx
  have e : thermal x = (exp x + 1) / (exp x - 1) := by
    unfold thermal
    field_simp
    ring
  rw [e, div_le_div_iff₀ hx hp]
  linarith

/-- The accumulated damping `A`, its derivative `a`, and complete absorption of the incoming waves. -/
structure Damping (A a : ℝ → ℝ) : Prop where
  start : ContinuousWithinAt A (Ici 0) 0
  zero : A 0 = 0
  deriv : ∀ k ∈ Ioi (0 : ℝ), HasDerivAt A (a k) k
  nonneg : ∀ k ∈ Ioi (0 : ℝ), 0 ≤ a k
  absorbed : Tendsto A atTop atTop

/-- `T_out / T_H` for an environment at the temperature `T`. -/
noncomputable def outgoing (A a : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ k in Ioi (0 : ℝ), a k * exp (-A k) * thermal (k / T)

/-- The mean of `1 / k` over the places where the environment supplies the quanta. -/
noncomputable def mean (A a : ℝ → ℝ) : ℝ := ∫ k in Ioi (0 : ℝ), a k * exp (-A k) * (1 / k)

namespace Damping

variable {A a : ℝ → ℝ} (h : Damping A a)

include h

theorem weight_nonneg {k : ℝ} (hk : k ∈ Ioi (0 : ℝ)) : 0 ≤ a k * exp (-A k) :=
  mul_nonneg (h.nonneg k hk) (exp_pos _).le

theorem hasDerivAt_weight {k : ℝ} (hk : k ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun q => -exp (-A q)) (a k * exp (-A k)) k := by
  refine ((h.deriv k hk).neg.exp.neg).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

theorem continuous_weight : ContinuousWithinAt (fun q => -exp (-A q)) (Ici 0) 0 :=
  (continuous_exp.continuousAt.comp_continuousWithinAt h.start.neg).neg

theorem tendsto_weight : Tendsto (fun q => -exp (-A q)) atTop (𝓝 0) := by
  simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h.absorbed).neg

theorem integrable_weight : IntegrableOn (fun k => a k * exp (-A k)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg h.continuous_weight (fun _ hk => h.hasDerivAt_weight hk)
    (fun _ hk => h.weight_nonneg hk) h.tendsto_weight

/-- The integral with `coth = 1` is 1, whatever the damping law. To leading order a cold environment leaves the Hawking
temperature. -/
theorem outgoing_cold : ∫ k in Ioi (0 : ℝ), a k * exp (-A k) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg h.continuous_weight (fun _ hk => h.hasDerivAt_weight hk)
    (fun _ hk => h.weight_nonneg hk) h.tendsto_weight, h.zero]
  simp

theorem integrable_outgoing (hi : IntegrableOn (fun k => a k * exp (-A k) * (1 / k)) (Ioi 0)) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun k => a k * exp (-A k) * thermal (k / T)) (Ioi 0) := by
  have hb : IntegrableOn (fun k => a k * exp (-A k) + 2 * T * (a k * exp (-A k) * (1 / k))) (Ioi 0) :=
    h.integrable_weight.add (hi.const_mul _)
  have hm : Measurable fun k : ℝ => thermal (k / T) := by
    unfold thermal
    fun_prop
  refine Integrable.mono' hb (h.integrable_weight.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun k hk => ?_)
  have hx : 0 < k / T := div_pos hk hT
  have hw := h.weight_nonneg hk
  rw [Real.norm_of_nonneg (mul_nonneg hw (zero_le_one.trans (one_le_thermal hx)))]
  have e : a k * exp (-A k) + 2 * T * (a k * exp (-A k) * (1 / k)) = a k * exp (-A k) * (1 + 2 / (k / T)) := by
    have : k ≠ 0 := (mem_Ioi.1 hk).ne'
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (thermal_le hx) hw

/-- In this formula a warm environment never lowers the temperature below the cold value. -/
theorem one_le_outgoing (hi : IntegrableOn (fun k => a k * exp (-A k) * (1 / k)) (Ioi 0)) {T : ℝ} (hT : 0 < T) :
    1 ≤ outgoing A a T := by
  rw [← h.outgoing_cold]
  refine setIntegral_mono_on h.integrable_weight (h.integrable_outgoing hi hT) measurableSet_Ioi fun k hk => ?_
  exact le_mul_of_one_le_right (h.weight_nonneg hk) (one_le_thermal (div_pos hk hT))

theorem outgoing_le (hi : IntegrableOn (fun k => a k * exp (-A k) * (1 / k)) (Ioi 0)) {T : ℝ} (hT : 0 < T) :
    outgoing A a T ≤ 1 + 2 * T * mean A a := by
  have e : 1 + 2 * T * mean A a =
      ∫ k in Ioi (0 : ℝ), (a k * exp (-A k) + 2 * T * (a k * exp (-A k) * (1 / k))) := by
    rw [integral_add h.integrable_weight (hi.const_mul _), h.outgoing_cold, integral_const_mul, mean]
  rw [e]
  refine setIntegral_mono_on (h.integrable_outgoing hi hT) (h.integrable_weight.add (hi.const_mul _))
    measurableSet_Ioi fun k hk => ?_
  have hk' : k ≠ 0 := (mem_Ioi.1 hk).ne'
  calc a k * exp (-A k) * thermal (k / T) ≤ a k * exp (-A k) * (1 + 2 / (k / T)) :=
        mul_le_mul_of_nonneg_left (thermal_le (div_pos hk hT)) (h.weight_nonneg hk)
    _ = a k * exp (-A k) + 2 * T * (a k * exp (-A k) * (1 / k)) := by field_simp

theorem le_outgoing (hi : IntegrableOn (fun k => a k * exp (-A k) * (1 / k)) (Ioi 0)) {T : ℝ} (hT : 0 < T) :
    2 * T * mean A a ≤ outgoing A a T := by
  rw [mean, ← integral_const_mul]
  refine setIntegral_mono_on (hi.const_mul _) (h.integrable_outgoing hi hT) measurableSet_Ioi fun k hk => ?_
  have hk' : k ≠ 0 := (mem_Ioi.1 hk).ne'
  calc 2 * T * (a k * exp (-A k) * (1 / k)) = a k * exp (-A k) * (2 / (k / T)) := by field_simp
    _ ≤ a k * exp (-A k) * thermal (k / T) :=
        mul_le_mul_of_nonneg_left (le_thermal (div_pos hk hT)) (h.weight_nonneg hk)

/-- The ratio tends to 1 when the environment becomes cold. -/
theorem outgoing_tendsto_cold (hi : IntegrableOn (fun k => a k * exp (-A k) * (1 / k)) (Ioi 0)) :
    Tendsto (outgoing A a) (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun T : ℝ => 1 + 2 * T * mean A a) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun T : ℝ => 1 + 2 * T * mean A a) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT using h.one_le_outgoing hi hT
  · filter_upwards [self_mem_nhdsWithin] with T hT using h.outgoing_le hi hT

end Damping

/-- Damping at the rate `γ k²`. -/
theorem quadratic {γ : ℝ} (hγ : 0 < γ) : Damping (fun k => γ * k ^ 2) (fun k => 2 * γ * k) where
  start := by fun_prop
  zero := by simp
  deriv k _ := ((hasDerivAt_pow 2 k).const_mul γ).congr_deriv (by push_cast; ring)
  nonneg k hk := by
    have := mem_Ioi.1 hk
    positivity
  absorbed := (tendsto_pow_atTop two_ne_zero).const_mul_atTop hγ

theorem quadratic_integrand {γ k : ℝ} (hk : k ∈ Ioi (0 : ℝ)) :
    2 * γ * k * exp (-(γ * k ^ 2)) * (1 / k) = 2 * γ * exp (-γ * k ^ 2) := by
  have hk' : k ≠ 0 := (mem_Ioi.1 hk).ne'
  rw [neg_mul]
  field_simp

theorem quadratic_integrable {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun k => 2 * γ * k * exp (-(γ * k ^ 2)) * (1 / k)) (Ioi 0) :=
  (((integrable_exp_neg_mul_sq hγ).const_mul (2 * γ)).integrableOn).congr_fun
    (fun _ hk => (quadratic_integrand hk).symm) measurableSet_Ioi

theorem quadratic_mean {γ : ℝ} (hγ : 0 < γ) :
    mean (fun k => γ * k ^ 2) (fun k => 2 * γ * k) = √(π * γ) := by
  unfold mean
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hk => quadratic_integrand hk), integral_const_mul,
    integral_gaussian_Ioi]
  have e : π * γ = γ ^ 2 * (π / γ) := by field_simp
  rw [e, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]
  ring

/-- For `Γ k = γ k²` the outgoing sound has at least the larger of `T_H` and `T √(γ/π)`, and at most their sum.
Here `T_H = 1 / (2 π)`. -/
theorem quadratic_bounds {γ T : ℝ} (hγ : 0 < γ) (hT : 0 < T) :
    let out := 1 / (2 * π) * outgoing (fun k => γ * k ^ 2) (fun k => 2 * γ * k) T
    max (1 / (2 * π)) (T * √(γ / π)) ≤ out ∧ out ≤ 1 / (2 * π) + T * √(γ / π) := by
  have hs : √(π * γ) = π * √(γ / π) := by
    have e : π * γ = π ^ 2 * (γ / π) := by field_simp
    rw [e, Real.sqrt_mul (sq_nonneg π), Real.sqrt_sq pi_pos.le]
  have h1 := (quadratic hγ).one_le_outgoing (quadratic_integrable hγ) hT
  have h2 := (quadratic hγ).le_outgoing (quadratic_integrable hγ) hT
  have h3 := (quadratic hγ).outgoing_le (quadratic_integrable hγ) hT
  rw [quadratic_mean hγ, hs] at h2 h3
  have hp : 0 < 1 / (2 * π) := by positivity
  have e : T * √(γ / π) = 1 / (2 * π) * (2 * T * (π * √(γ / π))) := by field_simp
  refine ⟨max_le ?_ ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_left h1 hp.le
  · rw [e]
    exact mul_le_mul_of_nonneg_left h2 hp.le
  · rw [e]
    calc _ ≤ 1 / (2 * π) * (1 + 2 * T * (π * √(γ / π))) := mul_le_mul_of_nonneg_left h3 hp.le
      _ = _ := by ring

end SKEFTHawking.HotDampedHorizon
