import Mathlib

/-!
# A barrier argument for the fixed-proper-time ratio of the scalar loop

## Overview

For a scalar loop with dispersion `q + q²/M²` the ratio of the gradient to the
kinetic density at fixed proper time is `r(t) = 15 / (2 g(t))`,
`g(t) = ((21 t + 2) σ(t) − 1) / t`, where `t = 1/(s M²)` and `σ` is a ratio of
two moments of the weight `e^{−u − t u²}`. With `y = 1 − 2σ`, integration by
parts gives the first-order equation

  `4 t² y′ = t (1 − y)(3 − y) − y`.

This module proves, for any function `y` on `(0, ∞)` that satisfies this
equation, takes values in `(0, 1)`, and starts below the barrier, that
`barrierP t (y t) > 0` for all `t > 0` (`barrierP_pos`), and that this is
exactly the condition for `g` to be strictly decreasing
(`g_strictAntiOn`).

## Scope

The identification of `y` with the moment ratio, the differential equation,
and the behaviour near `t = 0` are hypotheses here. They are properties of the
moment integrals and are not proved in this module.
-/

namespace SKEFTHawking.RatioBarrier

/-- The barrier polynomial. `barrierP t y > 0` is equivalent to
    `y′ > 2 y / (t (21 t + 2))` along the flow. -/
def barrierP (t y : ℝ) : ℝ :=
  t * (21 * t + 2) * (1 - y) * (3 - y) - (29 * t + 2) * y

/-- Right-hand side of the flow `y′ = flow t y`. -/
noncomputable def flow (t y : ℝ) : ℝ := (t * (1 - y) * (3 - y) - y) / (4 * t ^ 2)

/-- On the zero set of the barrier the flow equals `2 y / (t (21 t + 2))`. -/
theorem flow_on_barrier {t y : ℝ} (ht : 0 < t) (h : barrierP t y = 0) :
    flow t y = 2 * y / (t * (21 * t + 2)) := by
  unfold barrierP at h
  unfold flow
  have h1 : (21 * t + 2) ≠ 0 := by positivity
  have ht' := ht.ne'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [h]

/-- Total derivative of the barrier along the flow, at a point of its zero
    set: it equals `y ((441 t + 10)/(21 t + 2) + 4 y)`. -/
theorem barrier_derivative_on_zero_set {t y : ℝ} (ht : 0 < t)
    (h : barrierP t y = 0) :
    ((42 * t + 2) * (1 - y) * (3 - y) - 29 * y)
        + (t * (21 * t + 2) * (2 * y - 4) - (29 * t + 2)) * flow t y
      = y * ((441 * t + 10) / (21 * t + 2) + 4 * y) := by
  rw [flow_on_barrier ht h]
  unfold barrierP at h
  have h1 : (21 * t + 2) ≠ 0 := by positivity
  have ht' := ht.ne'
  field_simp
  nlinarith [h]

/-- A function positive near zero whose derivative is positive wherever it
    vanishes stays positive. -/
theorem pos_of_pos_near_zero {φ φ' : ℝ → ℝ}
    (hd : ∀ t, 0 < t → HasDerivAt φ (φ' t) t)
    (hnear : ∃ ε, 0 < ε ∧ ∀ t, 0 < t → t < ε → 0 < φ t)
    (hcross : ∀ t, 0 < t → φ t = 0 → 0 < φ' t) :
    ∀ t, 0 < t → 0 < φ t := by
  obtain ⟨ε, hε, hnear⟩ := hnear
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hφ₁⟩ := hcon
  have hεt₁ : ε ≤ t₁ := by
    by_contra h
    push Not at h
    exact absurd (hnear t₁ ht₁ h) (not_lt.mpr hφ₁)
  -- the set of non-positive points in [ε/2, t₁]
  set A : Set ℝ := {t | t ∈ Set.Icc (ε / 2) t₁ ∧ φ t ≤ 0} with hA
  have hcont : ContinuousOn φ (Set.Icc (ε / 2) t₁) := fun t ht =>
    (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hAclosed : IsClosed A := by
    have : A = Set.Icc (ε / 2) t₁ ∩ φ ⁻¹' Set.Iic 0 := by
      ext t; simp [hA]
    rw [this]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAne : A.Nonempty := ⟨t₁, ⟨by linarith, le_refl _⟩, hφ₁⟩
  have hAbdd : BddBelow A := ⟨ε / 2, fun t ht => ht.1.1⟩
  set t₀ := sInf A with ht₀
  have ht₀A : t₀ ∈ A := hAclosed.csInf_mem hAne hAbdd
  have ht₀pos : 0 < t₀ := by linarith [ht₀A.1.1]
  have ht₀ε : ε ≤ t₀ := by
    by_contra h
    push Not at h
    exact absurd (hnear t₀ ht₀pos h) (not_lt.mpr ht₀A.2)
  -- φ is positive on [ε/2, t₀)
  have hbelow : ∀ t, ε / 2 ≤ t → t < t₀ → 0 < φ t := by
    intro t ht1 ht2
    by_contra h
    push Not at h
    have : t ∈ A := ⟨⟨ht1, by linarith [ht₀A.1.2]⟩, h⟩
    exact absurd (csInf_le hAbdd this) (not_le.mpr ht2)
  have hε2 : ε / 2 < t₀ := by linarith
  -- so φ t₀ = 0
  have hφ₀ : φ t₀ = 0 := by
    apply le_antisymm ht₀A.2
    by_contra hneg
    push Not at hneg
    have hev : ∀ᶠ t in nhds t₀, φ t < 0 :=
      (hd t₀ ht₀pos).continuousAt.eventually (gt_mem_nhds hneg)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set t := max (ε / 2) (t₀ - δ / 2) with ht
    have h1 : ε / 2 ≤ t := le_max_left _ _
    have h2 : t < t₀ := max_lt hε2 (by linarith)
    have h3 : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : t₀ - δ / 2 ≤ t := le_max_right _ _
        linarith
      · linarith
    exact absurd (hball h3) (not_lt.mpr (hbelow t h1 h2).le)
  -- but then φ' t₀ > 0 forces φ < 0 just to the left of t₀
  have hpos := hcross t₀ ht₀pos hφ₀
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hd t₀ ht₀pos)
  have hev : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, 0 < slope φ t₀ t :=
    hslope.eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set t := max (ε / 2) (t₀ - δ / 2) with ht
  have h1 : ε / 2 ≤ t := le_max_left _ _
  have h2 : t < t₀ := max_lt hε2 (by linarith)
  have h3 : dist t t₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : t₀ - δ / 2 ≤ t := le_max_right _ _
      linarith
    · linarith
  have hsl := hball h3 (by simpa using h2.ne)
  rw [slope_def_field, hφ₀, sub_zero] at hsl
  have hneg : φ t < 0 := by
    by_contra hge
    push Not at hge
    have : φ t / (t - t₀) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge (by linarith)
    linarith
  exact absurd (hbelow t h1 h2) (not_lt.mpr hneg.le)

/-- Along a solution of the flow that stays positive and starts below the
    barrier, the barrier polynomial is positive for all `t > 0`. -/
theorem barrierP_pos {y : ℝ → ℝ}
    (hy : ∀ t, 0 < t → HasDerivAt y (flow t (y t)) t)
    (hy0 : ∀ t, 0 < t → 0 < y t)
    (hnear : ∃ ε, 0 < ε ∧ ∀ t, 0 < t → t < ε → 0 < barrierP t (y t)) :
    ∀ t, 0 < t → 0 < barrierP t (y t) := by
  refine pos_of_pos_near_zero (φ := fun t => barrierP t (y t))
    (φ' := fun t => ((42 * t + 2) * (1 - y t) * (3 - y t) - 29 * y t)
        + (t * (21 * t + 2) * (2 * y t - 4) - (29 * t + 2)) * flow t (y t))
    ?_ hnear ?_
  · intro t ht
    have h := hy t ht
    have hid : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
    have h21 : HasDerivAt (fun t : ℝ => 21 * t + 2) 21 t := by
      simpa using (hid.const_mul 21).add_const 2
    have h29 : HasDerivAt (fun t : ℝ => 29 * t + 2) 29 t := by
      simpa using (hid.const_mul 29).add_const 2
    have h1y : HasDerivAt (fun t : ℝ => 1 - y t) (-flow t (y t)) t := by
      simpa using h.const_sub 1
    have h3y : HasDerivAt (fun t : ℝ => 3 - y t) (-flow t (y t)) t := by
      simpa using h.const_sub 3
    have := (((hid.mul h21).mul h1y).mul h3y).sub (h29.mul h)
    unfold barrierP
    convert this using 1
    simp only [Pi.mul_apply]
    ring
  · intro t ht h0
    have hbd : (fun t => barrierP t (y t)) t = 0 := h0
    simp only at hbd
    rw [barrier_derivative_on_zero_set ht hbd]
    have h1 : 0 < (441 * t + 10) / (21 * t + 2) := by positivity
    have hyt := hy0 t ht
    exact mul_pos hyt (by linarith)

/-- The function whose reciprocal is, up to the factor `15/2`, the
    fixed-proper-time ratio. -/
noncomputable def gFun (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((21 * t + 2) * ((1 - y t) / 2) - 1) / t

/-- Derivative of `gFun` along the flow: `−barrierP / (8 t³)`. -/
theorem gFun_hasDerivAt {y : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hy : HasDerivAt y (flow t (y t)) t) :
    HasDerivAt (gFun y) (-(barrierP t (y t)) / (8 * t ^ 3)) t := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
  have h21 : HasDerivAt (fun t : ℝ => 21 * t + 2) 21 t := by
    simpa using (hid.const_mul 21).add_const 2
  have hσ : HasDerivAt (fun t : ℝ => (1 - y t) / 2) (-flow t (y t) / 2) t := by
    simpa using (hy.const_sub 1).div_const 2
  have hnum := ((h21.mul hσ).sub_const 1)
  have := hnum.div hid ht.ne'
  unfold gFun
  convert this using 1
  simp only [Pi.mul_apply]
  unfold barrierP flow
  have ht' := ht.ne'
  field_simp
  ring

/-- Along a positive solution of the flow that starts below the barrier,
    `gFun` is strictly decreasing on `(0, ∞)`, so the fixed-proper-time ratio
    `15 / (2 gFun)` is strictly increasing wherever `gFun` is positive. -/
theorem gFun_strictAntiOn {y : ℝ → ℝ}
    (hy : ∀ t, 0 < t → HasDerivAt y (flow t (y t)) t)
    (hy0 : ∀ t, 0 < t → 0 < y t)
    (hnear : ∃ ε, 0 < ε ∧ ∀ t, 0 < t → t < ε → 0 < barrierP t (y t)) :
    StrictAntiOn (gFun y) (Set.Ioi 0) := by
  have hP := barrierP_pos hy hy0 hnear
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro t ht
    exact (gFun_hasDerivAt ht (hy t ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(gFun_hasDerivAt ht (hy t ht)).deriv]
    have ht0 : (0 : ℝ) < t := ht
    have h8 : 0 < 8 * t ^ 3 := by positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hP t ht)) h8

end SKEFTHawking.RatioBarrier
