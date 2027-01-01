import SKEFTHawking.PhononWaveEquation
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# The thermal limit of the correlator at a sonic horizon

`hawkingTemp κ = κ / 2π` is a definition in `Basic.lean`. This file proves that `κ / 2π` is the
temperature, at a distant detector at late time, of the part of the sound that runs against the flow
(`PhononWaveEquation.mover v c (-1)`), when `κ` is the derivative of `v - c` at the horizon.

## The hypothesis on the state

`W (x, x')` is the initial correlator of the space derivative of the part of the field that runs
against the flow, without its constant factor. For a massless field the factor is `-1 / 4π` for one
mover, and the whole field has twice that. The only hypothesis on `W` is `ShortDistance W h`: near
the horizon `h` it has the singularity `1 / (x - x')²` of the ground state. An observer who sees
nothing special at the horizon finds this for every smooth state. It is an assumption about the
state and not derived here. `W = 1 / (x - x')² + B` with `B` bounded near the horizon satisfies it
(`shortDistance_of_bounded`), and so do weaker singularities of `B`, for instance logarithmic ones.
The thermal function does not occur in any hypothesis.

## Main results

* `correlator_tendsto_thermal`: with the starting point `φ (U)`, `U = -exp (-κ u) / κ`, `φ`
  continuously differentiable at `0` and `φ' 0 ≠ 0`, the correlator at the detector at fixed
  separation `s ≠ 0` tends to `κ² / (4 sinh² (κ s / 2))`.
* `correlator_tendsto_thermal_of_flow`, `correlator_tendsto_thermal_of_rays`: the same limit
  directly from the flow `dx/dt = w (x)`. One derivative of `w` at the horizon is enough.
* `exists_rayMap`, `exists_rayMap_of_holder`, `exists_rayMap_of_contDiffOn`: the map `φ` exists if
  `1 / w - 1 / (κ (x - h))` is integrable up to the horizon, in particular for `w` in `C^{1,α}` or
  `C²`. `logFlow_control`: for `w` in `C¹` only, `φ' 0` can be zero. The thermal limit does not
  need `φ' 0 ≠ 0` (`logFlow_thermal`).
* `thermalFunction_period_iff`: the imaginary periods of the limit are the multiples of `2π / κ`.
* `isKMS_thermalCorrelator_iff`: the limit satisfies the KMS condition at `β > 0` exactly when
  `β = 1 / hawkingTemp κ`.
* `GradientHorizon`, `GradientHorizon.correlator_tendsto`, `expFlow_thermal`: a horizon whose
  surface gravity is the gradient of `v - c`, the limit for it, and an explicit flow for every
  `κ > 0`.
* `exists_ray`, `exists_ray_left`: the rays from the neighbourhood of the horizon to the detector
  exist for every arrival time, since `1 / w` is not integrable at the horizon.
  `GradientHorizon.exists_start_tendsto` is the limit without a hypothesis on rays. Both theorems
  on `GradientHorizon` ask for the short-distance form on the side of the detector only
  (`ShortDistanceOn`).
* `mover_solves_outside`, `mover_ray`, `mover_detector`: the waves `PhononWaveEquation.mover` that
  run against the flow solve the wave equation outside the horizon, are constant along the rays, and
  give `detectorCorrelator` its form.

The mode version and the Planck occupation are in `HawkingModeRatio`.

## Scope

The field has two parts, and only the one that runs against the flow is treated. The waves that run
with the flow also reach the detector. They do not come from the horizon, and nothing is said here
about them or about correlations between the two parts. So the result is not that the whole signal
at the detector is thermal.

The wave equation is used at all distances down to zero. A fluid has dispersion at the healing
length, which changes the rays near the horizon; this is not covered. The wave equation is that of
the 1+1 acoustic metric, in which nothing is scattered. If the impedance `W ρ / c` of the channel
varies, the fluid reflects part of the wave on the way out (`PhononWaveEquation.mover_fluid`), which
changes the flux and is not treated here. The detector is at a finite distance from the horizon, and
the limit is that of late time. The step from the classical waves of `mover_detector` to the
correlator of the quantum field is the definition `detectorCorrelator`. Nothing is said about an
experiment.

## Sources

S. W. Hawking, Nature 248, 30 (1974) and Commun. Math. Phys. 43, 199 (1975). W. G. Unruh, Phys. Rev.
Lett. 46, 1351 (1981), for sound. K. Fredenhagen and R. Haag, Commun. Math. Phys. 127, 273 (1990),
for general states with the short-distance form. Cited from memory; the proofs do not rely on them.
No novelty is claimed.
-/

noncomputable section

namespace SKEFTHawking.HawkingThermalLimit

open Filter Topology Set

/-! ## The late-time correlator -/

/-- The regular coordinate `U = -exp (-κ u) / κ` as a function of the arrival time `u`. -/
def horizonCoord (κ u : ℝ) : ℝ := -Real.exp (-(κ * u)) / κ

/-- The thermal correlator `κ² / (4 sinh² (κ s / 2))` at time separation `s`. -/
def thermalCorrelator (κ s : ℝ) : ℝ := κ ^ 2 / (4 * Real.sinh (κ * s / 2) ^ 2)

/-- Correlator at the detector, at the times `u` and `u'`, of the time derivative of the part of the
field that runs against the flow. The wave that arrives at time `u` started at `X u`, and `W` is the
initial correlator of the space derivative of the same part. Its constant factor is left out:
`-1 / 4π` for one mover of a massless field (the whole field has twice that). The part that runs
with the flow is not included. -/
def detectorCorrelator (X : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (u u' : ℝ) : ℝ :=
  deriv X u * deriv X u' * W (X u) (X u')

/-- The hypothesis on the state: at short distance near `h` the correlator is that of the ground
state, `(x - x')² W(x, x') → 1` as `x, x' → h` with `x ≠ x'`. -/
def ShortDistance (W : ℝ → ℝ → ℝ) (h : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * W p.1 p.2) (𝓝[{p | p.1 ≠ p.2}] (h, h)) (𝓝 1)

/-- The short-distance form for points of `S` only, for instance the points on the side of the
detector. -/
def ShortDistanceOn (W : ℝ → ℝ → ℝ) (S : Set ℝ) (h : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * W p.1 p.2)
    (𝓝[{p | p.1 ≠ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S}] (h, h)) (𝓝 1)

/-- The two-sided form implies the form on every set. -/
theorem ShortDistance.on {W : ℝ → ℝ → ℝ} {h : ℝ} (hW : ShortDistance W h) (S : Set ℝ) :
    ShortDistanceOn W S h :=
  hW.mono_left (nhdsWithin_mono _ fun _ hp ↦ hp.1)

/-- A correlator with the short-distance form on `S` agrees on `S` with one that has the two-sided
form. -/
private theorem ShortDistanceOn.exists_extension {W : ℝ → ℝ → ℝ} {S : Set ℝ} {h : ℝ}
    (hW : ShortDistanceOn W S h) :
    ∃ W' : ℝ → ℝ → ℝ, ShortDistance W' h ∧ ∀ x ∈ S, ∀ x' ∈ S, W' x x' = W x x' := by
  classical
  refine ⟨fun x x' ↦ if x ∈ S ∧ x' ∈ S then W x x' else 1 / (x - x') ^ 2, fun V hV ↦ ?_,
    fun x hx x' hx' ↦ ite_eq_left ⟨hx, hx'⟩⟩
  have h₁ := eventually_nhdsWithin_iff.mp (hW.eventually hV)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [h₁] with p hp hne
  have hne' : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hne
  by_cases hS : p.1 ∈ S ∧ p.2 ∈ S
  · have h₂ := hp ⟨hne, hS⟩
    simp only [hS, and_self, ite_true]
    exact h₂
  · simp only [hS, ite_false]
    rw [mul_one_div, div_self (pow_ne_zero 2 hne')]
    exact mem_of_mem_nhds hV

/-- `W = 1 / (x - x')² + B` with `B` bounded near the horizon satisfies `ShortDistance`. -/
theorem shortDistance_of_bounded {B : ℝ → ℝ → ℝ} {h C : ℝ}
    (hB : ∀ᶠ p : ℝ × ℝ in 𝓝 (h, h), |B p.1 p.2| ≤ C) :
    ShortDistance (fun x x' ↦ 1 / (x - x') ^ 2 + B x x') h := by
  have h₀ : Tendsto (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * C) (𝓝 (h, h)) (𝓝 0) := by
    have : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * C := by fun_prop
    simpa using this.tendsto (h, h)
  have h₁ : Tendsto (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * B p.1 p.2) (𝓝 (h, h)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h₀
    filter_upwards [hB] with p hp
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)
  have h₂ := (h₁.mono_left (nhdsWithin_le_nhds (s := {p : ℝ × ℝ | p.1 ≠ p.2}))).const_add 1
  rw [add_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  field_simp

private theorem thermal_eq (κ s : ℝ) :
    κ ^ 2 * (Real.exp (-(κ * s)) / (Real.exp (-(κ * s)) - 1) ^ 2) = thermalCorrelator κ s := by
  have h₁ : Real.exp (-(κ * s)) = Real.exp (-(κ * s / 2)) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h₂ : Real.exp (κ * s / 2) * Real.exp (-(κ * s / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h₃ : (Real.exp (-(κ * s)) - 1) ^ 2 =
      Real.exp (-(κ * s)) * (4 * Real.sinh (κ * s / 2) ^ 2) := by
    rw [Real.sinh_eq, h₁]
    linear_combination (-(Real.exp (κ * s / 2) * Real.exp (-(κ * s / 2))) - 1 +
      2 * Real.exp (-(κ * s / 2)) ^ 2) * h₂
  rw [h₃, thermalCorrelator, div_mul_eq_div_div, div_self (Real.exp_pos _).ne', mul_one_div]

/-- Exponential approach to a limit from its logarithmic derivative. -/
private theorem ratio_tendsto {X : ℝ → ℝ} {h κ : ℝ} (s : ℝ)
    (hd : ∀ᶠ u in atTop, DifferentiableAt ℝ X u) (hne : ∀ᶠ u in atTop, X u ≠ h)
    (hr : Tendsto (fun u ↦ deriv X u / (X u - h)) atTop (𝓝 (-κ))) :
    Tendsto (fun u ↦ (X u - h) / (X (u - s) - h)) atTop (𝓝 (Real.exp (-(κ * s)))) := by
  have hs : Tendsto (fun u : ℝ ↦ u - s) atTop atTop :=
    tendsto_atTop_add_const_right _ (-s) tendsto_id
  -- the logarithm changes by `-κ s` in the limit
  have hlog : Tendsto (fun u ↦ Real.log (X u - h) - Real.log (X (u - s) - h)) atTop
      (𝓝 (-(κ * s))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (|s| + 1) := by positivity
    obtain ⟨T, hT⟩ := ((hd.and hne).and (Metric.tendsto_nhds.mp hr _ hδ)).exists_forall_of_atTop
    refine ⟨T + |s|, fun u hu ↦ ?_⟩
    have h₁ : u ∈ Ici T := by
      have := abs_nonneg s
      simp only [mem_Ici]
      linarith
    have h₂ : u - s ∈ Ici T := by
      have := le_abs_self s
      simp only [mem_Ici]
      linarith
    have hm := (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v ↦ Real.log (X v - h) + κ * v) (f' := fun v ↦ deriv X v / (X v - h) + κ)
      (C := ε / (|s| + 1)) (fun v hv ↦ ?_) (fun v hv ↦ ?_) h₂ h₁
    · rw [Real.dist_eq]
      have e : Real.log (X u - h) - Real.log (X (u - s) - h) - -(κ * s) =
          Real.log (X u - h) + κ * u - (Real.log (X (u - s) - h) + κ * (u - s)) := by ring
      rw [e]
      refine lt_of_le_of_lt hm ?_
      rw [sub_sub_cancel, Real.norm_eq_abs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg s]
    · obtain ⟨⟨a, b⟩, -⟩ := hT v hv
      have h₃ := ((a.hasDerivAt.sub_const h).log (sub_ne_zero.mpr b)).add
        ((hasDerivAt_id' v).const_mul κ)
      rw [mul_one] at h₃
      exact h₃.hasDerivWithinAt
    · have h₄ := (hT v hv).2
      rw [Real.dist_eq, sub_neg_eq_add] at h₄
      exact h₄.le
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  refine hexp.congr' ?_
  obtain ⟨T, hT⟩ := (hd.and hne).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (T + |s|)] with u hu
  have h₁ : T ≤ u := by linarith [abs_nonneg s]
  have h₂ : T ≤ u - s := by linarith [le_abs_self s]
  have n₁ := sub_ne_zero.mpr (hT u h₁).2
  have n₂ := sub_ne_zero.mpr (hT _ h₂).2
  have hpos : 0 < (X u - h) / (X (u - s) - h) := by
    have hsub : uIcc (u - s) u ⊆ Ici T := fun v hv ↦ (le_min h₂ h₁).trans hv.1
    have hc : ContinuousOn (fun v ↦ X v - h) (uIcc (u - s) u) := fun v hv ↦
      ((hT v (hsub hv)).1.continuousAt.sub continuousAt_const).continuousWithinAt
    have h₃ : (0 : ℝ) ∉ uIcc (X (u - s) - h) (X u - h) := fun h₀ ↦ by
      obtain ⟨v, hv, e⟩ := intermediate_value_uIcc hc h₀
      exact (hT v (hsub hv)).2 (sub_eq_zero.mp e)
    rw [mem_uIcc, not_or, not_and_or, not_and_or, not_le, not_le, not_le, not_le] at h₃
    rcases h₃.1 with a | a
    · rcases h₃.2 with b | b
      · exact div_pos b a
      · exact absurd a (not_lt.mpr b.le)
    · rcases h₃.2 with b | b
      · exact absurd a (not_lt.mpr b.le)
      · exact div_pos_of_neg_of_neg a b
  rw [Function.comp_apply, ← Real.log_div n₁ n₂, Real.exp_log hpos]

/-- The general form behind the two theorems below. If the starting point `X u` tends to `h`
without reaching it and `X' / (X - h) → -κ`, the detector correlator at fixed separation `s ≠ 0`
tends to the thermal one. -/
theorem correlator_tendsto_of_logDeriv {X : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {h κ s : ℝ} (hκ : κ ≠ 0)
    (hs : s ≠ 0) (hW : ShortDistance W h) (hX : Tendsto X atTop (𝓝 h))
    (hd : ∀ᶠ u in atTop, DifferentiableAt ℝ X u) (hne : ∀ᶠ u in atTop, X u ≠ h)
    (hr : Tendsto (fun u ↦ deriv X u / (X u - h)) atTop (𝓝 (-κ))) :
    Tendsto (fun u ↦ detectorCorrelator X W u (u - s)) atTop (𝓝 (thermalCorrelator κ s)) := by
  have hsh : Tendsto (fun u : ℝ ↦ u - s) atTop atTop :=
    tendsto_atTop_add_const_right _ (-s) tendsto_id
  have hq := ratio_tendsto s hd hne hr
  have hr₁ : Real.exp (-(κ * s)) ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff, neg_eq_zero]
    exact mul_ne_zero hκ hs
  have hr₂ := sub_ne_zero.mpr hr₁
  have hq₁ := hq.eventually_ne hr₁
  have hne' := hsh.eventually hne
  have hpair : Tendsto (fun u ↦ (X u, X (u - s))) atTop (𝓝[{p | p.1 ≠ p.2}] (h, h)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hX.prodMk_nhds (hX.comp hsh), ?_⟩
    filter_upwards [hq₁, hne'] with u h₁ h₂ h₃
    refine h₁ ?_
    rw [show X u = X (u - s) from h₃, div_self (sub_ne_zero.mpr h₂)]
  have hlim := ((hr.mul (hr.comp hsh)).mul
    (hq.div ((hq.sub_const 1).pow 2) (pow_ne_zero 2 hr₂))).mul (hW.comp hpair)
  have e : -κ * -κ * (Real.exp (-(κ * s)) / (Real.exp (-(κ * s)) - 1) ^ 2) * 1 =
      thermalCorrelator κ s := by
    rw [← thermal_eq]
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [hne, hne', hq₁] with u h₁ h₂ h₃
  have n₁ := sub_ne_zero.mpr h₁
  have n₂ := sub_ne_zero.mpr h₂
  have n₃ : X u - h - (X (u - s) - h) ≠ 0 := fun h₀ ↦ h₃ (by
    rw [sub_eq_zero.mp h₀, div_self n₂])
  simp only [Function.comp_apply, Pi.div_apply, detectorCorrelator]
  rw [show X u - X (u - s) = X u - h - (X (u - s) - h) by ring]
  generalize W (X u) (X (u - s)) = w
  generalize deriv X u = a
  generalize deriv X (u - s) = b
  generalize X u - h = z at *
  generalize X (u - s) - h = z' at *
  have n₄ : z / z' - 1 ≠ 0 := sub_ne_zero.mpr h₃
  rw [div_sub_one n₂]
  field_simp

/-- The regular coordinate runs with unit speed in `exp (-κ u)`. -/
theorem hasDerivAt_horizonCoord {κ : ℝ} (hκ : κ ≠ 0) (u : ℝ) :
    HasDerivAt (horizonCoord κ) (Real.exp (-(κ * u))) u := by
  have h := ((((hasDerivAt_id' u).const_mul κ).fun_neg).exp.fun_neg).div_const κ
  refine h.congr_deriv ?_
  field_simp

/-- `U` is negative and tends to `0` at late time. -/
theorem horizonCoord_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (horizonCoord κ) atTop (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun u ↦ ?_⟩
  · have h₁ : Tendsto (fun u : ℝ ↦ Real.exp (-(κ * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
    have h₂ := (h₁.neg).div_const κ
    rwa [neg_zero, zero_div] at h₂
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) hκ

/-- The identity between exponentials behind the thermal form: the ground state correlator
`1 / (U - U')²` in the coordinate `U` is the thermal one in the arrival time. -/
theorem horizonCoord_identity {κ : ℝ} (hκ : κ ≠ 0) (u u' : ℝ) :
    deriv (horizonCoord κ) u * deriv (horizonCoord κ) u' /
      (horizonCoord κ u - horizonCoord κ u') ^ 2 = thermalCorrelator κ (u - u') := by
  rw [(hasDerivAt_horizonCoord hκ u).deriv, (hasDerivAt_horizonCoord hκ u').deriv, ← thermal_eq]
  have h : Real.exp (-(κ * u)) = Real.exp (-(κ * (u - u'))) * Real.exp (-(κ * u')) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h' := (Real.exp_pos (-(κ * u'))).ne'
  unfold horizonCoord
  rw [h]
  generalize Real.exp (-(κ * (u - u'))) = r
  generalize Real.exp (-(κ * u')) = b at *
  rw [show -(r * b) / κ - -b / κ = -(r - 1) * (b / κ) by ring, mul_pow, neg_sq,
    show r * b * b = r * b ^ 2 by ring, div_pow]
  by_cases h₁ : r - 1 = 0
  · simp [h₁]
  · field_simp

private theorem contDiffAt_deriv {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 1 φ 0) :
    (∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ y) ∧ ContinuousAt (deriv φ) 0 := by
  constructor
  · filter_upwards [hφ.eventually (by simp)] with y hy
    exact hy.differentiableAt one_ne_zero
  · have h : ContDiffAt ℝ 0 (fderiv ℝ φ) 0 := hφ.fderiv_right (by norm_num)
    exact h.continuousAt.clm_apply continuousAt_const

/-- **The late-time correlator is thermal.** Let the wave that reaches the detector at time `u`
start at `φ (U)` with `U = -exp (-κ u) / κ`, where `φ` is continuously differentiable near `0` with
`φ' 0 ≠ 0`, and let the initial correlator `W` of the derivative of the field have the
short-distance form of the ground state at the horizon `φ 0`. Then the correlator at the detector at
fixed separation `s ≠ 0` tends to `κ² / (4 sinh² (κ s / 2))`. Nothing else about the state or about
`φ` enters. -/
theorem correlator_tendsto_thermal {φ : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {κ s : ℝ} (hκ : 0 < κ)
    (hs : s ≠ 0) (hφ : ContDiffAt ℝ 1 φ 0) (hφ' : deriv φ 0 ≠ 0) (hW : ShortDistance W (φ 0)) :
    Tendsto (fun u ↦ deriv φ (horizonCoord κ u) * deriv φ (horizonCoord κ (u - s)) *
        (deriv (horizonCoord κ) u * deriv (horizonCoord κ) (u - s)) *
        W (φ (horizonCoord κ u)) (φ (horizonCoord κ (u - s)))) atTop
      (𝓝 (thermalCorrelator κ s)) := by
  obtain ⟨hd, hc⟩ := contDiffAt_deriv hφ
  have hU := horizonCoord_tendsto hκ
  have hU₀ : Tendsto (horizonCoord κ) atTop (𝓝 0) := hU.mono_right nhdsWithin_le_nhds
  have hsh : Tendsto (fun u : ℝ ↦ u - s) atTop atTop :=
    tendsto_atTop_add_const_right _ (-s) tendsto_id
  have hder : ∀ᶠ u in atTop, HasDerivAt (φ ∘ horizonCoord κ)
      (deriv φ (horizonCoord κ u) * deriv (horizonCoord κ) u) u := by
    filter_upwards [hU₀.eventually hd] with u hu
    rw [(hasDerivAt_horizonCoord hκ.ne' u).deriv]
    exact hu.hasDerivAt.comp u (hasDerivAt_horizonCoord hκ.ne' u)
  have hsl : Tendsto (fun u ↦ slope φ 0 (horizonCoord κ u)) atTop (𝓝 (deriv φ 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hφ.differentiableAt one_ne_zero).hasDerivAt).comp
      (hU.mono_right (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h))
  have key := correlator_tendsto_of_logDeriv (X := φ ∘ horizonCoord κ) (W := W) (h := φ 0) hκ.ne' hs
    hW (hφ.continuousAt.tendsto.comp hU₀) (hder.mono fun u hu ↦ hu.differentiableAt) ?_ ?_
  · refine key.congr' ?_
    filter_upwards [hder, hsh.eventually hder] with u h₁ h₂
    rw [detectorCorrelator, h₁.deriv, h₂.deriv]
    simp only [Function.comp_apply]
    ring
  · filter_upwards [hsl.eventually_ne hφ'] with u hu h₀
    exact hu (by simp [slope_def_field, show φ (horizonCoord κ u) = φ 0 from h₀])
  · have h₁ := ((hc.tendsto.comp hU₀).div hsl hφ').const_mul (-κ)
    rw [div_self hφ', mul_one] at h₁
    refine h₁.congr' ?_
    filter_upwards [hder, hsl.eventually_ne hφ'] with u h₂ h₃
    have hn : horizonCoord κ u ≠ 0 :=
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) hκ).ne
    have h₄ : φ (horizonCoord κ u) - φ 0 ≠ 0 := fun h₀ ↦ h₃ (by simp [slope_def_field, h₀])
    have h₅ : deriv (horizonCoord κ) u = -κ * horizonCoord κ u := by
      rw [(hasDerivAt_horizonCoord hκ.ne' u).deriv, horizonCoord]
      field_simp
    rw [h₂.deriv, h₅]
    simp only [Function.comp_apply, Pi.div_apply, slope_def_field, sub_zero]
    field_simp

/-- The map `φ U = U + U²` and the state `1 / (x - x')² + cos x cos x'` satisfy the hypotheses of
`correlator_tendsto_thermal`. -/
example : ContDiffAt ℝ 1 (fun U : ℝ ↦ U + U ^ 2) 0 ∧ deriv (fun U : ℝ ↦ U + U ^ 2) 0 ≠ 0 ∧
    ShortDistance (fun x x' ↦ 1 / (x - x') ^ 2 + Real.cos x * Real.cos x')
      ((fun U : ℝ ↦ U + U ^ 2) 0) := by
  have h := (hasDerivAt_id' (0 : ℝ)).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)
  refine ⟨(contDiff_id.add (contDiff_id.pow 2)).contDiffAt, ?_, ?_⟩
  · rw [h.deriv]
    norm_num
  · refine shortDistance_of_bounded (C := 1) (.of_forall fun p ↦ ?_)
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)

/-- **The same limit from the flow, with less regularity.** Let the starting point `X u` obey
`X' = -w (X)`, stay in a set `S`, and tend to `h` without reaching it. If `w h = 0` and `w` has the
derivative `κ ≠ 0` at `h` within `S`, the correlator at the detector tends to the thermal one. No
second derivative of `w`, and no map `φ`, is needed. -/
theorem correlator_tendsto_thermal_of_flow {w X : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {S : Set ℝ} {h κ s : ℝ}
    (hκ : κ ≠ 0) (hs : s ≠ 0) (hw : HasDerivWithinAt w κ S h) (h₀ : w h = 0)
    (hX : ∀ᶠ u in atTop, HasDerivAt X (-w (X u)) u) (hS : ∀ᶠ u in atTop, X u ∈ S \ {h})
    (hlim : Tendsto X atTop (𝓝 h)) (hW : ShortDistance W h) :
    Tendsto (fun u ↦ detectorCorrelator X W u (u - s)) atTop (𝓝 (thermalCorrelator κ s)) := by
  refine correlator_tendsto_of_logDeriv hκ hs hW hlim (hX.mono fun u hu ↦ hu.differentiableAt)
    (hS.mono fun u hu ↦ hu.2) ?_
  have h₁ := ((hasDerivWithinAt_iff_tendsto_slope.mp hw).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim, hS⟩)).neg
  refine h₁.congr' ?_
  filter_upwards [hX] with u hu
  rw [hu.deriv, Function.comp_apply, slope_def_field, h₀, sub_zero, neg_div]

/-! ## The temperature -/

/-- The thermal correlator at complex time. -/
def thermalFunction (κ : ℝ) (z : ℂ) : ℂ := (κ : ℂ) ^ 2 / (4 * Complex.sinh (κ * z / 2) ^ 2)

/-- On the real axis `thermalFunction` is `thermalCorrelator`. -/
theorem thermalFunction_ofReal (κ s : ℝ) : thermalFunction κ s = (thermalCorrelator κ s : ℂ) := by
  simp [thermalFunction, thermalCorrelator]

private theorem sinh_eq_zero_re {z : ℂ} (h : Complex.sinh z = 0) :
    z.re = 0 ∧ Real.sin z.im = 0 := by
  have h₁ : Complex.sinh z = Complex.sinh z.re * Complex.cos z.im +
      Complex.cosh z.re * Complex.sin z.im * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    ring
  rw [h₁] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero, mul_one, add_zero,
    zero_add] at hr hi
  have hs : Real.sin z.im = 0 := (mul_eq_zero.mp hi).resolve_left (Real.cosh_pos _).ne'
  refine ⟨?_, hs⟩
  have hc : Real.cos z.im ≠ 0 := fun h₀ ↦ by
    have := Real.sin_sq_add_cos_sq z.im
    rw [hs, h₀] at this
    norm_num at this
  exact Real.sinh_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hc)

private theorem thermalFunction_den (κ : ℝ) (z : ℂ) :
    4 * Complex.sinh (κ * z / 2) ^ 2 = 2 * Complex.cosh (κ * z) - 2 := by
  have h := Complex.cosh_two_mul (κ * z / 2)
  rw [Complex.cosh_sq, mul_div_cancel₀ _ two_ne_zero] at h
  rw [h]
  ring

private theorem cosh_shift (κ τ : ℝ) (z : ℂ) : Complex.cosh (κ * (z + τ * Complex.I)) =
    Complex.cosh (κ * z) * Real.cos (κ * τ) +
      Complex.sinh (κ * z) * Real.sin (κ * τ) * Complex.I := by
  rw [show (κ : ℂ) * (z + τ * Complex.I) = κ * z + ((κ * τ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.ofReal_cos,
    Complex.ofReal_sin]
  ring

private theorem thermalFunction_shift {κ τ : ℝ} (h : Real.cos (κ * τ) = 1) (z : ℂ) :
    thermalFunction κ (z + τ * Complex.I) = thermalFunction κ z := by
  have hs : Real.sin (κ * τ) = 0 := by
    have := Real.sin_sq_add_cos_sq (κ * τ)
    rw [h] at this
    nlinarith
  rw [thermalFunction, thermalFunction, thermalFunction_den, thermalFunction_den, cosh_shift, h, hs]
  simp

/-- **The imaginary periods of the thermal correlator** are exactly the multiples of `2π / κ`. Only
real nonzero times are used, so the value at the pole plays no role. In particular `2π / κ` is the
smallest positive one. -/
theorem thermalFunction_period_iff {κ : ℝ} (hκ : 0 < κ) (τ : ℝ) :
    (∀ s : ℝ, s ≠ 0 → thermalFunction κ (s + τ * Complex.I) = thermalFunction κ s) ↔
      ∃ n : ℤ, τ = n * (2 * Real.pi / κ) := by
  constructor
  · intro h
    have h₁ := h 1 one_ne_zero
    have hk : (κ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hκ 2).ne'
    rw [thermalFunction, thermalFunction, thermalFunction_den, thermalFunction_den, cosh_shift,
      div_eq_mul_inv, div_eq_mul_inv] at h₁
    have h₁' := inv_injective (mul_left_cancel₀ hk h₁)
    rw [sub_left_inj, mul_right_inj' two_ne_zero] at h₁'
    have h₂ := congrArg Complex.re h₁'
    rw [Complex.ofReal_one, mul_one, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.ofReal_re] at h₂
    have h₃ : Real.cos (κ * τ) = 1 := by
      have := Real.cosh_pos κ
      exact mul_left_cancel₀ this.ne' (by rw [h₂, mul_one])
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h₃
    refine ⟨n, ?_⟩
    field_simp
    linarith
  · rintro ⟨n, rfl⟩ s -
    refine thermalFunction_shift ?_ _
    rw [show κ * (n * (2 * Real.pi / κ)) = n * (2 * Real.pi) by field_simp]
    exact Real.cos_int_mul_two_pi n

/-- **KMS condition** at inverse temperature `β` for the correlator `W (t) = ⟨A (t) A (0)⟩` of a
stationary state, at separations `t ≠ 0`: one function `G`, holomorphic in the open strip
`0 < Im z < β` and continuous up to its edges away from the two coincidence points `0` and `iβ`, has
the boundary values `⟨A (0) A (t)⟩ = W (-t)` on the real axis and `⟨A (t) A (0)⟩ = W (t)` on the
line `Im z = β`. The holomorphic interior is part of the condition, so it is stronger than
periodicity. The prescription at the coincidence points is not part of it.

Limits: boundedness of `G` in the strip, which the usual definition contains, is not required. The
correlator `thermalCorrelator κ` is even in `t`, so the result below does not test which edge
carries `W (t)` and which `W (-t)`. Only the two-point function is treated, not the state as a
whole. -/
def IsKMS (β : ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.im ∧ z.im < β} ∧
    ContinuousOn G ({z | 0 ≤ z.im ∧ z.im ≤ β} \ {0, β * Complex.I}) ∧
    (∀ t : ℝ, t ≠ 0 → G t = W (-t)) ∧ ∀ t : ℝ, t ≠ 0 → G (t + β * Complex.I) = W t

section Edge

open Complex

private theorem rect_zero {H : ℂ → ℂ} {U : Set ℂ} (hc : ContinuousOn H U)
    (hp : DifferentiableOn ℂ H (U ∩ {z | 0 < z.im}))
    (hn : DifferentiableOn ℂ H (U ∩ {z | z.im < 0}))
    {z w : ℂ} (h : Rectangle z w ⊆ U) :
    (∫ x : ℝ in z.re..w.re, H (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, H (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, H (w.re + y * I)) -
        I • (∫ y : ℝ in z.im..w.im, H (z.re + y * I)) = 0 := by
  -- rectangles on one side of the real axis
  have same : ∀ z w : ℂ, Rectangle z w ⊆ U → (0 ≤ z.im ∧ 0 ≤ w.im) ∨ (z.im ≤ 0 ∧ w.im ≤ 0) →
      (∫ x : ℝ in z.re..w.re, H (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, H (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, H (w.re + y * I)) -
          I • (∫ y : ℝ in z.im..w.im, H (z.re + y * I)) = 0 := by
    intro z w h hs
    refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn H z w (hc.mono h) ?_
    have hsub : Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) ⊆ U :=
      fun p hp ↦ h ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
    rcases hs with hs | hs
    · exact hp.mono fun p hp ↦ ⟨hsub hp, lt_of_le_of_lt (le_min hs.1 hs.2) hp.2.1⟩
    · exact hn.mono fun p hp ↦ ⟨hsub hp, lt_of_lt_of_le hp.2.2 (max_le hs.1 hs.2)⟩
  by_cases hs : (0 ≤ z.im ∧ 0 ≤ w.im) ∨ (z.im ≤ 0 ∧ w.im ≤ 0)
  · exact same z w h hs
  have h₀ : (0 : ℝ) ∈ uIcc z.im w.im := by
    rw [mem_uIcc]
    rcases le_total 0 z.im with a | a <;> rcases le_total 0 w.im with b | b
    · exact absurd (Or.inl ⟨a, b⟩) hs
    · exact Or.inr ⟨b, a⟩
    · exact Or.inl ⟨a, b⟩
    · exact absurd (Or.inr ⟨a, b⟩) hs
  have s₁ : Rectangle z ⟨w.re, 0⟩ ⊆ U := fun p hp ↦
    h ⟨hp.1, uIcc_subset_uIcc left_mem_uIcc h₀ hp.2⟩
  have s₂ : Rectangle ⟨z.re, 0⟩ w ⊆ U := fun p hp ↦
    h ⟨hp.1, uIcc_subset_uIcc h₀ right_mem_uIcc hp.2⟩
  have e₁ := same z ⟨w.re, 0⟩ s₁ (by rcases le_total 0 z.im with a | a <;> simp [a])
  have e₂ := same ⟨z.re, 0⟩ w s₂ (by rcases le_total 0 w.im with a | a <;> simp [a])
  have hi : ∀ a ∈ uIcc z.re w.re, ∀ c ∈ uIcc z.im w.im, ∀ d ∈ uIcc z.im w.im,
      IntervalIntegrable (fun y : ℝ ↦ H (a + y * I)) MeasureTheory.volume c d := by
    intro a ha c hc' d hd
    refine ContinuousOn.intervalIntegrable ?_
    refine hc.comp (by fun_prop) fun y hy ↦ h ⟨?_, ?_⟩
    · simpa using ha
    · simpa using uIcc_subset_uIcc hc' hd hy
  have i₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi _ right_mem_uIcc _ left_mem_uIcc _ h₀) (hi _ right_mem_uIcc _ h₀ _ right_mem_uIcc)
  have i₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi _ left_mem_uIcc _ left_mem_uIcc _ h₀) (hi _ left_mem_uIcc _ h₀ _ right_mem_uIcc)
  rw [← i₁, ← i₂]
  simp only [smul_eq_mul] at e₁ e₂ ⊢
  linear_combination e₁ + e₂

private theorem isOpen_strip (m : ℝ) : IsOpen {z : ℂ | 0 < z.im ∧ z.im < m} :=
  (isOpen_lt continuous_const continuous_im).and (isOpen_lt continuous_im continuous_const)

/-- A holomorphic function in a strip that vanishes at the lower edge, except possibly at `0`, is
zero. -/
private theorem eq_zero_of_edge {m : ℝ} (hm : 0 < m) {D : ℂ → ℂ}
    (hd : DifferentiableOn ℂ D {z | 0 < z.im ∧ z.im < m})
    (hc : ContinuousOn D ({z | 0 ≤ z.im ∧ z.im < m} \ {0})) (h₀ : ∀ s : ℝ, s ≠ 0 → D s = 0) :
    EqOn D 0 {z | 0 < z.im ∧ z.im < m} := by
  set r := min (1 / 2) m with hr
  have hr₀ : 0 < r := lt_min (by norm_num) hm
  set U := Metric.ball (1 : ℂ) r with hU
  have hmem : ∀ z ∈ U, z ≠ 0 ∧ |z.im| < m := by
    intro z hz
    rw [hU, mem_ball_iff_norm] at hz
    constructor
    · rintro rfl
      have := min_le_left (1 / 2 : ℝ) m
      rw [zero_sub, norm_neg, norm_one] at hz
      linarith
    · have := Complex.abs_im_le_norm (z - 1)
      rw [sub_im, one_im, sub_zero] at this
      exact lt_of_le_of_lt this (hz.trans_le (min_le_right _ _))
  let H : ℂ → ℂ := fun z ↦ if 0 ≤ z.im then D z else 0
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const continuous_im
  have hHc : ContinuousOn H U := by
    refine ContinuousOn.if (fun z hz ↦ ?_) (hc.mono fun z hz ↦ ?_) continuousOn_const
    · have h₁ : z.im = 0 := by
        have := hz.2
        rwa [Complex.frontier_setOfPred_le_im] at this
      have h₂ : z = (z.re : ℂ) := Complex.ext rfl (by simp [h₁])
      rw [h₂]
      exact h₀ _ fun h₃ ↦ (hmem z hz.1).1 (by rw [h₂, h₃, ofReal_zero])
    · rw [hcl.closure_eq] at hz
      obtain ⟨a, b⟩ := hmem z hz.1
      exact ⟨⟨hz.2, (le_abs_self _).trans_lt b⟩, a⟩
  have hp : DifferentiableOn ℂ H (U ∩ {z | 0 < z.im}) := by
    have h₁ : U ∩ {z | 0 < z.im} ⊆ {z | 0 < z.im ∧ z.im < m} := fun z hz ↦
      ⟨hz.2, (le_abs_self _).trans_lt (hmem z hz.1).2⟩
    refine (hd.mono h₁).congr fun z hz ↦ ?_
    exact ite_eq_left (le_of_lt hz.2)
  have hn : DifferentiableOn ℂ H (U ∩ {z | z.im < 0}) :=
    (differentiableOn_const 0).congr fun z hz ↦ ite_eq_right (not_le.mpr hz.2)
  have hH : DifferentiableOn ℂ H U := by
    refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn Metric.isOpen_ball).mp
      ⟨fun z w hzw ↦ ?_, hHc⟩
    rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
    exact rect_zero hHc hp hn hzw
  have him : ∀ t : ℝ, |t| < r → (1 + t * I : ℂ) ∈ U := by
    intro t ht
    rw [hU, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs]
    exact ht
  have hHz : EqOn H 0 U := by
    have h₁ : (1 + (-(r / 2) : ℝ) * I : ℂ) ∈ U :=
      him _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    refine (hH.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected h₁ ?_
    have h₂ : {z : ℂ | z.im < 0} ∈ 𝓝 (1 + (-(r / 2) : ℝ) * I : ℂ) :=
      (isOpen_lt continuous_im continuous_const).mem_nhds (by simp [hr₀])
    filter_upwards [h₂] with z hz
    exact ite_eq_right (not_le.mpr hz)
  have ho := isOpen_strip m
  have hconv : Convex ℝ {z : ℂ | 0 < z.im ∧ z.im < m} :=
    (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt m)
  have hrm := min_le_right (1 / 2 : ℝ) m
  have h₁ : (1 + ((r / 2 : ℝ) : ℂ) * I : ℂ) ∈ {z : ℂ | 0 < z.im ∧ z.im < m} := by
    have : (1 + ((r / 2 : ℝ) : ℂ) * I : ℂ).im = r / 2 := by simp
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  refine (hd.analyticOnNhd ho).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected h₁ ?_
  filter_upwards [ho.mem_nhds h₁, Metric.isOpen_ball.mem_nhds
    (him (r / 2) (by rw [abs_of_pos (by positivity)]; linarith))] with z hz hz'
  have := hHz hz'
  rwa [show H z = D z from ite_eq_left hz.1.le] at this

end Edge

private theorem thermalFunction_regular {κ : ℝ} {z : ℂ}
    (h : z.re ≠ 0 ∨ Real.sin (κ * z.im / 2) ≠ 0) (hκ : κ ≠ 0) :
    Complex.sinh (κ * z / 2) ≠ 0 ∧ DifferentiableAt ℂ (thermalFunction κ) z := by
  have h₁ : Complex.sinh (κ * z / 2) ≠ 0 := fun h₀ ↦ by
    obtain ⟨a, b⟩ := sinh_eq_zero_re h₀
    have e : (κ : ℂ) * z / 2 = ((κ / 2 : ℝ) : ℂ) * z := by push_cast; ring
    rw [e, Complex.re_ofReal_mul] at a
    rw [e, Complex.im_ofReal_mul, div_mul_eq_mul_div] at b
    rcases h with h | h
    · exact h ((mul_eq_zero.mp a).resolve_left (div_ne_zero hκ two_ne_zero))
    · exact h b
  have h₂ : (4 : ℂ) * Complex.sinh (κ * z / 2) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 h₁)
  have h₃ : DifferentiableAt ℂ (fun z : ℂ ↦ 4 * Complex.sinh (κ * z / 2) ^ 2) z := by fun_prop
  exact ⟨h₁, (differentiableAt_const ((κ : ℂ) ^ 2)).fun_div h₃ h₂⟩

private theorem thermalCorrelator_neg (κ s : ℝ) :
    thermalCorrelator κ (-s) = thermalCorrelator κ s := by
  simp [thermalCorrelator, neg_div]

/-- **The temperature is `κ / 2π`.** The thermal correlator satisfies the KMS condition at the
inverse temperature `β > 0` exactly when `β = 1 / hawkingTemp κ = 2π / κ`. Smaller `β`, that is
higher temperature, fails because `2π / κ` is the smallest period; larger `β` fails because of the
double pole at `2πi / κ`. -/
theorem isKMS_thermalCorrelator_iff {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    IsKMS β (thermalCorrelator κ) ↔ β = 1 / hawkingTemp κ := by
  have hπ := Real.pi_pos
  have hT : 1 / hawkingTemp κ = 2 * Real.pi / κ := by rw [hawkingTemp, one_div_div]
  rw [hT]
  set β₀ := 2 * Real.pi / κ with hβ₀
  have hb₀ : 0 < β₀ := by positivity
  have hkb : κ * β₀ = 2 * Real.pi := by rw [hβ₀]; field_simp
  have hsin : ∀ y, 0 < y → y < β₀ → Real.sin (κ * y / 2) ≠ 0 := fun y h₁ h₂ ↦ by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    have := mul_lt_mul_of_pos_left h₂ hκ
    linarith
  constructor
  · rintro ⟨G, hd, hc, h₁, h₂⟩
    have hm : 0 < min β β₀ := lt_min hβ hb₀
    have key : EqOn (fun z ↦ G z - thermalFunction κ z) 0 {z | 0 < z.im ∧ z.im < min β β₀} := by
      refine eq_zero_of_edge hm ?_ ?_ fun s hs ↦ ?_
      · have hsub : {z : ℂ | 0 < z.im ∧ z.im < min β β₀} ⊆ {z | 0 < z.im ∧ z.im < β} :=
          fun z hz ↦ ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
        exact (hd.mono hsub).sub fun z hz ↦
          (thermalFunction_regular (Or.inr (hsin _ hz.1 (hz.2.trans_le (min_le_right _ _))))
            hκ.ne').2.differentiableWithinAt
      · have hsub : ({z : ℂ | 0 ≤ z.im ∧ z.im < min β β₀} \ {0} : Set ℂ) ⊆
            {z | 0 ≤ z.im ∧ z.im ≤ β} \ {0, β * Complex.I} := by
          refine fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.le.trans (min_le_left _ _)⟩, ?_⟩
          rintro (h | h)
          · exact hz.2 h
          · have h₃ := hz.1.2.trans_le (min_le_left _ _)
            rw [show z = β * Complex.I from h] at h₃
            simp at h₃
        refine (hc.mono hsub).sub fun z hz ↦ ?_
        · refine (thermalFunction_regular ?_ hκ.ne').2.continuousAt.continuousWithinAt
          rcases hz.1.1.eq_or_lt with h | h
          · exact Or.inl fun h₃ ↦ hz.2 (Complex.ext h₃ h.symm)
          · exact Or.inr (hsin _ h (hz.1.2.trans_le (min_le_right _ _)))
      · rw [h₁ s hs,thermalCorrelator_neg, thermalFunction_ofReal, sub_self]
    have key' : ∀ s y : ℝ, 0 < y → y < min β β₀ →
        G (s + y * Complex.I) = thermalFunction κ (s + y * Complex.I) := fun s y a b ↦
      sub_eq_zero.mp (key (x := s + y * Complex.I) ⟨by simpa using a, by simpa using b⟩)
    have hpath : ∀ s y₀ : ℝ, Tendsto (fun y : ℝ ↦ (s + y * Complex.I : ℂ)) (𝓝[<] y₀)
        (𝓝 (s + y₀ * Complex.I)) := fun s y₀ ↦ by
      have : Continuous fun y : ℝ ↦ (s + y * Complex.I : ℂ) := by fun_prop
      exact (this.tendsto y₀).mono_left nhdsWithin_le_nhds
    rcases lt_trichotomy β β₀ with hlt | heq | hgt
    · exfalso
      rw [min_eq_left hlt.le] at key'
      have hper : ∀ s : ℝ, s ≠ 0 → thermalFunction κ (s + β * Complex.I) = thermalFunction κ s := by
        intro s hs
        have hmem : (s + β * Complex.I : ℂ) ∈
            ({z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} \ {0, β * Complex.I} : Set ℂ) := by
          refine ⟨by simp [hβ.le], ?_⟩
          rintro (h | h)
          · exact hs (by simpa using congrArg Complex.re h)
          · exact hs (by simpa using congrArg Complex.re (show _ = _ from h))
        have t₁ : Tendsto (fun y : ℝ ↦ G (s + y * Complex.I)) (𝓝[<] β)
            (𝓝 (G (s + β * Complex.I))) := by
          refine (hc _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hpath s β, ?_⟩)
          filter_upwards [Ioo_mem_nhdsLT hβ] with y hy
          refine ⟨by simpa using ⟨hy.1.le, hy.2.le⟩, ?_⟩
          rintro (h | h)
          · exact hs (by simpa using congrArg Complex.re h)
          · exact hs (by simpa using congrArg Complex.re (show _ = _ from h))
        have t₂ : Tendsto (fun y : ℝ ↦ thermalFunction κ (s + y * Complex.I)) (𝓝[<] β)
            (𝓝 (thermalFunction κ (s + β * Complex.I))) :=
          (thermalFunction_regular (Or.inl (by simpa using hs))
            hκ.ne').2.continuousAt.tendsto.comp (hpath s β)
        have t₃ := tendsto_nhds_unique (t₂.congr' ?_) t₁
        · rw [t₃, h₂ s hs, thermalFunction_ofReal]
        · filter_upwards [Ioo_mem_nhdsLT hβ] with y hy
          exact (key' s y hy.1 hy.2).symm
      obtain ⟨n, hn⟩ := (thermalFunction_period_iff hκ β).mp hper
      rw [← hβ₀] at hn
      have a : (0 : ℝ) < n := by
        by_contra h
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hb₀.le
        linarith
      have b : (n : ℝ) < 1 := by
        by_contra h
        have := mul_le_mul_of_nonneg_right (not_lt.mp h) hb₀.le
        linarith
      have a' : (0 : ℤ) < n := by exact_mod_cast a
      have b' : n < (1 : ℤ) := by exact_mod_cast b
      omega
    · exact heq
    · exfalso
      rw [min_eq_right hgt.le] at key'
      have ho := isOpen_strip β
      have hG : ContinuousAt G (((0 : ℝ) : ℂ) + β₀ * Complex.I) :=
        (hd.differentiableAt (ho.mem_nhds (by simpa using ⟨hb₀, hgt⟩))).continuousAt
      have t₁ := hG.tendsto.comp (hpath 0 β₀)
      have hden : Continuous fun z : ℂ ↦ 2 * Complex.cosh (κ * z) - 2 := by fun_prop
      have t₂ := t₁.mul ((hden.tendsto _).comp (hpath 0 β₀))
      have e : 2 * Complex.cosh (κ * (((0 : ℝ) : ℂ) + β₀ * Complex.I)) - 2 = 0 := by
        rw [cosh_shift, hkb]
        simp
      rw [e, mul_zero] at t₂
      have t₃ : Tendsto (fun _ : ℝ ↦ (κ : ℂ) ^ 2) (𝓝[<] β₀) (𝓝 0) := by
        refine t₂.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hb₀] with y hy
        simp only [Function.comp_apply]
        rw [key' 0 y hy.1 hy.2, ← thermalFunction_den, thermalFunction, div_mul_cancel₀]
        refine mul_ne_zero (by norm_num) (pow_ne_zero 2 (thermalFunction_regular (Or.inr ?_)
          hκ.ne').1)
        simpa using hsin y hy.1 hy.2
      have := tendsto_nhds_unique t₃ tendsto_const_nhds
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hκ.ne') this.symm
  · rintro rfl
    have hcos : Real.cos (κ * β₀) = 1 := by rw [hkb, Real.cos_two_pi]
    refine ⟨thermalFunction κ, fun z hz ↦ ?_, fun z hz ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · exact (thermalFunction_regular (Or.inr (hsin _ hz.1 hz.2)) hκ.ne').2.differentiableWithinAt
    · refine (thermalFunction_regular ?_ hκ.ne').2.continuousAt.continuousWithinAt
      by_contra h
      rw [not_or, not_not, not_not] at h
      rcases hz.1.1.eq_or_lt with a | a
      · exact hz.2 (Or.inl (Complex.ext h.1 a.symm))
      · rcases hz.1.2.eq_or_lt with b | b
        · exact hz.2 (Or.inr (Complex.ext (by simpa using h.1) (by simpa using b)))
        · exact hsin _ a b h.2
    · rw [thermalFunction_ofReal, thermalCorrelator_neg]
    · rw [thermalFunction_shift hcos, thermalFunction_ofReal]

/-! ## Rays that leave the horizon -/

section Rays

open MeasureTheory

/-- `x` is a ray of the flow `w` during the time `[0, u]` that stays in `S`: `dx/dt = w (x)`. -/
structure IsRay (w : ℝ → ℝ) (S : Set ℝ) (u : ℝ) (x : ℝ → ℝ) : Prop where
  mem : ∀ t ∈ Icc 0 u, x t ∈ S
  flow : ∀ t ∈ Icc 0 u, HasDerivWithinAt x (w (x t)) (Icc 0 u) t

/-- Inverse of a primitive of a continuous function with a positive lower bound. -/
private theorem exists_inverse {p : ℝ → ℝ} (hp : Continuous p) {m : ℝ} (hm : 0 < m)
    (hpm : ∀ x, m ≤ p x) (a : ℝ) : ∃ φ : ℝ → ℝ, StrictMono (fun x ↦ ∫ y in a..x, p y) ∧
      (∀ x, φ (∫ y in a..x, p y) = x) ∧ (∀ y, ∫ z in a..φ y, p z = y) ∧
      ∀ y, HasDerivAt φ (p (φ y))⁻¹ y := by
  have hd : ∀ x, HasDerivAt (fun x ↦ ∫ y in a..x, p y) (p x) x := fun x ↦
    (hp.integral_hasStrictDerivAt a x).hasDerivAt
  have hmono : StrictMono fun x ↦ ∫ y in a..x, p y :=
    strictMono_of_deriv_pos fun x ↦ by rw [(hd x).deriv]; exact hm.trans_le (hpm x)
  have hmono' : Monotone fun x ↦ (∫ y in a..x, p y) - m * x := by
    have h : ∀ x, HasDerivAt (fun x ↦ (∫ y in a..x, p y) - m * x) (p x - m * 1) x := fun x ↦
      (hd x).sub ((hasDerivAt_id' x).const_mul m)
    refine monotone_of_deriv_nonneg (fun x ↦ (h x).differentiableAt) fun x ↦ ?_
    rw [(h x).deriv, mul_one]
    exact sub_nonneg.mpr (hpm x)
  have ha : ∫ y in a..a, p y = 0 := intervalIntegral.integral_same
  have hlin : Tendsto (fun x : ℝ ↦ m * x + -(m * a)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hm)
  have hlin' : Tendsto (fun x : ℝ ↦ m * x + -(m * a)) atBot atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hm)
  have hsurj : Function.Surjective fun x ↦ ∫ y in a..x, p y := by
    refine Continuous.surjective (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt)
      (tendsto_atTop_mono' _ ?_ hlin) (tendsto_atBot_mono' _ ?_ hlin')
    · filter_upwards [eventually_ge_atTop a] with x hx
      have := hmono' hx
      simp only [ha] at this
      linarith
    · filter_upwards [eventually_le_atBot a] with x hx
      have := hmono' hx
      simp only [ha] at this
      linarith
  let e := hmono.orderIsoOfSurjective _ hsurj
  have h₁ : ∀ x, e.symm (∫ y in a..x, p y) = x := fun x ↦ e.symm_apply_apply x
  have h₂ : ∀ y, ∫ z in a..e.symm y, p z = y := fun y ↦ e.apply_symm_apply y
  exact ⟨e.symm, hmono, h₁, h₂, fun y ↦ HasDerivAt.of_local_left_inverse
    e.symm.continuous.continuousAt (hd _) (hm.trans_le (hpm _)).ne' (.of_forall h₂)⟩

/-- A primitive with a logarithmic correction: if `1 + (y - h) q y = r y`, then
`(x - h) exp (∫ q)` has the derivative `r exp (∫ q)`. -/
private theorem primitive_exp {q r : ℝ → ℝ} {h b : ℝ} (hb : h < b)
    (hq : IntervalIntegrable q volume h b) (hqc : ContinuousOn q (Ioo h b))
    (hrc : ContinuousOn r (Icc h b)) (hr₀ : ∀ x ∈ Icc h b, 0 < r x)
    (hqr : ∀ y ∈ Ioo h b, 1 + (y - h) * q y = r y) :
    ∃ (E p : ℝ → ℝ) (m : ℝ), 0 < m ∧ Continuous p ∧ (∀ x, m ≤ p x) ∧
      ∀ x ∈ Icc h b, p x = E x * r x ∧ ∫ y in h..x, p y = (x - h) * E x := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun x ↦ Real.exp (∫ y in h..x, q y) := ⟨_, rfl⟩
  have hE₀ : ∀ x, 0 < E x := fun x ↦ hE ▸ Real.exp_pos _
  have hEc : ContinuousOn E (Icc h b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hq left_mem_uIcc
    rw [uIcc_of_le hb.le] at this
    exact hE ▸ Real.continuous_exp.comp_continuousOn this
  have hEd : ∀ y ∈ Ioo h b, HasDerivAt E (E y * q y) y := fun y hy ↦ by
    have hQ : HasDerivAt (fun x ↦ ∫ y in h..x, q y) (q y) y := by
      refine intervalIntegral.integral_hasDerivAt_right (hq.mono_set ?_)
        (hqc.stronglyMeasurableAtFilter isOpen_Ioo y hy) (hqc.continuousAt (Ioo_mem_nhds hy.1 hy.2))
      rw [uIcc_of_le hy.1.le, uIcc_of_le hb.le]
      exact Icc_subset_Icc_right hy.2.le
    rw [hE]
    exact hQ.exp
  obtain ⟨c, hcc, hcm, hce⟩ : ∃ c : ℝ → ℝ, Continuous c ∧ (∀ x, c x ∈ Icc h b) ∧
      ∀ x ∈ Icc h b, c x = x :=
    ⟨fun x ↦ max h (min b x), by fun_prop,
      fun x ↦ ⟨le_max_left _ _, max_le hb.le (min_le_left _ _)⟩,
      fun x hx ↦ by change max h (min b x) = x; rw [min_eq_right hx.2, max_eq_right hx.1]⟩
  obtain ⟨z, hz, hzm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) (hEc.mul hrc)
  have hp : Continuous fun x ↦ E (c x) * r (c x) := (hEc.mul hrc).comp_continuous hcc hcm
  refine ⟨E, fun x ↦ E (c x) * r (c x), E z * r z, mul_pos (hE₀ z) (hr₀ z hz), hp,
    fun x ↦ hzm (hcm x), fun x hx ↦ ⟨by simp only [hce x hx], ?_⟩⟩
  have hlin : ContinuousOn (fun y ↦ y - h) (Icc h x) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y ↦ (y - h) * E y) hx.1
    (hlin.mul (hEc.mono (Icc_subset_Icc_right hx.2))) (fun y hy ↦ ?_) (hp.intervalIntegrable _ _),
    sub_self, zero_mul, sub_zero]
  have hy' : y ∈ Ioo h b := ⟨hy.1, hy.2.trans_le hx.2⟩
  refine (((hasDerivAt_id' y).sub_const h).mul (hEd y hy')).congr_deriv ?_
  rw [hce y ⟨hy'.1.le, hy'.2.le⟩, ← hqr y hy']
  ring

/-- `κ (x - h) / w x`, with the value `1` at `h`, is continuous up to the horizon. -/
private theorem inverse_slope_continuousOn {w : ℝ → ℝ} {κ h b : ℝ} (hκ : 0 < κ)
    (hc : ContinuousOn w (Icc h b)) (hpos : ∀ x ∈ Ioc h b, 0 < w x) (h₀ : w h = 0)
    (hd : HasDerivWithinAt w κ (Ici h) h) :
    ContinuousOn (fun x ↦ if x = h then 1 else κ * (x - h) / w x) (Icc h b) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx'
  · have h₁ := ((hasDerivWithinAt_iff_tendsto_slope.mp hd).inv₀ hκ.ne').const_mul κ
    rw [mul_inv_cancel₀ hκ.ne'] at h₁
    refine ContinuousWithinAt.mono ?_ Icc_subset_Ici_self
    rw [← continuousWithinAt_sdiff_self]
    have e : (if h = h then 1 else κ * (h - h) / w h) = 1 := ite_eq_left rfl
    change Tendsto _ _ (𝓝 (if h = h then 1 else κ * (h - h) / w h))
    rw [e]
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ h := hy.2
    rw [ite_eq_right hy', slope_def_field, h₀, sub_zero, inv_div, mul_div_assoc]
  · have h₂ : ContinuousWithinAt (fun y ↦ κ * (y - h)) (Icc h b) x := by fun_prop
    refine (h₂.div (hc x hx) (hpos x ⟨hx', hx.2⟩).ne').congr_of_eventuallyEq ?_
      (ite_eq_right hx'.ne')
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx')] with y hy
    exact ite_eq_right (ne_of_gt hy)

/-- A regular coordinate `P` on the line, with inverse `φ`, in which the flow is `κ P`. -/
private theorem regular_coord {w : ℝ → ℝ} {κ h b : ℝ} (hκ : 0 < κ) (hb : h < b)
    (hc : ContinuousOn w (Icc h b)) (hpos : ∀ x ∈ Ioc h b, 0 < w x) (h₀ : w h = 0)
    (hd : HasDerivWithinAt w κ (Ici h) h)
    (hi : IntervalIntegrable (fun x ↦ 1 / w x - 1 / (κ * (x - h))) volume h b) :
    ∃ P p φ : ℝ → ℝ, StrictMono P ∧ Continuous p ∧ (∀ x, 0 < p x) ∧ P h = 0 ∧
      (∀ x, HasDerivAt P (p x) x) ∧ (∀ x, φ (P x) = x) ∧ (∀ y, P (φ y) = y) ∧
      (∀ y, HasDerivAt φ (p (φ y))⁻¹ y) ∧ ∀ x ∈ Icc h b, κ * P x = w x * p x := by
  have h₁ : ContinuousOn (fun x ↦ 1 / w x) (Ioo h b) :=
    continuousOn_const.div (hc.mono Ioo_subset_Icc_self) fun v hv ↦ (hpos v ⟨hv.1, hv.2.le⟩).ne'
  have hlin : ContinuousOn (fun x ↦ κ * (x - h)) (Ioo h b) := by fun_prop
  have h₂ : ContinuousOn (fun x ↦ 1 / (κ * (x - h))) (Ioo h b) :=
    continuousOn_const.div hlin fun v hv ↦ (mul_pos hκ (sub_pos.mpr hv.1)).ne'
  have h₃ : ∀ x ∈ Icc h b, 0 < if x = h then 1 else κ * (x - h) / w x := fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | hx'
    · rw [ite_eq_left rfl]
      exact one_pos
    · rw [ite_eq_right hx'.ne']
      exact div_pos (mul_pos hκ (sub_pos.mpr hx')) (hpos x ⟨hx', hx.2⟩)
  have h₄ : ∀ y ∈ Ioo h b, 1 + (y - h) * (κ * (1 / w y - 1 / (κ * (y - h)))) =
      if y = h then 1 else κ * (y - h) / w y := fun y hy ↦ by
    have hw := (hpos y ⟨hy.1, hy.2.le⟩).ne'
    have hyh : y - h ≠ 0 := (sub_pos.mpr hy.1).ne'
    rw [ite_eq_right hy.1.ne']
    field_simp
    ring
  obtain ⟨E, p, m, hm, hp, hpm, hE⟩ := primitive_exp hb (hi.const_mul κ)
    (continuousOn_const.mul (h₁.sub h₂)) (inverse_slope_continuousOn hκ hc hpos h₀ hd) h₃ h₄
  obtain ⟨φ, hmono, hl, hr, hφd⟩ := exists_inverse hp hm hpm h
  refine ⟨_, p, φ, hmono, hp, fun x ↦ hm.trans_le (hpm x), intervalIntegral.integral_same,
    fun x ↦ (hp.integral_hasStrictDerivAt h x).hasDerivAt, hl, hr, hφd, fun x hx ↦ ?_⟩
  obtain ⟨e₁, e₂⟩ := hE x hx
  rw [e₂, e₁]
  rcases hx.1.eq_or_lt with rfl | hx'
  · rw [h₀]
    ring
  · have hw := (hpos x ⟨hx', hx.2⟩).ne'
    rw [ite_eq_right hx'.ne']
    field_simp

/-- **The late ray map.** Let `w` be continuous on `[h, b]`, positive on `(h, b]`, with `w h = 0`
and one-sided derivative `κ > 0` at the horizon `h`. Suppose that `1 / w - 1 / (κ (x - h))` is
integrable up to the horizon. Then there is a continuously differentiable `φ` with `φ 0 = h` and
`φ' 0 ≠ 0` such that, for every `u ≥ 0`, a ray in `[h, b]` that reaches the detector `b` at time `u`
exists, and every such ray started at `φ (U)` with `U = -exp (-κ u) / κ`. The sign of `φ' 0` is
negative because `U < 0` outside and the detector is on the side `x > h`. -/
theorem exists_rayMap {w : ℝ → ℝ} {κ h b : ℝ} (hκ : 0 < κ) (hb : h < b)
    (hc : ContinuousOn w (Icc h b)) (hpos : ∀ x ∈ Ioc h b, 0 < w x) (h₀ : w h = 0)
    (hd : HasDerivWithinAt w κ (Ici h) h)
    (hi : IntervalIntegrable (fun x ↦ 1 / w x - 1 / (κ * (x - h))) volume h b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ φ 0 = h ∧ deriv φ 0 < 0 ∧ ∀ u, 0 ≤ u →
      (∃ x, IsRay w (Icc h b) u x ∧ x u = b) ∧
        ∀ x, IsRay w (Icc h b) u x → x u = b → x 0 = φ (horizonCoord κ u) := by
  obtain ⟨P, p, φ₀, hmono, hp, hp₀, hPh, hPd, hl, hr, hφd, key⟩ :=
    regular_coord hκ hb hc hpos h₀ hd hi
  set N := P b with hN
  have hN₀ : 0 < N := hPh ▸ hmono hb
  have hφ₀h : φ₀ 0 = h := by rw [← hPh]; exact hl h
  have hder : ∀ U, HasDerivAt (fun U ↦ φ₀ (-(κ * N) * U))
      ((p (φ₀ (-(κ * N) * U)))⁻¹ * -(κ * N)) U :=
    fun U ↦ by
      have h₁ := (hasDerivAt_id' U).const_mul (-(κ * N))
      rw [mul_one] at h₁
      exact (hφd _).comp U h₁
  have hU : ∀ u, -(κ * N) * horizonCoord κ u = N * Real.exp (-(κ * u)) := fun u ↦ by
    unfold horizonCoord
    field_simp
  refine ⟨fun U ↦ φ₀ (-(κ * N) * U), contDiff_one_iff_deriv.mpr
    ⟨fun U ↦ (hder U).differentiableAt, ?_⟩, by
      change φ₀ (-(κ * N) * 0) = h
      rw [mul_zero, hφ₀h], ?_, fun u hu ↦ ⟨?_, ?_⟩⟩
  · rw [show deriv (fun U ↦ φ₀ (-(κ * N) * U)) = fun U ↦ (p (φ₀ (-(κ * N) * U)))⁻¹ * -(κ * N) from
      funext fun U ↦ (hder U).deriv]
    have : Continuous φ₀ := continuous_iff_continuousAt.mpr fun y ↦ (hφd y).continuousAt
    exact ((hp.comp (this.comp (by fun_prop))).inv₀ fun U ↦ (hp₀ _).ne').mul continuous_const
  · rw [(hder 0).deriv]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hp₀ _)) (neg_lt_zero.mpr (mul_pos hκ hN₀))
  · have hmem : ∀ t ∈ Icc 0 u, φ₀ (N * Real.exp (-(κ * (u - t)))) ∈ Icc h b := by
      intro t ht
      constructor
      · refine hmono.le_iff_le.mp ?_
        rw [hPh, hr]
        positivity
      · refine hmono.le_iff_le.mp ?_
        rw [← hN, hr]
        refine mul_le_of_le_one_right hN₀.le (Real.exp_le_one_iff.mpr ?_)
        exact neg_nonpos.mpr (mul_nonneg hκ.le (sub_nonneg.mpr ht.2))
    refine ⟨fun t ↦ φ₀ (N * Real.exp (-(κ * (u - t)))), ⟨hmem, fun t ht ↦ ?_⟩, ?_⟩
    · have h₁ : HasDerivAt (fun t ↦ N * Real.exp (-(κ * (u - t))))
          (κ * (N * Real.exp (-(κ * (u - t))))) t := by
        have h₂ := ((((hasDerivAt_id' t).const_sub u).const_mul κ).fun_neg.exp).const_mul N
        refine h₂.congr_deriv ?_
        ring
      refine HasDerivAt.hasDerivWithinAt (((hφd _).comp t h₁).congr_deriv ?_)
      have h₂ := key _ (hmem t ht)
      have h₃ : P (φ₀ (N * Real.exp (-(κ * (u - t))))) = N * Real.exp (-(κ * (u - t))) := hr _
      rw [h₃] at h₂
      have := (hp₀ (φ₀ (N * Real.exp (-(κ * (u - t)))))).ne'
      rw [h₂]
      field_simp
    · simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact hl b
  · intro x hx hxu
    have h₁ : ∀ t ∈ Icc 0 u, HasDerivWithinAt (fun t ↦ P (x t) * Real.exp (-(κ * t))) 0
        (Icc 0 u) t := fun t ht ↦ by
      have h₂ := ((hPd (x t)).comp_hasDerivWithinAt t (hx.flow t ht)).mul
        (((hasDerivAt_id' t).const_mul κ).fun_neg.exp).hasDerivWithinAt
      refine h₂.congr_deriv ?_
      have h₃ := key _ (hx.mem t ht)
      simp only [Function.comp_apply]
      linear_combination (-Real.exp (-(κ * t))) * h₃
    have h₂ := (convex_Icc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h₁
      (fun _ _ ↦ by simp) (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hxu, mul_zero, neg_zero, Real.exp_zero, mul_one]
      at h₂
    simp only
    rw [hU, hN, h₂]
    exact (hl (x 0)).symm

/-- **Regularity.** A Hölder bound `|w x - κ (x - h)| ≤ M (x - h) ^ (1 + α)` with `α > 0` gives the
hypotheses of `exists_rayMap`. It holds in particular when `w` is `C^{1,α}`, by the mean value
theorem. -/
theorem exists_rayMap_of_holder {w : ℝ → ℝ} {κ h b M α : ℝ} (hκ : 0 < κ) (hb : h < b) (hα : 0 < α)
    (hc : ContinuousOn w (Icc h b)) (hpos : ∀ x ∈ Ioc h b, 0 < w x)
    (hw : ∀ x ∈ Icc h b, |w x - κ * (x - h)| ≤ M * (x - h) ^ (1 + α)) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ φ 0 = h ∧ deriv φ 0 < 0 ∧ ∀ u, 0 ≤ u →
      (∃ x, IsRay w (Icc h b) u x ∧ x u = b) ∧
        ∀ x, IsRay w (Icc h b) u x → x u = b → x 0 = φ (horizonCoord κ u) := by
  have h₀ : w h = 0 := by
    have := hw h (left_mem_Icc.mpr hb.le)
    rw [sub_self, mul_zero, sub_zero, Real.zero_rpow (by positivity), mul_zero] at this
    exact abs_nonpos_iff.mp this
  have hrp : ∀ x, h < x → (x - h) ^ (1 + α) = (x - h) * (x - h) ^ α := fun x hx ↦ by
    rw [Real.rpow_add (sub_pos.mpr hx), Real.rpow_one]
  -- the slope of `w` at the horizon
  have hsl : ∀ x ∈ Ioc h b, |w x / (x - h) - κ| ≤ M * (x - h) ^ α := fun x hx ↦ by
    have hz := sub_pos.mpr hx.1
    have h₁ := hw x ⟨hx.1.le, hx.2⟩
    rw [hrp x hx.1] at h₁
    rw [show w x / (x - h) - κ = (w x - κ * (x - h)) / (x - h) by field_simp, abs_div,
      abs_of_pos hz, div_le_iff₀ hz]
    linarith
  have hrp₀ : Tendsto (fun x ↦ M * (x - h) ^ α) (𝓝[>] h) (𝓝 0) := by
    have h₁ : Continuous fun x : ℝ ↦ M * (x - h) ^ α :=
      continuous_const.mul ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hα.le)
    have h₂ := h₁.tendsto h
    rw [sub_self, Real.zero_rpow hα.ne', mul_zero] at h₂
    exact h₂.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun x ↦ w x / (x - h)) (𝓝[>] h) (𝓝 κ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hrp₀
    filter_upwards [Ioc_mem_nhdsGT hb] with x hx
    exact hsl x hx
  have hd : HasDerivWithinAt w κ (Ici h) h := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
    refine hslope.congr fun x ↦ ?_
    rw [slope_def_field, h₀, sub_zero]
  refine exists_rayMap hκ hb hc hpos h₀ hd ?_
  -- a lower bound for the slope, by compactness
  obtain ⟨c, hc₀, hcb⟩ : ∃ c, 0 < c ∧ ∀ x ∈ Ioc h b, c * (x - h) ≤ w x := by
    obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hslope.eventually (lt_mem_nhds (half_lt_self hκ)))
    have hδh : h < δ := hδ
    rcases le_or_gt δ b with hδb | hδb
    · obtain ⟨z, hz, hzm⟩ := (isCompact_Icc (a := δ) (b := b)).exists_isMinOn
        (nonempty_Icc.mpr hδb) (hc.mono (Icc_subset_Icc_left hδh.le))
      have hwz := hpos z ⟨hδh.trans_le hz.1, hz.2⟩
      have hbh := sub_pos.mpr hb
      refine ⟨min (κ / 2) (w z / (b - h)), lt_min (half_pos hκ) (div_pos hwz hbh), fun x hx ↦ ?_⟩
      have hxh := sub_pos.mpr hx.1
      rcases lt_or_ge x δ with h₁ | h₁
      · have h₂ : κ / 2 < w x / (x - h) := hδ' ⟨hx.1, h₁⟩
        rw [lt_div_iff₀ hxh] at h₂
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hxh.le).trans h₂.le
      · have h₂ : w z ≤ w x := hzm ⟨h₁, hx.2⟩
        refine le_trans ?_ h₂
        calc min (κ / 2) (w z / (b - h)) * (x - h) ≤ w z / (b - h) * (b - h) :=
              mul_le_mul (min_le_right _ _) (by linarith [hx.2]) hxh.le (div_pos hwz hbh).le
          _ = w z := div_mul_cancel₀ _ hbh.ne'
    · refine ⟨κ / 2, half_pos hκ, fun x hx ↦ ?_⟩
      have h₂ : κ / 2 < w x / (x - h) := hδ' ⟨hx.1, hx.2.trans_lt hδb⟩
      rw [lt_div_iff₀ (sub_pos.mpr hx.1)] at h₂
      exact h₂.le
  have hint : IntervalIntegrable (fun x ↦ M / (c * κ) * (x - h) ^ (α - 1)) volume h b := by
    have h₁ : IntervalIntegrable (fun x : ℝ ↦ x ^ (α - 1)) volume (h - h) (b - h) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h₂ := h₁.comp_sub_right h
    simp only [sub_add_cancel] at h₂
    exact h₂.const_mul _
  refine hint.mono_fun ?_ ?_
  · rw [uIoc_of_le hb.le]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    have hlin : ContinuousOn (fun x ↦ κ * (x - h)) (Ioc h b) := by fun_prop
    exact (continuousOn_const.div (hc.mono Ioc_subset_Icc_self) fun v hv ↦ (hpos v hv).ne').sub
      (continuousOn_const.div hlin fun v hv ↦ (mul_pos hκ (sub_pos.mpr hv.1)).ne')
  · rw [uIoc_of_le hb.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx ↦ ?_)
    have hz := sub_pos.mpr hx.1
    have hwx := hpos x hx
    have hzα := Real.rpow_pos_of_pos hz α
    have h₁ := hw x ⟨hx.1.le, hx.2⟩
    rw [hrp x hx.1] at h₁
    have hM : 0 ≤ M := by
      have := (abs_nonneg _).trans h₁
      exact nonneg_of_mul_nonneg_left this (mul_pos hz hzα)
    have e : 1 / w x - 1 / (κ * (x - h)) = -(w x - κ * (x - h)) / (w x * (κ * (x - h))) := by
      field_simp
      ring
    change ‖1 / w x - 1 / (κ * (x - h))‖ ≤ ‖M / (c * κ) * (x - h) ^ (α - 1)‖
    rw [e, norm_div, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), Real.rpow_sub_one hz.ne', div_le_iff₀ (by positivity)]
    refine h₁.trans ?_
    have h₂ := hcb x hx
    calc M * ((x - h) * (x - h) ^ α) = M / (c * κ) * ((x - h) ^ α / (x - h)) *
          (c * (x - h) * (κ * (x - h))) := by field_simp
      _ ≤ _ := by gcongr

/-- **Regularity, `C²` case.** If `w` is twice continuously differentiable on `[h, b]`, vanishes at
`h` with derivative `κ > 0`, and is positive on `(h, b]`, the late ray map exists with
`φ' 0 ≠ 0`. -/
theorem exists_rayMap_of_contDiffOn {w : ℝ → ℝ} {κ h b : ℝ} (hκ : 0 < κ) (hb : h < b)
    (hw : ContDiffOn ℝ 2 w (Icc h b)) (hpos : ∀ x ∈ Ioc h b, 0 < w x) (h₀ : w h = 0)
    (hd : HasDerivWithinAt w κ (Icc h b) h) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ φ 0 = h ∧ deriv φ 0 < 0 ∧ ∀ u, 0 ≤ u →
      (∃ x, IsRay w (Icc h b) u x ∧ x u = b) ∧
        ∀ x, IsRay w (Icc h b) u x → x u = b → x 0 = φ (horizonCoord κ u) := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1) (f := w) (a := h) (b := b)
    (by norm_num; exact hw)
  refine exists_rayMap_of_holder (M := C) hκ hb one_pos hw.continuousOn hpos fun x hx ↦ ?_
  have h₁ := hC x hx
  have e : taylorWithinEval w 1 (Icc h b) h x = κ * (x - h) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, h₀, zero_add, iteratedDerivWithin_one,
      hd.derivWithin (uniqueDiffOn_Icc hb h (left_mem_Icc.mpr hb.le))]
    simp
    ring
  rw [e, Real.norm_eq_abs] at h₁
  rw [show (1 : ℝ) + 1 = ((1 + 1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h₁

/-- The flow `w x = x + x²` with the horizon `0` and the detector `1` satisfies the hypotheses of
`exists_rayMap_of_contDiffOn` with `κ = 1`. -/
example : ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ φ 0 = 0 ∧ deriv φ 0 < 0 ∧ ∀ u, 0 ≤ u →
    (∃ x, IsRay (fun x ↦ x + x ^ 2) (Icc 0 1) u x ∧ x u = 1) ∧
      ∀ x, IsRay (fun x ↦ x + x ^ 2) (Icc 0 1) u x → x u = 1 → x 0 = φ (horizonCoord 1 u) := by
  refine exists_rayMap_of_contDiffOn one_pos one_pos ?_ (fun x hx ↦ ?_) (by simp) ?_
  · exact (contDiff_id.add (contDiff_id.pow 2)).contDiffOn
  · have := hx.1
    positivity
  · have h := (hasDerivAt_id' (0 : ℝ)).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)
    simpa using h.hasDerivWithinAt

/-- Rays that reach the detector at late time `u` start at `h + C exp (-κ u) (1 + o(1))`, with
`C = -φ' 0 / κ`, which is positive for the map of `exists_rayMap`. -/
theorem rayMap_asymptotics {φ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hφ : DifferentiableAt ℝ φ 0) :
    Tendsto (fun u ↦ (φ (horizonCoord κ u) - φ 0) * Real.exp (κ * u)) atTop
      (𝓝 (-deriv φ 0 / κ)) := by
  have h₁ := ((hasDerivAt_iff_tendsto_slope.mp hφ.hasDerivAt).comp
    ((horizonCoord_tendsto hκ).mono_right (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h))).mul_const
      (-1 / κ)
  rw [show deriv φ 0 * (-1 / κ) = -deriv φ 0 / κ by ring] at h₁
  refine h₁.congr fun u ↦ ?_
  rw [Function.comp_apply, slope_def_field, sub_zero]
  have h₂ : Real.exp (-(κ * u)) * Real.exp (κ * u) = 1 := by rw [← Real.exp_add]; simp
  have h₃ := (Real.exp_pos (-(κ * u))).ne'
  generalize φ (horizonCoord κ u) - φ 0 = d
  unfold horizonCoord
  field_simp
  linear_combination (-d) * h₂

/-- **The starting point as a function of the arrival time.** Let `w` be continuous and positive on
`(h, b]`, and for every `u ≥ 0` let some ray in `(h, b]` start at `X u` and reach `b` at time `u`.
Then `X' = -w (X)` for `u > 0` and `X u → h`. Nothing is assumed about `w` at `h`. -/
theorem start_of_rays {w X : ℝ → ℝ} {h b : ℝ} (hb : h < b) (hc : ContinuousOn w (Ioc h b))
    (hpos : ∀ x ∈ Ioc h b, 0 < w x)
    (hray : ∀ u, 0 ≤ u → ∃ x, IsRay w (Ioc h b) u x ∧ x u = b ∧ x 0 = X u) :
    (∀ u, 0 < u → HasDerivAt X (-w (X u)) u) ∧ (∀ u, 0 ≤ u → X u ∈ Ioc h b) ∧
      Tendsto X atTop (𝓝 h) := by
  -- the travel time to the detector, with `w` continued as a constant beyond it
  let g : ℝ → ℝ := fun y ↦ 1 / w (min y b)
  have hm : ∀ y ∈ Ioi h, min y b ∈ Ioc h b := fun y hy ↦ ⟨lt_min hy hb, min_le_right _ _⟩
  have hg : ContinuousOn g (Ioi h) :=
    continuousOn_const.div (hc.comp (by fun_prop) hm) fun y hy ↦ (hpos _ (hm y hy)).ne'
  have hg₀ : ∀ y ∈ Ioi h, 0 < g y := fun y hy ↦ one_div_pos.mpr (hpos _ (hm y hy))
  let T : ℝ → ℝ := fun y ↦ ∫ v in b..y, g v
  have hT : ∀ y ∈ Ioi h, HasDerivAt T (g y) y := fun y hy ↦ by
    refine intervalIntegral.integral_hasDerivAt_right (hg.mono ?_).intervalIntegrable
      (hg.stronglyMeasurableAtFilter isOpen_Ioi y hy) (hg.continuousAt (Ioi_mem_nhds hy))
    exact fun v hv ↦ (lt_min hb hy).trans_le hv.1
  have hTm : StrictMonoOn T (Ioi h) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi h)
      (fun y hy ↦ (hT y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Ioi] at hy
    rw [(hT y hy).deriv]
    exact hg₀ y hy
  have hXm : ∀ u, 0 ≤ u → X u ∈ Ioc h b := fun u hu ↦ by
    obtain ⟨x, hx, -, e⟩ := hray u hu
    exact e ▸ hx.mem 0 (left_mem_Icc.mpr hu)
  have hTX : ∀ u, 0 ≤ u → T (X u) = -u := by
    intro u hu
    obtain ⟨x, hx, hxb, e⟩ := hray u hu
    have h₁ : ∀ t ∈ Icc 0 u, HasDerivWithinAt (fun t ↦ T (x t) - t) 0 (Icc 0 u) t := fun t ht ↦ by
      have hxt := hx.mem t ht
      have h₂ := ((hT (x t) hxt.1).comp_hasDerivWithinAt t (hx.flow t ht)).sub
        (hasDerivWithinAt_id t (Icc 0 u))
      refine h₂.congr_deriv ?_
      have := (hpos _ hxt).ne'
      simp only [g]
      rw [min_eq_left hxt.2, one_div_mul_cancel this, sub_self]
    have h₂ := (convex_Icc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h₁
      (fun _ _ ↦ by simp) (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hxb, e, sub_zero,
      show T b = 0 from intervalIntegral.integral_same, zero_sub] at h₂
    exact h₂.symm
  refine ⟨fun u hu ↦ ?_, hXm, ?_⟩
  · have hXu := hXm u hu.le
    have hcont : ContinuousAt X u := by
      rw [Metric.continuousAt_iff']
      intro ε hε
      -- a neighbourhood that stays outside the horizon
      set y₁ := max (X u - ε) ((h + X u) / 2) with hy₁
      have a₁ : h < y₁ := lt_of_lt_of_le (by linarith [hXu.1]) (le_max_right _ _)
      have a₂ : y₁ < X u := max_lt (by linarith) (by linarith [hXu.1])
      have b₁ : T y₁ < -u := hTX u hu.le ▸ hTm a₁ hXu.1 a₂
      have b₂ : -u < T (X u + ε) :=
        hTX u hu.le ▸ hTm hXu.1 (show h < X u + ε by linarith [hXu.1]) (by linarith)
      filter_upwards [Ioo_mem_nhds (show -T (X u + ε) < u by linarith) (show u < -T y₁ by linarith),
        Ioi_mem_nhds hu] with v hv hv₀
      have hv₀' : (0 : ℝ) ≤ v := le_of_lt hv₀
      have hXv := hXm v hv₀'
      have d₁ : T y₁ < T (X v) := by rw [hTX v hv₀']; linarith [hv.2]
      have d₂ : T (X v) < T (X u + ε) := by rw [hTX v hv₀']; linarith [hv.1]
      have a₃ : X u + ε ∈ Ioi h := show h < X u + ε by linarith [hXu.1]
      have c₁ : y₁ < X v := (hTm.lt_iff_lt a₁ hXv.1).mp d₁
      have c₂ : X v < X u + ε := (hTm.lt_iff_lt hXv.1 a₃).mp d₂
      have c₃ : X u - ε ≤ y₁ := le_max_left _ _
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h₁ := HasDerivAt.of_local_left_inverse (f := fun y ↦ -T y) hcont (hT _ hXu.1).fun_neg
      (neg_ne_zero.mpr (hg₀ _ hXu.1).ne') (by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        rw [hTX v (le_of_lt hv), neg_neg])
    refine h₁.congr_deriv ?_
    simp only [g]
    rw [min_eq_left hXu.2, one_div, inv_neg, inv_inv]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 0 (1 - T (h + ε)), fun u hu ↦ ?_⟩
    have hu₀ : 0 ≤ u := (le_max_left _ _).trans hu
    have hu₁ := (le_max_right _ _).trans hu
    have hXu := hXm u hu₀
    have d : T (X u) < T (h + ε) := by rw [hTX u hu₀]; linarith
    have a : h + ε ∈ Ioi h := show h < h + ε by linarith
    have : X u < h + ε := (hTm.lt_iff_lt hXu.1 a).mp d
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hXu.1)]
    linarith

/-- **The rays exist.** If `w` is continuous and positive on `(h, b]` and zero at `h` with a
one-sided derivative there, then for every `u` a ray in `(h, b]` reaches `b` at time `u`: near `h`
the flow is at most `C (x - h)`, so the travel time from `h` is infinite. -/
theorem exists_ray {w : ℝ → ℝ} {h b κ : ℝ} (hb : h < b) (hc : ContinuousOn w (Ioc h b))
    (hpos : ∀ x ∈ Ioc h b, 0 < w x) (h₀ : w h = 0) (hd : HasDerivWithinAt w κ (Ioc h b) h)
    (u : ℝ) : ∃ x, IsRay w (Ioc h b) u x ∧ x u = b := by
  obtain ⟨C, hC, hwC⟩ : ∃ C, 0 < C ∧ ∀ x ∈ Ioc h b, w x ≤ C * (x - h) := by
    have h₁ := (hasDerivWithinAt_iff_isLittleO.mp hd).def one_pos
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp h₁
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := h + ε / 2) (b := b)).exists_bound_of_continuousOn
      (hc.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
    have hq : 0 ≤ |M| / (ε / 2) := by positivity
    refine ⟨|κ| + 1 + |M| / (ε / 2), by positivity, fun x hx ↦ ?_⟩
    have hxh : 0 < x - h := sub_pos.mpr hx.1
    have e : (|κ| + 1 + |M| / (ε / 2)) * (x - h) =
        (x - h) * |κ| + (x - h) + |M| / (ε / 2) * (x - h) := by ring
    have k₁ : (x - h) * κ ≤ (x - h) * |κ| := mul_le_mul_of_nonneg_left (le_abs_self κ) hxh.le
    have k₂ : 0 ≤ (x - h) * |κ| := by positivity
    have k₃ : 0 ≤ |M| / (ε / 2) * (x - h) := by positivity
    rw [e]
    rcases lt_or_ge x (h + ε / 2) with a | a
    · have h₂ : ‖w x - w h - (x - h) • κ‖ ≤ 1 * ‖x - h‖ :=
        hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hxh]; linarith, hx⟩
      rw [h₀, sub_zero, smul_eq_mul, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hxh] at h₂
      linarith [(abs_le.mp h₂).2]
    · have h₂ : w x ≤ |M| := (le_abs_self _).trans ((hM x ⟨a, hx.2⟩).trans (le_abs_self _))
      have h₃ : |M| ≤ |M| / (ε / 2) * (x - h) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg M)
      linarith
  -- the coordinate `z = log (x - h)`, in which the inverse speed is at least `1 / C`
  set l := Real.log (b - h) with hl
  have hexp : Real.exp l = b - h := Real.exp_log (sub_pos.mpr hb)
  have hm : ∀ z, h + Real.exp (min z l) ∈ Ioc h b := fun z ↦ by
    have a := Real.exp_pos (min z l)
    have a' := Real.exp_le_exp.mpr (min_le_right z l)
    exact ⟨by linarith, by linarith⟩
  have hp : Continuous fun z ↦ Real.exp (min z l) / w (h + Real.exp (min z l)) :=
    Continuous.div (by fun_prop) (hc.comp_continuous (by fun_prop) hm) fun z ↦ (hpos _ (hm z)).ne'
  have hpm : ∀ z, 1 / C ≤ Real.exp (min z l) / w (h + Real.exp (min z l)) := fun z ↦ by
    have a := hwC _ (hm z)
    rw [add_sub_cancel_left] at a
    rw [div_le_div_iff₀ hC (hpos _ (hm z)), one_mul, mul_comm]
    exact a
  obtain ⟨φ, hmono, hφl, hφr, hφ⟩ := exists_inverse hp (one_div_pos.mpr hC) hpm l
  have hP₀ : ∫ y in l..l, Real.exp (min y l) / w (h + Real.exp (min y l)) = 0 :=
    intervalIntegral.integral_same
  have hφ₀ : φ 0 = l := by
    have := hφl l
    rwa [hP₀] at this
  have hle : ∀ t ∈ Icc 0 u, φ (t - u) ≤ l := fun t ht ↦ by
    refine hmono.le_iff_le.mp ?_
    rw [hP₀, hφr]
    linarith [ht.2]
  refine ⟨fun t ↦ h + Real.exp (φ (t - u)), ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ?_⟩
  · have := hm (φ (t - u))
    rwa [min_eq_left (hle t ht)] at this
  · have h₁ := (((hφ (t - u)).comp t ((hasDerivAt_id' t).sub_const u)).exp).const_add h
    refine (h₁.congr_deriv ?_).hasDerivWithinAt
    have h₂ := hpos _ (hm (φ (t - u)))
    simp only [Function.comp_apply]
    rw [min_eq_left (hle t ht)] at h₂ ⊢
    have h₃ := (Real.exp_pos (φ (t - u))).ne'
    have h₄ := h₂.ne'
    field_simp
  · simp only [sub_self, hφ₀, hexp]
    ring

/-- **The thermal limit for the rays of a flow.** Let `w` be continuous and positive on `(h, b]`,
zero at `h` with one-sided derivative `κ ≠ 0`, and let `X u` be the starting point of a ray that
reaches `b` at time `u`. Then the correlator at `b` at fixed separation tends to the thermal one.
The hypothesis `hray` says what `X` is. It does not restrict the flow, since such rays exist by
`exists_ray`.
One derivative of `w` at the horizon is enough here, although the map `φ` of `exists_rayMap` need
not exist with `φ' 0 ≠ 0` (`logFlow_control`). -/
theorem correlator_tendsto_thermal_of_rays {w X : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {h b κ s : ℝ}
    (hb : h < b) (hκ : κ ≠ 0) (hs : s ≠ 0) (hc : ContinuousOn w (Ioc h b))
    (hpos : ∀ x ∈ Ioc h b, 0 < w x) (h₀ : w h = 0) (hd : HasDerivWithinAt w κ (Ioc h b) h)
    (hray : ∀ u, 0 ≤ u → ∃ x, IsRay w (Ioc h b) u x ∧ x u = b ∧ x 0 = X u)
    (hW : ShortDistance W h) :
    Tendsto (fun u ↦ detectorCorrelator X W u (u - s)) atTop (𝓝 (thermalCorrelator κ s)) := by
  obtain ⟨h₁, h₂, h₃⟩ := start_of_rays hb hc hpos hray
  refine correlator_tendsto_thermal_of_flow hκ hs hd h₀ ?_ ?_ h₃ hW
  · filter_upwards [eventually_gt_atTop 0] with u hu using h₁ u hu
  · filter_upwards [eventually_ge_atTop 0] with u hu using ⟨h₂ u hu, (h₂ u hu).1.ne'⟩

/-! ### One derivative is not enough for the ray map -/

/-- A flow with one continuous derivative at the horizon `0`, for which the ray map degenerates:
`κ x (1 - 1 / log |x|)`. -/
def logFlow (κ x : ℝ) : ℝ := κ * x * (1 - (Real.log x)⁻¹)

/-- `logFlow κ` is continuously differentiable on `(-1, 1)`, vanishes at `0` with the derivative
`κ`, and is positive on `(0, 1 / 2]`. -/
theorem logFlow_regular {κ : ℝ} (hκ : 0 < κ) :
    ContDiffOn ℝ 1 (logFlow κ) (Ioo (-1) 1) ∧ logFlow κ 0 = 0 ∧ HasDerivAt (logFlow κ) κ 0 ∧
      ∀ x ∈ Ioc 0 (1 / 2), 0 < logFlow κ x := by
  have hlog : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 → Real.log x ≠ 0 := fun x hx h₀ ↦ by
    refine Real.log_ne_zero.mpr ⟨h₀, ?_, ?_⟩
    · rintro rfl
      exact lt_irrefl _ hx.2
    · rintro rfl
      exact lt_irrefl _ hx.1
  have hj₀ : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsNE_zero
  have hj : ContinuousOn (fun x : ℝ ↦ (Real.log x)⁻¹) (Ioo (-1) 1) := by
    intro x hx
    by_cases h₀ : x = 0
    · subst h₀
      refine ContinuousAt.continuousWithinAt ?_
      rw [continuousAt_iff_punctured_nhds]
      simpa using hj₀
    · exact ((Real.continuousAt_log h₀).inv₀ (hlog x hx h₀)).continuousWithinAt
  have hd₀ : HasDerivAt (logFlow κ) κ 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h₁ := (hj₀.const_sub 1).const_mul κ
    rw [sub_zero, mul_one] at h₁
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    rw [slope_def_field, logFlow, logFlow, mul_zero, zero_mul, sub_zero, sub_zero]
    field_simp
  have hd : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (logFlow κ) (κ * (1 - (Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2)) x := by
    intro x hx
    by_cases h₀ : x = 0
    · subst h₀
      simpa using hd₀
    · have hl := hlog x hx h₀
      have h₁ := ((hasDerivAt_id' x).const_mul κ).mul
        (((Real.hasDerivAt_log h₀).fun_inv hl).const_sub 1)
      refine h₁.congr_deriv ?_
      field_simp
  refine ⟨?_, by simp [logFlow], hd₀, fun x hx ↦ ?_⟩
  · rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt, ?_⟩
    have h₁ : ContinuousOn (fun x ↦ κ * (1 - (Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2)) (Ioo (-1) 1) :=
      continuousOn_const.mul ((continuousOn_const.sub hj).add (hj.pow 2))
    exact h₁.congr fun x hx ↦
      (hd x hx).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn x hx)
  · have h₁ : Real.log x < 0 := Real.log_neg hx.1 (by linarith [hx.2])
    have h₂ := inv_lt_zero.mpr h₁
    exact mul_pos (mul_pos hκ hx.1) (by linarith)

/-- The rays of `logFlow` in the coordinate `L = -log x`, as a function of the remaining time. -/
private theorem logRay {κ : ℝ} (hκ : 0 < κ) : ∃ (L : ℝ → ℝ) (m : ℝ), L 0 = Real.log 2 ∧
    ∀ τ, 0 ≤ τ → Real.log 2 ≤ L τ ∧ L τ - Real.log (1 + L τ) = κ * τ + m ∧
      HasDerivAt L (κ * ((1 + L τ) / L τ)) τ := by
  have hl₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨c, hcc, hc₁, hc₂⟩ : ∃ c : ℝ → ℝ, Continuous c ∧ (∀ x, Real.log 2 ≤ c x) ∧
      ∀ x, Real.log 2 ≤ x → c x = x :=
    ⟨fun x ↦ max (Real.log 2) x, by fun_prop, fun x ↦ le_max_left _ _, fun x hx ↦ max_eq_right hx⟩
  have hp : Continuous fun x ↦ c x / (1 + c x) :=
    hcc.div (continuous_const.add hcc) fun x ↦ by linarith [hc₁ x]
  have hpm : ∀ x, Real.log 2 / (1 + Real.log 2) ≤ c x / (1 + c x) := fun x ↦ by
    have := hc₁ x
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨φ, hmono, hl, hr, hφ⟩ := exists_inverse hp (by positivity) hpm (Real.log 2)
  have hP₀ : ∫ y in (Real.log 2)..(Real.log 2), c y / (1 + c y) = 0 :=
    intervalIntegral.integral_same
  refine ⟨fun τ ↦ φ (κ * τ), Real.log 2 - Real.log (1 + Real.log 2), ?_, fun τ hτ ↦ ?_⟩
  · have := hl (Real.log 2)
    rw [hP₀] at this
    simpa using this
  · have h₁ : Real.log 2 ≤ φ (κ * τ) := by
      refine hmono.le_iff_le.mp ?_
      rw [hP₀, hr]
      positivity
    refine ⟨h₁, ?_, ?_⟩
    · have h₂ := hr (κ * τ)
      have hder : ∀ y, Real.log 2 ≤ y →
          HasDerivAt (fun y ↦ y - Real.log (1 + y)) (c y / (1 + c y)) y := fun y hy ↦ by
        have hy' : 1 + y ≠ 0 := by linarith
        refine ((hasDerivAt_id' y).sub (((hasDerivAt_id' y).const_add 1).log hy')).congr_deriv ?_
        rw [hc₂ y hy]
        field_simp
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun y ↦ y - Real.log (1 + y)) h₁
        (fun y hy ↦ (hder y hy.1).continuousAt.continuousWithinAt) (fun y hy ↦ hder y hy.1.le)
        (hp.intervalIntegrable _ _)] at h₂
      linarith
    · have h₂ := (hasDerivAt_id' τ).const_mul κ
      rw [mul_one] at h₂
      refine ((hφ (κ * τ)).comp τ h₂).congr_deriv ?_
      rw [hc₂ _ h₁, inv_div, mul_comm]

/-- **Control: one continuous derivative is not enough for `φ' 0 ≠ 0`.** In the flow `logFlow κ`,
which satisfies every other hypothesis of `exists_rayMap` (`logFlow_regular`), rays from the
neighbourhood of the horizon reach `1 / 2` at every time `u ≥ 0`. But a map `φ` with `φ 0 = 0` that
gives their starting points and is differentiable at `0` has `φ' 0 = 0`. Such a `φ` exists: take the
starting point for `U` in `[-1 / κ, 0)` and `0` for all other `U`; the computation in the proof
shows that its difference quotient at `0` tends to `0`. This remark is not a separate theorem. The
thermal limit holds for this flow all the same (`logFlow_thermal`). -/
theorem logFlow_control {κ : ℝ} (hκ : 0 < κ) :
    (∀ u, 0 ≤ u → ∃ x, IsRay (logFlow κ) (Ioc 0 (1 / 2)) u x ∧ x u = 1 / 2) ∧
      ∀ φ : ℝ → ℝ, φ 0 = 0 → DifferentiableAt ℝ φ 0 →
        (∀ u, 0 ≤ u → ∀ x, IsRay (logFlow κ) (Ioc 0 (1 / 2)) u x → x u = 1 / 2 →
          x 0 = φ (horizonCoord κ u)) → deriv φ 0 = 0 := by
  have hl₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨L, m, hL₀, hL⟩ := logRay hκ
  have e₂ : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hray : ∀ u, 0 ≤ u →
      IsRay (logFlow κ) (Ioc 0 (1 / 2)) u (fun t ↦ Real.exp (-L (u - t))) := by
    refine fun u _ ↦ ⟨fun t ht ↦ ⟨Real.exp_pos _, ?_⟩, fun t ht ↦ ?_⟩
    · rw [← e₂, Real.exp_le_exp, neg_le_neg_iff]
      exact (hL _ (sub_nonneg.mpr ht.2)).1
    · obtain ⟨h₁, -, h₃⟩ := hL _ (sub_nonneg.mpr ht.2)
      have h₄ := (h₃.comp t ((hasDerivAt_id' t).const_sub u)).fun_neg.exp
      refine (h₄.congr_deriv ?_).hasDerivWithinAt
      have h₅ : L (u - t) ≠ 0 := (hl₂.trans_le h₁).ne'
      rw [logFlow, Real.log_exp]
      simp only [Function.comp_apply]
      field_simp
      ring
  have hend : ∀ u, Real.exp (-L (u - u)) = 1 / 2 := fun u ↦ by rw [sub_self, hL₀, e₂]
  refine ⟨fun u hu ↦ ⟨_, hray u hu, hend u⟩, fun φ h₀ hφ h ↦ ?_⟩
  have h₁ := (hasDerivAt_iff_tendsto_slope.mp hφ.hasDerivAt).comp
    ((horizonCoord_tendsto hκ).mono_right (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h))
  have hlin : Tendsto (fun u : ℝ ↦ κ * u + m) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hκ)
  have hLt : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hlin
    filter_upwards [eventually_ge_atTop 0] with u hu
    obtain ⟨a, b, -⟩ := hL u hu
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + L u by linarith)
    linarith
  have h₂ : Tendsto (fun u ↦ -κ * Real.exp (-(Real.log (1 + L u) + m))) atTop (𝓝 0) := by
    have h₃ : Tendsto (fun u ↦ Real.log (1 + L u) + m) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 hLt))
    have h₄ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₃).const_mul (-κ)
    rwa [mul_zero] at h₄
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with u hu
  have h₃ := h u hu _ (hray u hu) (hend u)
  rw [sub_zero] at h₃
  have h₄ : Real.exp (-L u) = Real.exp (-(κ * u)) * Real.exp (-(Real.log (1 + L u) + m)) := by
    rw [← Real.exp_add]
    congr 1
    linarith [(hL u hu).2.1]
  have h₅ := (Real.exp_pos (-(κ * u))).ne'
  rw [Function.comp_apply, slope_def_field, h₀, ← h₃, h₄, sub_zero, sub_zero]
  generalize Real.exp (-(Real.log (1 + L u) + m)) = a
  unfold horizonCoord
  field_simp

/-- The correlator of the flow `logFlow κ` has the thermal limit, for every state with the
short-distance form of the ground state at the horizon. -/
theorem logFlow_thermal {κ : ℝ} (hκ : 0 < κ) : ∃ X : ℝ → ℝ,
    (∀ u, 0 ≤ u → ∃ x, IsRay (logFlow κ) (Ioc 0 (1 / 2)) u x ∧ x u = 1 / 2 ∧ x 0 = X u) ∧
      ∀ (W : ℝ → ℝ → ℝ) (s : ℝ), ShortDistance W 0 → s ≠ 0 →
        Tendsto (fun u ↦ detectorCorrelator X W u (u - s)) atTop (𝓝 (thermalCorrelator κ s)) := by
  obtain ⟨hC, h₀, hd, hpos⟩ := logFlow_regular hκ
  choose! x hx hxb using (logFlow_control hκ).1
  have hsub : Ioc (0 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hray : ∀ u, 0 ≤ u →
      ∃ y, IsRay (logFlow κ) (Ioc 0 (1 / 2)) u y ∧ y u = 1 / 2 ∧ y 0 = x u 0 :=
    fun u hu ↦ ⟨x u, hx u hu, hxb u hu, rfl⟩
  exact ⟨fun u ↦ x u 0, hray, fun W s hW hs ↦ correlator_tendsto_thermal_of_rays one_half_pos hκ.ne'
    hs (hC.continuousOn.mono hsub) hpos h₀ hd.hasDerivWithinAt hray hW⟩

end Rays

/-! ## Horizons with a gradient, and the waves of the library -/

section Horizon

open AcousticMetric GalileanPressure PhononWaveEquation MeasureTheory

/-- A sonic horizon whose surface gravity is the derivative of `v - c` at the horizon. In
`SonicHorizon` the surface gravity is a free positive number. Here `v < c` just below `x_H`, and
sound that runs against the flow moves with the velocity `v - c`, away from the horizon on both
sides. -/
structure GradientHorizon (bg : FluidBackground) extends SonicHorizon bg where
  /-- `κ = d(v - c)/dx` at the horizon. -/
  gradient : HasDerivAt (fun x ↦ bg.velocity x - bg.soundSpeed x) surfaceGravity x_H

/-- The version of `start_of_rays` for a detector on the side `x < h` of the horizon. -/
theorem start_of_rays_left {w X : ℝ → ℝ} {h b : ℝ} (hb : b < h) (hc : ContinuousOn w (Ico b h))
    (hneg : ∀ x ∈ Ico b h, w x < 0)
    (hray : ∀ u, 0 ≤ u → ∃ x, IsRay w (Ico b h) u x ∧ x u = b ∧ x 0 = X u) :
    (∀ u, 0 < u → HasDerivAt X (-w (X u)) u) ∧ (∀ u, 0 ≤ u → X u ∈ Ico b h) ∧
      Tendsto X atTop (𝓝 h) := by
  have hm : ∀ y ∈ Ioc (-h) (-b), -y ∈ Ico b h := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨h₁, h₂, h₃⟩ := start_of_rays (w := fun y ↦ -w (-y)) (X := fun u ↦ -X u) (neg_lt_neg hb)
    (hc.comp (by fun_prop) hm).neg (fun y hy ↦ neg_pos.mpr (hneg _ (hm y hy))) fun u hu ↦ by
      obtain ⟨x, hx, hxb, hx₀⟩ := hray u hu
      refine ⟨fun t ↦ -x t, ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, congrArg Neg.neg hxb,
        congrArg Neg.neg hx₀⟩
      · have := hx.mem t ht
        exact ⟨neg_lt_neg this.2, neg_le_neg this.1⟩
      · simpa using (hx.flow t ht).fun_neg
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · simpa using (h₁ u hu).fun_neg
  · simpa using hm _ (h₂ u hu)
  · simpa using h₃.neg

/-- The version of `exists_ray` for a detector on the side `x < h` of the horizon. -/
theorem exists_ray_left {w : ℝ → ℝ} {h b κ : ℝ} (hb : b < h) (hc : ContinuousOn w (Ico b h))
    (hneg : ∀ x ∈ Ico b h, w x < 0) (h₀ : w h = 0) (hd : HasDerivWithinAt w κ (Ico b h) h)
    (u : ℝ) : ∃ x, IsRay w (Ico b h) u x ∧ x u = b := by
  have hm : ∀ y ∈ Ioc (-h) (-b), -y ∈ Ico b h := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hd' : HasDerivWithinAt (fun y ↦ -w (-y)) κ (Ioc (-h) (-b)) (-h) := by
    have a : HasDerivWithinAt w κ (Ico b h) (-(-h)) := by rwa [neg_neg]
    exact (a.comp (-h) (hasDerivAt_neg' (-h)).hasDerivWithinAt hm).fun_neg.congr_deriv (by ring)
  obtain ⟨x, hx, hxb⟩ := exists_ray (neg_lt_neg hb) (hc.comp (by fun_prop) hm).neg
    (fun y hy ↦ neg_pos.mpr (hneg _ (hm y hy))) (by simp [h₀]) hd' u
  refine ⟨fun t ↦ -x t, ⟨fun t ht ↦ hm _ (hx.mem t ht), fun t ht ↦ ?_⟩, by simp [hxb]⟩
  simpa using (hx.flow t ht).fun_neg

/-- **Hawking's result for a sonic horizon,** for the part of the field that runs against the flow.
Let `κ` be the derivative of `v - c` at the horizon, let the flow be subsonic from the detector `D`
up to the horizon, and let `X u` be the point from which the sound that runs against the flow and
reaches `D` at time `u` started at time `0`. Let `W` be the initial correlator of the space
derivative of this part of the field, without its constant factor (`-1 / 4π` for one mover of a
massless field; the whole field has twice that). If `W` has the short-distance form of the ground
state at the horizon, for points between the detector and the horizon (`ShortDistanceOn`), the
correlator of this part at the detector at fixed separation `s ≠ 0` tends
at late time to the thermal correlator of `κ`, whose temperature is `hawkingTemp κ` by
`isKMS_thermalCorrelator_iff`. Nothing is said about the waves that run with the flow, which reach
the detector too.

The hypothesis `hray` says what `X` is. Such rays exist for every `u` by `exists_ray_left`, and
`GradientHorizon.exists_start_tendsto` is the statement without this hypothesis. `expFlow_thermal`
is an explicit flow. -/
theorem GradientHorizon.correlator_tendsto {bg : FluidBackground} (H : GradientHorizon bg)
    {D s : ℝ} (hD : D < H.x_H) (hs : s ≠ 0)
    (hc : ContinuousOn (fun x ↦ bg.velocity x - bg.soundSpeed x) (Ico D H.x_H))
    (hsub : ∀ x ∈ Ico D H.x_H, bg.velocity x < bg.soundSpeed x) {X : ℝ → ℝ}
    (hray : ∀ u, 0 ≤ u → ∃ x, IsRay (fun y ↦ bg.velocity y - bg.soundSpeed y) (Ico D H.x_H) u x ∧
      x u = D ∧ x 0 = X u)
    {W : ℝ → ℝ → ℝ} (hW : ShortDistanceOn W (Ico D H.x_H) H.x_H) :
    Tendsto (fun u ↦ detectorCorrelator X W u (u - s)) atTop
      (𝓝 (thermalCorrelator H.surfaceGravity s)) := by
  obtain ⟨h₁, h₂, h₃⟩ := start_of_rays_left hD hc (fun x hx ↦ sub_neg.mpr (hsub x hx)) hray
  obtain ⟨W', hW', e⟩ := hW.exists_extension
  have key := correlator_tendsto_thermal_of_flow (X := X) H.surfaceGravity_pos.ne' hs
    (H.gradient.hasDerivWithinAt (s := Ico D H.x_H)) (sub_eq_zero.mpr H.horizon_condition)
    (by filter_upwards [eventually_gt_atTop 0] with u hu using h₁ u hu)
    (by filter_upwards [eventually_ge_atTop 0] with u hu using ⟨h₂ u hu, (h₂ u hu).2.ne⟩) h₃ hW'
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop (max 0 s)] with u hu
  rw [detectorCorrelator, detectorCorrelator, e _ (h₂ u ((le_max_left _ _).trans hu)) _
    (h₂ (u - s) (sub_nonneg.mpr ((le_max_right _ _).trans hu)))]

/-- **The thermal limit without a hypothesis on rays.** For a horizon with gradient `κ` and a flow
that is continuous and subsonic from the detector `D` up to the horizon, the rays that run against
the flow and reach `D` exist for every arrival time, with starting points `X u`. For every state
with the short-distance form on the side of the detector, the correlator of the part of the field
that runs against the flow tends to the thermal one. -/
theorem GradientHorizon.exists_start_tendsto {bg : FluidBackground} (H : GradientHorizon bg)
    {D : ℝ} (hD : D < H.x_H)
    (hc : ContinuousOn (fun x ↦ bg.velocity x - bg.soundSpeed x) (Ico D H.x_H))
    (hsub : ∀ x ∈ Ico D H.x_H, bg.velocity x < bg.soundSpeed x) :
    ∃ X : ℝ → ℝ, (∀ u, 0 ≤ u → ∃ x, IsRay (fun y ↦ bg.velocity y - bg.soundSpeed y)
        (Ico D H.x_H) u x ∧ x u = D ∧ x 0 = X u) ∧
      ∀ (W : ℝ → ℝ → ℝ) (s : ℝ), ShortDistanceOn W (Ico D H.x_H) H.x_H → s ≠ 0 →
        Tendsto (fun u ↦ detectorCorrelator X W u (u - s)) atTop
          (𝓝 (thermalCorrelator H.surfaceGravity s)) := by
  have hneg : ∀ x ∈ Ico D H.x_H, bg.velocity x - bg.soundSpeed x < 0 := fun x hx ↦
    sub_neg.mpr (hsub x hx)
  choose x hx hxD using exists_ray_left hD hc hneg (sub_eq_zero.mpr H.horizon_condition)
    H.gradient.hasDerivWithinAt
  have hray : ∀ u, 0 ≤ u → ∃ y, IsRay (fun y ↦ bg.velocity y - bg.soundSpeed y) (Ico D H.x_H) u y ∧
      y u = D ∧ y 0 = x u 0 := fun u _ ↦ ⟨x u, hx u, hxD u, rfl⟩
  exact ⟨fun u ↦ x u 0, hray, fun W s hW hs ↦ H.correlator_tendsto hD hs hc hsub hray hW⟩

variable {v c : ℝ → ℝ} {xH : ℝ}

private theorem eomOperator_congr {A A' : ℝ → Coeff} {π π' : Spacetime1D → ℝ} {x₁ : ℝ}
    (hA : ∀ x, x < x₁ → A x = A' x) (hπ : ∀ q : Spacetime1D, q.x < x₁ → π q = π' q)
    {p : Spacetime1D} (hp : p.x < x₁) : eomOperator A π p = eomOperator A' π' p := by
  have hT : ∀ π π' : Spacetime1D → ℝ, (∀ q : Spacetime1D, q.x < x₁ → π q = π' q) →
      ∀ q : Spacetime1D, q.x < x₁ → partialT π q = partialT π' q := fun π π' h q hq ↦
    congrArg (fun g ↦ deriv g q.t) (funext fun t ↦ h ⟨t, q.x⟩ hq)
  have hX : ∀ π π' : Spacetime1D → ℝ, (∀ q : Spacetime1D, q.x < x₁ → π q = π' q) →
      ∀ q : Spacetime1D, q.x < x₁ → partialX π q = partialX π' q := fun π π' h q hq ↦ by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Iio_mem_nhds hq] with x hx using h ⟨q.t, x⟩ hx
  unfold eomOperator
  refine congrArg₂ (· + ·) (hT _ _ (fun q hq ↦ ?_) p hp) (hX _ _ (fun q hq ↦ ?_) p hp) <;>
    rw [hT π π' hπ q hq, hX π π' hπ q hq, hA q.x hq]

/-- **The wave that runs against the flow, outside the horizon.** `PhononWaveEquation.mover_solves`
asks for `v - c ≠ 0` on the whole line, which a horizon excludes. On the subsonic side `x < xH`,
with the base point `0` of `mover` on that side, `mover v c (-1) f` solves the covariant wave
equation of the 1+1 acoustic metric for every shape `f`. -/
theorem mover_solves_outside (hv : Continuous v) (hc : Continuous c) (hc₀ : ∀ x, 0 < c x)
    (hsub : ∀ x, x < xH → v x < c x) (h₀ : 0 < xH) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) {p : Spacetime1D} (hp : p.x < xH) :
    eomOperator (fun x ↦ metric (c x) (v x)) (mover v c (-1) f) p = 0 := by
  obtain ⟨x₁, h₁, h₂⟩ := exists_between (max_lt h₀ hp)
  have h₃ : (0 : ℝ) < x₁ := (le_max_left _ _).trans_lt h₁
  have hcut : Continuous fun y : ℝ ↦ min y x₁ := by fun_prop
  obtain ⟨v', hv'⟩ : ∃ v' : ℝ → ℝ, v' = fun y ↦ v (min y x₁) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ → ℝ, c' = fun y ↦ c (min y x₁) := ⟨_, rfl⟩
  have a₁ : Continuous v' := hv' ▸ hv.comp hcut
  have a₂ : Continuous c' := hc' ▸ hc.comp hcut
  have a₃ : ∀ x, 0 < c' x := fun x ↦ by rw [hc']; exact hc₀ _
  have a₄ : ∀ x, v' x + -1 * c' x ≠ 0 := fun x ↦ by
    have := hsub _ ((min_le_right x x₁).trans_lt h₂)
    rw [hv', hc']
    simp only
    linarith
  have b₁ : ∀ y, y ≤ x₁ → v y = v' y := fun y hy ↦ by rw [hv']; simp only [min_eq_left hy]
  have b₂ : ∀ y, y ≤ x₁ → c y = c' y := fun y hy ↦ by rw [hc']; simp only [min_eq_left hy]
  have hσ : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hA : ∀ x, x < x₁ → metric (c x) (v x) = metric (c' x) (v' x) := fun x hx ↦ by
    rw [b₁ x hx.le, b₂ x hx.le]
  have hpx : p.x < x₁ := (le_max_right _ _).trans_lt h₁
  refine (eomOperator_congr hA (fun q hq ↦ ?_) hpx).trans (mover_solves a₁ a₂ a₃ hσ a₄ hf hf' p)
  have e : ∫ y in (0 : ℝ)..q.x, 1 / (v y + -1 * c y) = ∫ y in (0 : ℝ)..q.x,
      1 / (v' y + -1 * c' y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy' : y ≤ x₁ := hy.2.trans (max_le h₃.le hq.le)
    change 1 / (v y + -1 * c y) = 1 / (v' y + -1 * c' y)
    rw [b₁ y hy', b₂ y hy']
  unfold mover
  rw [e]

private theorem hasDerivAt_phase (hv : Continuous v) (hc : Continuous c)
    (hsub : ∀ x, x < xH → v x < c x) (h₀ : 0 < xH) {y : ℝ} (hy : y < xH) :
    HasDerivAt (fun x ↦ ∫ z in (0 : ℝ)..x, 1 / (v z + -1 * c z)) (1 / (v y - c y)) y := by
  have hw : Continuous fun z ↦ v z + -1 * c z := by fun_prop
  have hw₀ : ∀ z ∈ Iio xH, v z + -1 * c z ≠ 0 := fun z hz h ↦ by
    have := hsub z hz
    linarith
  have hg : ContinuousOn (fun z ↦ 1 / (v z + -1 * c z)) (Iio xH) :=
    continuousOn_const.div hw.continuousOn hw₀
  have hsub' : uIcc 0 y ⊆ Iio xH := fun z hz ↦ hz.2.trans_lt (max_lt h₀ hy)
  have h := intervalIntegral.integral_hasDerivAt_right (hg.mono hsub').intervalIntegrable
    (hg.stronglyMeasurableAtFilter isOpen_Iio y hy) (hg.continuousAt (Iio_mem_nhds hy))
  refine h.congr_deriv ?_
  ring

/-- The wave that runs against the flow is constant along the rays `dx/dt = v - c`. -/
theorem mover_ray (hv : Continuous v) (hc : Continuous c) (hsub : ∀ x, x < xH → v x < c x)
    (h₀ : 0 < xH) {u : ℝ} (hu : 0 ≤ u) {x : ℝ → ℝ} (hx : IsRay (fun y ↦ v y - c y) (Iio xH) u x)
    (f : ℝ → ℝ) : mover v c (-1) f ⟨u, x u⟩ = mover v c (-1) f ⟨0, x 0⟩ := by
  have h₁ : ∀ t ∈ Icc 0 u, HasDerivWithinAt
      (fun t ↦ t - ∫ z in (0 : ℝ)..x t, 1 / (v z + -1 * c z)) 0 (Icc 0 u) t := fun t ht ↦ by
    have hxt := hx.mem t ht
    refine ((hasDerivWithinAt_id t (Icc 0 u)).sub ((hasDerivAt_phase hv hc hsub h₀
      hxt).comp_hasDerivWithinAt t (hx.flow t ht))).congr_deriv ?_
    have : v (x t) - c (x t) ≠ 0 := (sub_neg.mpr (hsub _ hxt)).ne
    rw [one_div_mul_cancel this, sub_self]
  have h₂ := (convex_Icc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h₁
    (fun _ _ ↦ by simp) (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h₂
  exact congrArg f h₂

/-- **Why `detectorCorrelator` has its form.** For every wave that runs against the flow, the time
derivative of the field at the detector `D` at time `u` is `X' u` times the space derivative of the
initial field at the starting point `X u`. So the correlator of the first at two times is
`X' u X' u'` times the initial correlator of the second. -/
theorem mover_detector (hv : Continuous v) (hc : Continuous c) (hsub : ∀ x, x < xH → v x < c x)
    (h₀ : 0 < xH) {D : ℝ} (hD : D < xH) {X : ℝ → ℝ}
    (hray : ∀ u, 0 ≤ u → ∃ x, IsRay (fun y ↦ v y - c y) (Ico D xH) u x ∧ x u = D ∧ x 0 = X u)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {u : ℝ} (hu : 0 < u) :
    partialT (mover v c (-1) f) ⟨u, D⟩ =
      deriv X u * partialX (mover v c (-1) f) ⟨0, X u⟩ := by
  obtain ⟨h₁, h₂, -⟩ := start_of_rays_left hD (hv.sub hc).continuousOn
    (fun x hx ↦ sub_neg.mpr (hsub x hx.2)) hray
  have hXu := (h₂ u hu.le).2
  have hG : DifferentiableAt ℝ (fun y ↦ mover v c (-1) f ⟨0, y⟩) (X u) :=
    ((hf _).hasDerivAt.comp (X u)
      ((hasDerivAt_phase hv hc hsub h₀ hXu).const_sub 0)).differentiableAt
  have h₃ : (fun t ↦ mover v c (-1) f ⟨t, D⟩) =ᶠ[𝓝 u]
      (fun y ↦ mover v c (-1) f ⟨0, y⟩) ∘ X := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    obtain ⟨x, hx, hxD, hx₀⟩ := hray t (le_of_lt ht)
    have := mover_ray hv hc hsub h₀ (le_of_lt ht) ⟨fun t ht ↦ (hx.mem t ht).2, hx.flow⟩ f
    rw [hxD, hx₀] at this
    exact this
  have h₄ := hG.hasDerivAt.comp u (h₁ u hu)
  unfold partialT partialX
  rw [h₃.deriv_eq, h₄.deriv, (h₁ u hu).deriv, mul_comm]

/-! ### An explicit flow -/

/-- A flow with `c = 1`, `v = exp (κ (x - 1))`, `ρ = exp (-κ (x - 1))` and mass current `1`. It is
sonic at `x = 1`. -/
def expFlow (κ : ℝ) : FluidBackground where
  velocity x := Real.exp (κ * (x - 1))
  soundSpeed _ := 1
  density x := Real.exp (-(κ * (x - 1)))
  massCurrent := 1
  continuity x := by rw [← Real.exp_add]; simp
  soundSpeed_pos _ := one_pos
  density_pos x := Real.exp_pos _

/-- The horizon of `expFlow κ` at `x = 1`, with surface gravity `κ`. -/
def expHorizon {κ : ℝ} (hκ : 0 < κ) : GradientHorizon (expFlow κ) where
  x_H := 1
  horizon_condition := by simp [expFlow]
  surfaceGravity := κ
  surfaceGravity_pos := hκ
  gradient := by
    have h := ((((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul κ).exp).sub_const 1
    simpa [expFlow] using h

/-- Starting point of the sound that reaches `x = 0` at time `u` in `expFlow κ`. -/
def expStart (κ u : ℝ) : ℝ := 1 - Real.log (1 + (Real.exp κ - 1) * Real.exp (-(κ * u))) / κ

/-- The rays of `expFlow κ` from `expStart κ u` to `0`. -/
theorem expFlow_rays {κ : ℝ} (hκ : 0 < κ) (u : ℝ) : ∃ x,
    IsRay (fun y ↦ (expFlow κ).velocity y - (expFlow κ).soundSpeed y) (Ico 0 1) u x ∧
      x u = 0 ∧ x 0 = expStart κ u := by
  have hA : 0 < Real.exp κ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)
  refine ⟨fun t ↦ expStart κ (u - t), ⟨fun t ht ↦ ⟨?_, ?_⟩, fun t ht ↦ ?_⟩, ?_, by simp⟩
  · have h₁ : Real.exp (-(κ * (u - t))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ.le (sub_nonneg.mpr ht.2)))
    have h₂ : Real.log (1 + (Real.exp κ - 1) * Real.exp (-(κ * (u - t)))) ≤ κ := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      nlinarith
    rw [expStart, sub_nonneg, div_le_one hκ]
    exact h₂
  · have h₁ : 0 < (Real.exp κ - 1) * Real.exp (-(κ * (u - t))) := by positivity
    exact sub_lt_self _ (div_pos (Real.log_pos (by linarith)) hκ)
  · have hp : 0 < 1 + (Real.exp κ - 1) * Real.exp (-(κ * (u - t))) := by positivity
    have h₁ := ((((((((hasDerivAt_id' t).const_sub u).const_mul κ).fun_neg).exp).const_mul
      (Real.exp κ - 1)).const_add 1).log hp.ne').div_const κ |>.const_sub 1
    refine (h₁.congr_deriv ?_).hasDerivWithinAt
    have h₂ : Real.exp (κ * (expStart κ (u - t) - 1)) =
        (1 + (Real.exp κ - 1) * Real.exp (-(κ * (u - t))))⁻¹ := by
      have e : ∀ l : ℝ, κ * (1 - l / κ - 1) = -l := fun l ↦ by field_simp; ring
      rw [expStart, e, Real.exp_neg, Real.exp_log hp]
    simp only [expFlow]
    rw [h₂]
    have := hp.ne'
    field_simp
    ring
  · simp only [expStart, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, add_sub_cancel,
      Real.log_exp]
    exact sub_eq_zero.mpr (div_self hκ.ne').symm

/-- **An explicit sonic horizon at every temperature.** In the flow `expFlow κ` the sound that
reaches `x = 0` started at `expStart κ u`. For every state with the short-distance form of the
ground state at the horizon, for instance `1 / (x - x')² + cos x cos x'`, its correlator tends to
the thermal one with inverse temperature `1 / hawkingTemp κ`. -/
theorem expFlow_thermal {κ s : ℝ} (hκ : 0 < κ) (hs : s ≠ 0) {W : ℝ → ℝ → ℝ}
    (hW : ShortDistance W 1) :
    Tendsto (fun u ↦ detectorCorrelator (expStart κ) W u (u - s)) atTop
      (𝓝 (thermalCorrelator κ s)) := by
  refine (expHorizon hκ).correlator_tendsto (D := 0) one_pos hs ?_ (fun x hx ↦ ?_)
    (fun u _ ↦ expFlow_rays hκ u) (hW.on _)
  · simp only [expFlow]
    fun_prop
  · exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hκ (sub_neg.mpr hx.2))

/-- The state of the docstring of `expFlow_thermal` has the short-distance form. -/
example : ShortDistance (fun x x' ↦ 1 / (x - x') ^ 2 + Real.cos x * Real.cos x') 1 :=
  shortDistance_of_bounded (C := 1) (.of_forall fun p ↦ by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1))

end Horizon

end SKEFTHawking.HawkingThermalLimit
