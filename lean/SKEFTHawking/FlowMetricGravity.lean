import SKEFTHawking.KottlerGenerator

/-!
# Gravity from a radial flow: horizon data and vacuum regions

The metric is `ds² = −dt² + (dr − v dt)² + r² dΩ²` in units `G = c = 1`.

`SphericalStationaryHorizon` transfers `L3StationaryNozzle.local_horizon` to the metric with the
factor `r²`, `Kottler.oriented_iff` identifies the nonaffinity of `∂t` with `v'`,
`RadialShiftConstraint` derives the extrinsic curvature of the flat slices from the shift, and
`StationaryRadialMass` evaluates the constraint on the whole positive axis. This module adds:

* `schwarzschild_horizon_iff`, `deSitter_horizon_iff`: for the two named flows the sonic normal and
  the connection determine both the radius and the surface gravity. So
  `ExactSolutions.schwarzschildKappa` and `ExactSolutions.deSitterKappa`, which are definitions,
  are the only values the geometry allows.
* `lambda_iff_speed_on`, `vacuum_iff_const_on`: the constraint on an open connected set of positive
  radii, for instance the exterior of a body, where `v` need not extend inwards.
* `vacuum_horizon`: in such a vacuum region an inward sonic radius has `r = 2m` and surface gravity
  `1/(4m)`, with `m` the mass `x₀ v(x₀)²/2` read at any point `x₀` of the region. The flow is not
  assumed to be the Schwarzschild one.

The statements are local, at points off the polar axis, where the chart is regular. No event
horizon, temperature or mass at infinity is derived.
-/

noncomputable section

open Set

namespace SKEFTHawking.FlowMetricGravity

open ExactSolutions L3StationaryNozzle SphericalStationaryHorizon StationaryRadialMass

variable {q : Axis → ℝ} {κ r : ℝ}

/-- **Schwarzschild flow.** For `v = −√(2M/r)` with `M > 0`, the chart centred at `r > 0` has a
horizon with generator `∂t` and nonaffinity `κ` exactly when `r = 2M` and `κ = 1/(4M)`. The same
flow is the case `Λ = 0` of `Kottler.generator_iff`, which states the condition through the lapse
`1 - 2M/r` and its derivative. -/
theorem schwarzschild_horizon_iff {M : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hz : q axialAxis = 0) (hs : Real.sin (q transverseAxis) ≠ 0) :
    HorizonAt (fun z ↦ r + z) (fun z ↦ -√(2 * M / (r + z))) q κ ↔
      r = schwarzschildHorizonRadius M ∧ κ = schwarzschildKappa M := by
  have hd : HasDerivAt (fun y : ℝ ↦ -√(2 * M / y))
      (-(-(2 * M) / r ^ 2 / (2 * √(2 * M / r)))) r := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * M / y) (-(2 * M) / r ^ 2) r :=
      ((hasDerivAt_const r (2 * M)).div (hasDerivAt_id' r) hr.ne').congr_deriv (by simp)
    exact (h1.sqrt (by positivity)).neg
  have h := Kottler.oriented_iff (κ := κ) (σ := 1) hr hd.differentiableAt (by norm_num) hz hs
  simp only [one_mul, hd.deriv, neg_inj] at h
  rw [h, Real.sqrt_eq_one, ExactSolutions.schwarzschild_horizon_iff M r hM hr]
  unfold schwarzschildHorizonRadius schwarzschildKappa
  refine and_congr_right fun he ↦ ?_
  have h1 : 2 * M / r = 1 := (ExactSolutions.schwarzschild_horizon_iff M r hM hr).mpr he
  have h2 : -(-(2 * M) / r ^ 2 / (2 * √(2 * M / r))) = 1 / (4 * M) := by
    rw [h1, Real.sqrt_one, he]
    field_simp
    ring
  rw [h2]

/-- **De Sitter flow.** For `v = H r`, in the reflected coordinate `z` with areal radius `r − z`
that makes the flow inward along `z`, a horizon at `r > 0` with generator `∂t` and nonaffinity `κ`
exists exactly when `r = 1/H` and `κ = H`. -/
theorem deSitter_horizon_iff {H : ℝ} (hr : 0 < r)
    (hz : q axialAxis = 0) (hs : Real.sin (q transverseAxis) ≠ 0) :
    HorizonAt (fun z ↦ r - z) (fun z ↦ -(H * (r - z))) q κ ↔
      r = deSitterHubbleRadius H ∧ κ = deSitterKappa H := by
  have hd : HasDerivAt (fun y : ℝ ↦ H * y) H r := by
    simpa using (hasDerivAt_id' r).const_mul H
  have h := Kottler.oriented_iff (κ := κ) (σ := -1) hr hd.differentiableAt (by norm_num) hz hs
  simp only [neg_one_mul, hd.deriv, neg_inj, ← sub_eq_add_neg] at h
  rw [h]
  unfold deSitterHubbleRadius deSitterKappa
  refine and_congr_left fun _ ↦ ?_
  rcases eq_or_ne H 0 with rfl | hH
  · simp [hr.ne']
  · rw [eq_div_iff hH, mul_comm]

variable {v : ℝ → ℝ} {S : Set ℝ}

/-- **Constraint with a cosmological constant on a region.** On an open connected set of positive
radii, the Hamiltonian constraint with density `Λ/(8π)` holds if and only if
`v² = 2M/r + Λ r²/3` there for some `M`. -/
theorem lambda_iff_speed_on (hS : IsOpen S) (hS' : IsPreconnected S) (h0 : S ⊆ Ioi 0)
    (hv : ∀ x ∈ S, DifferentiableAt ℝ v x) (Λ : ℝ) :
    (∀ x ∈ S, residual v x (Λ / (8 * Real.pi)) = 0) ↔
      ∃ M, ∀ x ∈ S, v x ^ 2 = 2 * M / x + Λ * x ^ 2 / 3 := by
  have hF : ∀ x : ℝ, HasDerivAt (fun y ↦ Λ * y ^ 3 / 6) (Λ * x ^ 2 / 2) x := fun x ↦
    ((((hasDerivAt_id' x).fun_pow 3).const_mul Λ).div_const 6).congr_deriv (by norm_num; ring)
  have hρ : ∀ x : ℝ, 4 * Real.pi * x ^ 2 * (Λ / (8 * Real.pi)) = Λ * x ^ 2 / 2 := fun x ↦ by
    field_simp
    ring
  have hspeed : ∀ M, ∀ x ∈ S,
      (v x ^ 2 = 2 * M / x + Λ * x ^ 2 / 3 ↔ mass v x = M + Λ * x ^ 3 / 6) := fun M x hx ↦ by
    have hx0 : 0 < x := h0 hx
    unfold mass
    field_simp
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hd : ∀ x ∈ S, HasDerivAt (fun y ↦ mass v y - Λ * y ^ 3 / 6) 0 x := fun x hx ↦ by
      have hm := (mass_deriv (hv x hx)).differentiableAt.hasDerivAt
      rw [(constraint_iff (h0 hx) (hv x hx)).mp (h x hx), hρ] at hm
      simpa using hm.fun_sub (hF x)
    obtain ⟨M, hM⟩ := hS.exists_is_const_of_deriv_eq_zero hS'
      (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hd x hx).deriv)
    exact ⟨M, fun x hx ↦ (hspeed M x hx).mpr (sub_eq_iff_eq_add.mp (hM x hx))⟩
  · rintro ⟨M, hM⟩ x hx
    rw [constraint_iff (h0 hx) (hv x hx), hρ]
    exact (((hF x).const_add M).congr_of_eventuallyEq (f₁ := mass v)
      (Filter.eventually_of_mem (hS.mem_nhds hx) fun y hy ↦ (hspeed M y hy).mp (hM y hy))).deriv

/-- **Vacuum on a region.** On an open connected set of positive radii the vacuum constraint holds
if and only if `r v²` is constant there. -/
theorem vacuum_iff_const_on (hS : IsOpen S) (hS' : IsPreconnected S) (h0 : S ⊆ Ioi 0)
    (hv : ∀ x ∈ S, DifferentiableAt ℝ v x) :
    (∀ x ∈ S, residual v x 0 = 0) ↔ ∃ C, ∀ x ∈ S, x * v x ^ 2 = C := by
  have h := lambda_iff_speed_on hS hS' h0 hv 0
  simp only [zero_div, zero_mul, add_zero] at h
  rw [h]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨2 * M, fun x hx ↦ ?_⟩
    have hx0 : x ≠ 0 := (h0 hx).ne'
    rw [hM x hx]
    field_simp
  · rintro ⟨C, hC⟩
    refine ⟨C / 2, fun x hx ↦ ?_⟩
    have hx0 : x ≠ 0 := (h0 hx).ne'
    rw [← hC x hx]
    field_simp

/-- **Vacuum fixes the horizon data.** Let the vacuum constraint hold for the flow `v` on an open
connected set `S` of positive radii, and let `v = −1` at some `r ∈ S`. Read the mass
`m = x₀ v(x₀)²/2` at any point `x₀ ∈ S`, for instance far from `r`. Then the flow is `v² = 2m/x` on
`S`, the sonic radius is `2m`, and the nonaffinity of `∂t` there is `1/(4m)`. The flow
`v = −√(2M/x)` on any such `S` containing `2M` is an instance. -/
theorem vacuum_horizon (hS : IsOpen S) (hS' : IsPreconnected S) (h0 : S ⊆ Ioi 0)
    (hv : ∀ x ∈ S, DifferentiableAt ℝ v x) (hvac : ∀ x ∈ S, residual v x 0 = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) (hr : r ∈ S) (hsonic : v r = -1)
    (hz : q axialAxis = 0) (hs : Real.sin (q transverseAxis) ≠ 0) :
    (∀ x ∈ S, v x ^ 2 = 2 * mass v x₀ / x) ∧ r = 2 * mass v x₀ ∧
      HorizonAt (fun z ↦ r + z) (fun z ↦ v (r + z)) q (1 / (4 * mass v x₀)) := by
  have hr0 : 0 < r := h0 hr
  have hu : v r ^ 2 = 1 := by rw [hsonic]; norm_num
  obtain ⟨C, hC⟩ := (vacuum_iff_const_on hS hS' h0 hv).mp hvac
  have hmC : 2 * mass v x₀ = C := by
    rw [← hC x₀ hx₀]
    unfold mass
    ring
  have hrC : r = C := by rw [← hC r hr, hu, mul_one]
  refine ⟨fun x hx ↦ ?_, hrC.trans hmC.symm, ?_⟩
  · have hx0 : x ≠ 0 := (h0 hx).ne'
    rw [eq_div_iff hx0, hmC, ← hC x hx, mul_comm]
  · have hl := sonic_law hr0 (hv r hr) hu (hvac r hr)
    have hκ : 1 / (4 * mass v x₀) = deriv v r := by
      rw [show 4 * mass v x₀ = 2 * r by linarith, div_eq_iff (by positivity)]
      rw [hsonic] at hl
      linarith
    simpa only [one_mul] using (Kottler.oriented_iff (σ := 1) hr0 (hv r hr) (by norm_num)
      hz hs).mpr ⟨by rw [hsonic]; norm_num, hκ⟩

end SKEFTHawking.FlowMetricGravity

end
