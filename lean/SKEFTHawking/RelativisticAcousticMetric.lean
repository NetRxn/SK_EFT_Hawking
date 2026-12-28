import Mathlib
import SKEFTHawking.DiracFluidMetric

/-!
# Sound in a relativistic fluid: metric, horizon and surface gravity

Sound in a perfect fluid with the four-velocity `u` moves on the metric `g + (1 - c²) u u`, up to a conformal factor
(Bilić, Class. Quantum Grav. 16, 3953 (1999), Eq. (21), here with the signature `(-, +)`). `c` is the speed of sound
and the limiting speed of the fluid is 1. For electrons in monolayer graphene the limiting speed is the Fermi velocity
and `c² = 1/2`. This module treats flow along one direction. For a fluid without net charge the entropy current
takes the place of the particle current of the reference, which changes only the conformal factor.

* `metric_eq`: the matrix `metric c v` is `g + (1 - c²) u u`.
* `det_metric`: its determinant is `-c²` for every flow velocity.
* `null_iff`: sound rays have the velocities `(v + c)/(1 + vc)` and `(v - c)/(1 - vc)`.
* `metric_tt_eq_zero_iff`: the horizon lies at `v² = c²`, as in a nonrelativistic fluid.
* `hasDerivAt_ray`: at the horizon the velocity of the slow ray has the gradient `(v' - c')/(1 - c²)`. This is the
  surface gravity, Eq. (70) of the reference. Bilić takes `c` constant, the term `c'` is included here.
  The nonrelativistic value `v' - c'` lacks the factor `1/(1 - c²)`.
* `hasDerivAt_ray_dirac`: for `ε = 2p`, so constant `c² = 1/2`, the surface gravity is `2v'`.
* `not_conformal_diracFluidMetric`: `DiracFluidMetric.diracFluidMetric` is the metric of a nonrelativistic fluid. For
  `0 < |v| < 1`, at the same flow velocity and in the same coordinates, no factor turns one into the other.
-/

namespace SKEFTHawking.RelativisticAcousticMetric

open Matrix

/-- The lowered velocity `(-γ, γv)`. -/
noncomputable def velocity (v : ℝ) : Fin 2 → ℝ := ![-(√(1 - v ^ 2))⁻¹, (√(1 - v ^ 2))⁻¹ * v]

/-- The acoustic metric in the coordinates `(t, x)`, without the conformal factor. -/
noncomputable def metric (c v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 + (1 - c ^ 2) / (1 - v ^ 2), -((1 - c ^ 2) * v / (1 - v ^ 2));
    -((1 - c ^ 2) * v / (1 - v ^ 2)), 1 + (1 - c ^ 2) * v ^ 2 / (1 - v ^ 2)]

theorem metric_eq (c : ℝ) {v : ℝ} (hv : v ^ 2 < 1) :
    metric c v = !![-1, 0; 0, 1] + (1 - c ^ 2) • vecMulVec (velocity v) (velocity v) := by
  have h : (√(1 - v ^ 2))⁻¹ * (√(1 - v ^ 2))⁻¹ = (1 - v ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by linarith)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [metric, velocity, vecMulVec, div_eq_mul_inv, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination -(1 - c ^ 2) * h
  · linear_combination (1 - c ^ 2) * v * h
  · linear_combination (1 - c ^ 2) * v * h
  · linear_combination -(1 - c ^ 2) * v ^ 2 * h

theorem det_metric (c : ℝ) {v : ℝ} (hv : v ^ 2 < 1) : (metric c v).det = -c ^ 2 := by
  have h : 1 - v ^ 2 ≠ 0 := by linarith
  rw [metric, det_fin_two_of]
  field_simp
  ring

/-- The horizon. -/
theorem metric_tt_eq_zero_iff (c : ℝ) {v : ℝ} (hv : v ^ 2 < 1) : metric c v 0 0 = 0 ↔ v ^ 2 = c ^ 2 := by
  have h : 1 - v ^ 2 ≠ 0 := by linarith
  have e : metric c v 0 0 = (v ^ 2 - c ^ 2) / (1 - v ^ 2) := by
    simp only [metric, of_apply, cons_val_zero]
    field_simp
    ring
  rw [e, div_eq_zero_iff, or_iff_left h, sub_eq_zero]

/-- The velocity of a sound ray: `c` added to `v`. The other ray has `-c`. -/
noncomputable def ray (c v : ℝ) : ℝ := (v + c) / (1 + v * c)

/-- The line element along a path with the velocity `s`. -/
noncomputable def lineElement (c v s : ℝ) : ℝ :=
  metric c v 0 0 + 2 * metric c v 0 1 * s + metric c v 1 1 * s ^ 2

theorem null_iff {c v : ℝ} (hc : c ^ 2 < 1) (hv : v ^ 2 < 1) (s : ℝ) :
    lineElement c v s = 0 ↔ s = ray c v ∨ s = ray (-c) v := by
  have h : 1 - v ^ 2 ≠ 0 := by linarith
  have hvc : (v * c) ^ 2 < 1 := by nlinarith [sq_nonneg v, sq_nonneg c, mul_pow v c 2]
  have hp : 1 + v * c ≠ 0 := by
    intro h0
    have : v * c = -1 := by linarith
    rw [this] at hvc
    norm_num at hvc
  have hm : 1 + v * -c ≠ 0 := by
    intro h0
    have : v * c = 1 := by linarith
    rw [this] at hvc
    norm_num at hvc
  have e : lineElement c v s =
      ((1 + v * c) * s - (v + c)) * ((1 + v * -c) * s - (v + -c)) / (1 - v ^ 2) := by
    simp only [lineElement, metric, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    field_simp
    ring
  rw [e, div_eq_zero_iff, or_iff_left h, mul_eq_zero, sub_eq_zero, sub_eq_zero, ray, ray, eq_div_iff hp,
    eq_div_iff hm, mul_comm s, mul_comm s]

/-- **Surface gravity.** Gradient of the slow ray at a horizon `V = C`. -/
theorem hasDerivAt_ray {V C : ℝ → ℝ} {V' C' x : ℝ} (hV : HasDerivAt V V' x) (hC : HasDerivAt C C' x)
    (hor : V x = C x) (h1 : C x ^ 2 ≠ 1) :
    HasDerivAt (fun y => ray (-C y) (V y)) ((V' - C') / (1 - C x ^ 2)) x := by
  have hd : 1 - C x ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hd' : 1 + V x * -C x ≠ 0 := by rw [hor]; convert hd using 1; ring
  have h := (hV.add hC.neg).div ((hV.mul hC.neg).const_add 1) hd'
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, hor]
  rw [show 1 + C x * -C x = 1 - C x ^ 2 by ring, div_eq_div_iff (pow_ne_zero 2 hd) hd]
  ring

/-- For a Dirac fluid with `ε = 2p`, so `c² = 1/2`, the surface gravity is twice the gradient of the flow velocity. -/
theorem hasDerivAt_ray_dirac {V : ℝ → ℝ} {V' c x : ℝ} (hV : HasDerivAt V V' x) (hc : c ^ 2 = 1 / 2)
    (hor : V x = c) : HasDerivAt (fun y => ray (-c) (V y)) (2 * V') x := by
  refine (hasDerivAt_ray hV (hasDerivAt_const x c) hor (by rw [hc]; norm_num)).congr_deriv ?_
  rw [hc]
  ring

/-- `DiracFluidMetric.diracFluidMetric` is not the metric of sound in a relativistic fluid with `c² = 1/2`,
whatever the conformal
factor, at the same flow velocity and in the same coordinates. -/
theorem not_conformal_diracFluidMetric {c v : ℝ} (hc : c ^ 2 = 1 / 2) (h0 : v ≠ 0) (hv : v ^ 2 < 1) (Ω : ℝ) :
    ¬ (metric c v 0 1 = DiracFluidMetric.diracFluidMetric v 1 Ω 0 1 ∧
      metric c v 1 1 = DiracFluidMetric.diracFluidMetric v 1 Ω 1 1) := by
  rintro ⟨h1, h2⟩
  have h : 1 - v ^ 2 ≠ 0 := by linarith
  simp [metric, DiracFluidMetric.diracFluidMetric, hc] at h1 h2
  field_simp at h1 h2
  nlinarith

end SKEFTHawking.RelativisticAcousticMetric
