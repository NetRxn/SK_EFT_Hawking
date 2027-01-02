import Mathlib

/-!
# What a uniform tetrad potential can do about the vacuum energy

Let `V(e)` be the potential of a uniform tetrad `e`, an `n × n` matrix. A linear change of the
coordinates sends `e` to `e A` and multiplies the volume by `|det A|`. If the potential comes from
an action that is invariant under such changes, then `V(e A) = |det A| V(e)`.

* `CovariantPotential.eq_abs_det_mul` : a covariant potential is a cosmological term,
  `V(e) = V(1) |det e|`.
* `CovariantPotential.eq_zero_of_stationary` : if it is stationary under a rescaling of one
  invertible tetrad, it vanishes everywhere. So a covariant potential has no nonzero value at a
  stationary point: the vacuum energy is absent, not cancelled there.
* `shear_cost`, `contact_add_volume_shear_lt` : a term `c tr(eᵀ e)` breaks this covariance. Next to
  any function of `det e`, its stationary points can have a nonzero potential. But then a shear
  that keeps the volume costs `c C² (x² + x⁻² − 2) > 0`. This is a mass term for the traceless
  (tensor) part of the tetrad, and it does not depend on the function of `det e`.

So a uniform tetrad that multiplies the kinetic term removes the source of the linearised equations
only by a term that breaks coordinate invariance, and such a term of this form gives the tensor mode
a mass. The scaling argument is the one Weinberg uses for the cosmological constant
(Rev. Mod. Phys. 61, 1 (1989)). Uniform fields only; fluctuations and kinetic terms are not treated.
-/

namespace SKEFTHawking.ADW.UniformTetradCovariance

open Matrix

variable {n : ℕ}

/-- The potential of a uniform tetrad transforms as a density under linear coordinate changes. -/
def CovariantPotential (V : Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∀ e A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 → V (e * A) = |A.det| * V e

namespace CovariantPotential

variable {V : Matrix (Fin n) (Fin n) ℝ → ℝ}

/-- A covariant potential is a cosmological term. -/
theorem eq_abs_det_mul (hV : CovariantPotential V) {e : Matrix (Fin n) (Fin n) ℝ}
    (he : e.det ≠ 0) : V e = |e.det| * V 1 := by
  simpa using hV 1 e he

/-- Rescaling the tetrad multiplies a covariant potential by a power. -/
theorem smul (hV : CovariantPotential V) (e : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 < t) :
    V (t • e) = t ^ n * V e := by
  have h := hV e (t • 1) (by simp [ht.ne'])
  simpa [Matrix.det_smul, abs_of_pos (pow_pos ht n)] using h

/-- A covariant potential that is stationary under rescaling of one invertible tetrad vanishes at
every invertible tetrad. -/
theorem eq_zero_of_stationary (hV : CovariantPotential V) (hn : n ≠ 0)
    {e₀ : Matrix (Fin n) (Fin n) ℝ} (he₀ : e₀.det ≠ 0)
    (hst : HasDerivAt (fun t : ℝ => V (t • e₀)) 0 1) {e : Matrix (Fin n) (Fin n) ℝ}
    (he : e.det ≠ 0) : V e = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ n * V e₀) ((n : ℝ) * 1 ^ (n - 1) * V e₀) 1 :=
    (hasDerivAt_pow n 1).mul_const _
  have h2 : HasDerivAt (fun t : ℝ => V (t • e₀)) ((n : ℝ) * 1 ^ (n - 1) * V e₀) 1 :=
    h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds one_pos) fun t ht => hV.smul e₀ ht)
  have h3 : V e₀ = 0 := by
    have h := hst.unique h2
    simpa [hn] using h.symm
  have h4 : V 1 = 0 := by
    have h := hV.eq_abs_det_mul he₀
    rw [h3] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (abs_ne_zero.2 he₀)
  rw [hV.eq_abs_det_mul he, h4, mul_zero]

end CovariantPotential

/-- The volume-preserving shear `diag(x, x⁻¹, 1, 1)`. -/
noncomputable def shear (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![x, x⁻¹, 1, 1]

theorem det_shear {x : ℝ} (hx : x ≠ 0) : (shear x).det = 1 := by
  simp [shear, Matrix.det_diagonal, Fin.prod_univ_four, hx]

/-- The cost of a shear of the uniform tetrad `C • 1` in the term `tr(eᵀ e)`. -/
theorem shear_cost (C x : ℝ) :
    ((C • shear x)ᵀ * (C • shear x)).trace - ((C • (1 : Matrix (Fin 4) (Fin 4) ℝ))ᵀ * (C • 1)).trace
      = C ^ 2 * (x ^ 2 + (x⁻¹) ^ 2 - 2) := by
  simp [shear, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_four]
  ring

/-- **A contact term gives the tensor mode a mass.** For `V(e) = c tr(eᵀ e) + F(det e)` with
`c > 0` and any function `F`, a shear that keeps the volume raises the potential of `C • 1`. -/
theorem contact_add_volume_shear_lt {c C x : ℝ} (hc : 0 < c) (hC : C ≠ 0) (hx : 0 < x)
    (hx1 : x ≠ 1) (F : ℝ → ℝ) :
    c * ((C • (1 : Matrix (Fin 4) (Fin 4) ℝ))ᵀ * (C • 1)).trace
        + F (C • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det
      < c * ((C • shear x)ᵀ * (C • shear x)).trace + F (C • shear x).det := by
  have hdet : (C • shear x).det = (C • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det := by
    rw [Matrix.det_smul, Matrix.det_smul, det_shear hx.ne', Matrix.det_one]
  have hpos : 0 < x ^ 2 + (x⁻¹) ^ 2 - 2 := by
    have h : x ^ 2 + (x⁻¹) ^ 2 - 2 = (x - x⁻¹) ^ 2 := by field_simp; ring
    rw [h]
    refine sq_pos_of_ne_zero ?_
    intro h0
    have h1 : x * x = 1 := by
      have : x = x⁻¹ := sub_eq_zero.1 h0
      nth_rewrite 2 [this]; exact mul_inv_cancel₀ hx.ne'
    exact hx1 (by nlinarith)
  have hcost := shear_cost C x
  have hC2 : 0 < C ^ 2 := by positivity
  rw [hdet]
  nlinarith [mul_pos hc (mul_pos hC2 hpos)]

end SKEFTHawking.ADW.UniformTetradCovariance
