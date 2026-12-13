import SKEFTHawking.SurfaceComparison
import SKEFTHawking.ADW.SimplicialCharge

/-!
# Coordinate-plane rotors in the ADW representation

The ordered bivector of two distinct coordinate axes gives a continuous
half-angle lift. The charge-pairing adjoint sends R(t) to R(−t).
Conjugation by sharp R(t) on the left and R(t) on the right rotates the
axes by t. The lift ends at minus the identity after a full turn.
-/

namespace SKEFTHawking.SurfaceAdapted

open ADW.FiniteGrassmannCoframe ADW.SimplicialSelection
open SurfaceComparison SurfacePinReturn

noncomputable section

/-- The half-angle lift in the plane with ordered axes `i, j`. -/
def rotor (i j : Fin 4) (t : ℝ) : Mat :=
  turn (gamma i * gamma j) t

theorem continuous_rotor (i j : Fin 4) : Continuous (rotor i j) :=
  continuous_turn (gamma i * gamma j)

theorem rotor_zero (i j : Fin 4) : rotor i j 0 = 1 := by
  simp [rotor, turn]

theorem rotor_two_pi (i j : Fin 4) : rotor i j (2 * Real.pi) = -1 := by
  rw [rotor, turn, show 2 * Real.pi / 2 = Real.pi by ring]
  simp

private theorem bivector_sq {i j : Fin 4} (h : i ≠ j) :
    (gamma i * gamma j) * (gamma i * gamma j) = -1 := by
  rw [mul_assoc, ← mul_assoc (gamma j), axis_anticommutes h.symm, neg_mul,
    mul_assoc, axis_sq, mul_one, mul_neg, axis_sq]

/-- The charge-pairing adjoint reverses the angle. -/
theorem rotor_sharp {i j : Fin 4} (h : i ≠ j) (t : ℝ) :
    sharp (rotor i j t) = rotor i j (-t) := by
  simp only [rotor, turn, sharp_add, sharp_smul, sharp_one, sharp_mul, sharp_gamma,
    axis_anticommutes h.symm, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    smul_neg, neg_smul]

/-- The lift has unit charge-pairing norm. -/
theorem rotor_mul_sharp {i j : Fin 4} (h : i ≠ j) (t : ℝ) :
    rotor i j t * sharp (rotor i j t) = 1 := by
  rw [rotor_sharp h]
  let c : ℂ := Real.cos (t / 2)
  let s : ℂ := Real.sin (t / 2)
  have hn : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
  have hneg : rotor i j (-t) = c • (1 : Mat) + (-s) • (gamma i * gamma j) := by
    simp only [rotor, turn, c, s, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  rw [hneg]
  change (c • (1 : Mat) + s • (gamma i * gamma j)) * _ = _
  calc
    _ = (c ^ 2 + s ^ 2) • (1 : Mat) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        bivector_sq h]
      module
    _ = 1 := by rw [hn, one_smul]

theorem sharp_mul_rotor {i j : Fin 4} (h : i ≠ j) (t : ℝ) :
    sharp (rotor i j t) * rotor i j t = 1 := by
  simpa only [rotor_sharp h, neg_neg] using rotor_mul_sharp h (-t)

private theorem turn_rotates (J X Y : Mat)
    (hXJ : X * J = Y) (hJX : J * X = -Y) (hJY : J * Y = X) (t : ℝ) :
    turn J (-t) * X * turn J t = (Real.cos t : ℂ) • X + (Real.sin t : ℂ) • Y := by
  have hc : Real.cos t = Real.cos (t / 2) * Real.cos (t / 2) -
      Real.sin (t / 2) * Real.sin (t / 2) := by
    conv_lhs => rw [show t = t / 2 + t / 2 by ring, Real.cos_add]
  have hs : Real.sin t = Real.sin (t / 2) * Real.cos (t / 2) +
      Real.cos (t / 2) * Real.sin (t / 2) := by
    conv_lhs => rw [show t = t / 2 + t / 2 by ring, Real.sin_add]
  rw [mul_assoc, hc, hs]
  simp only [turn, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hXJ, hJX, hJY]
  module

/-- Conjugation rotates the first axis toward the second. -/
theorem rotor_conj_first {i j : Fin 4} (h : i ≠ j) (t : ℝ) :
    sharp (rotor i j t) * gamma i * rotor i j t =
      (Real.cos t : ℂ) • gamma i + (Real.sin t : ℂ) • gamma j := by
  rw [rotor_sharp h, rotor, rotor]
  apply turn_rotates
  · rw [← mul_assoc, axis_sq, one_mul]
  · rw [mul_assoc, axis_anticommutes h.symm, mul_neg, ← mul_assoc, axis_sq, one_mul]
  · rw [mul_assoc, axis_sq, mul_one]

/-- Conjugation rotates the second axis toward the negative first axis. -/
theorem rotor_conj_second {i j : Fin 4} (h : i ≠ j) (t : ℝ) :
    sharp (rotor i j t) * gamma j * rotor i j t =
      -(Real.sin t : ℂ) • gamma i + (Real.cos t : ℂ) • gamma j := by
  rw [rotor_sharp h, rotor, rotor, add_comm, neg_smul, ← smul_neg]
  apply turn_rotates
  · rw [← mul_assoc, axis_anticommutes h.symm, neg_mul, mul_assoc, axis_sq, mul_one]
  · rw [mul_assoc, axis_sq, mul_one, neg_neg]
  · rw [mul_neg, mul_assoc, axis_anticommutes h.symm, mul_neg, neg_neg, ← mul_assoc,
      axis_sq, one_mul]

/-- Conjugation fixes every axis orthogonal to the rotation plane. -/
theorem rotor_conj_other {i j k : Fin 4} (h : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (t : ℝ) :
    sharp (rotor i j t) * gamma k * rotor i j t = gamma k := by
  have hJ : gamma k * (gamma i * gamma j) = (gamma i * gamma j) * gamma k := by
    rw [← mul_assoc, axis_anticommutes hki, neg_mul, mul_assoc, axis_anticommutes hkj,
      mul_neg, neg_neg, ← mul_assoc]
  have hR : gamma k * rotor i j t = rotor i j t * gamma k := by
    simp only [rotor, turn, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      one_mul, hJ]
  rw [mul_assoc, hR, ← mul_assoc, sharp_mul_rotor h, one_mul]

end
end SKEFTHawking.SurfaceAdapted
