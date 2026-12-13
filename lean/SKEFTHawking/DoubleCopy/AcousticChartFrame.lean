import SKEFTHawking.DoubleCopy.AcousticCartanCurvature
import SKEFTHawking.DoubleCopy.AcousticMaxwellAlignment
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Acoustic chart frame and commutator coefficients

The columns of the inverse coframe give the acoustic frame in chart
coordinates. Only the radius varies in those coefficients. Real derivatives
of the entries give the chart commutator by the coordinate product rule, and
projection through the coframe gives the normalized Cartan tables.

This transfer identifies the frame brackets. The connection to a geometric
curvature operator and the Weyl-spinor correspondence are separate steps.
-/

noncomputable section

namespace SKEFTHawking.DoubleCopy.AcousticChartFrame

open AcousticCartanCurvature AcousticMaxwellAlignment
open scoped BigOperators

/-- Columns are dual frame vectors in chart order `(t,r,θ,z)`. -/
def dualFrameMatrix (c A B r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1 / c, 0, 0, 0], ![(A / c) / r, 1, 0, 0],
    ![(B / c) / r ^ 2, 0, 1 / r, 0], ![0, 0, 0, 1]]

/-- The coframe evaluates to the identity on the columns of the dual frame. -/
theorem coframe_mul_dualFrame (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    coframeMatrix c A B r * dualFrameMatrix c A B r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [↓Matrix.mul_apply,
      Fin.sum_univ_four, coframeMatrix, dualFrameMatrix, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;>
    field_simp [hc.ne', hr.ne'] <;> ring

/-- Changing from chart coefficients to frame coefficients and back is the identity. -/
theorem dualFrame_mul_coframe (c A B r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    dualFrameMatrix c A B r * coframeMatrix c A B r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [↓Matrix.mul_apply,
      Fin.sum_univ_four, coframeMatrix, dualFrameMatrix, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;>
    field_simp [hc.ne', hr.ne'] <;> ring

/-- Entrywise radial derivative of the dual frame on the positive-radius chart. -/
def dualFrameRadialDerivative (c A B r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 0, 0, 0], ![-(A / c) / r ^ 2, 0, 0, 0],
    ![-2 * (B / c) / r ^ 3, 0, -1 / r ^ 2, 0], ![0, 0, 0, 0]]

/-- Every entry of the dual frame has the displayed real radial derivative. -/
theorem dualFrame_hasDerivAt (c A B r : ℝ) (m i : Fin 4) (hr : 0 < r) :
    HasDerivAt (fun x => dualFrameMatrix c A B x m i)
      (dualFrameRadialDerivative c A B r m i) r := by
  have hInv : HasDerivAt (fun x : ℝ => 1 / x) (-1 / r ^ 2) r := by
    simpa only [one_div, id_eq] using (hasDerivAt_id r).fun_inv hr.ne'
  have hSq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa [Pi.pow_def] using (hasDerivAt_id r).pow 2
  have hInvSq : HasDerivAt (fun x : ℝ => 1 / x ^ 2) (-2 / r ^ 3) r := by
    have h : HasDerivAt (fun x : ℝ => 1 / x ^ 2) (-(2 * r) / (r ^ 2) ^ 2) r := by
      simpa only [one_div] using hSq.fun_inv (pow_ne_zero 2 hr.ne')
    apply h.congr_deriv
    field_simp [hr.ne']
  have hDrain : HasDerivAt (fun x : ℝ => (A / c) / x) (-(A / c) / r ^ 2) r := by
    simpa only [mul_div_assoc', mul_one, mul_neg] using hInv.const_mul (A / c)
  have hCirc : HasDerivAt (fun x : ℝ => (B / c) / x ^ 2) (-2 * (B / c) / r ^ 3) r := by
    simpa only [mul_div_assoc', mul_one, mul_comm (B / c) (-2)] using
      hInvSq.const_mul (B / c)
  fin_cases m <;> fin_cases i <;>
    simp only [dualFrameMatrix, dualFrameRadialDerivative]
  all_goals first | exact hasDerivAt_const _ _ | exact hInv | exact hDrain | exact hCirc

/-- Coefficient of `[Eᵢ,Eⱼ]` along frame vector `Eₖ`, formed by the chart
product rule using the actual derivatives of the radial entry functions. -/
def chartCommutator (c A B r : ℝ) (k i j : Fin 4) : ℝ :=
  let C := coframeMatrix c A B r
  let E := dualFrameMatrix c A B r
  ∑ m : Fin 4, C k m *
    (E 1 i * deriv (fun x => dualFrameMatrix c A B x m j) r -
     E 1 j * deriv (fun x => dualFrameMatrix c A B x m i) r)

/-- The actual chart commutator has the sparse coefficients of the Cartan
calculation at `a = A/c`, `b = B/c`, and inverse radius `w = 1/r`. -/
theorem chartCommutator_eq (c A B r : ℝ) (k i j : Fin 4) (hc : 0 < c) (hr : 0 < r) :
    chartCommutator c A B r k i j =
      r⁻¹ * cOne k i j + (r⁻¹) ^ 2 * cTwo (A / c) (B / c) k i j := by
  have hDeriv (m i : Fin 4) := (dualFrame_hasDerivAt c A B r m i hr).deriv
  simp only [chartCommutator, hDeriv]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [Fin.sum_univ_four, coframeMatrix, dualFrameMatrix,
      dualFrameRadialDerivative, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      cOne, cTwo] <;>
    field_simp [hc.ne', hr.ne']

end SKEFTHawking.DoubleCopy.AcousticChartFrame
