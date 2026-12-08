import SKEFTHawking.DoubleCopy.AcousticChartFrame

/-!
# Radial derivatives of the acoustic frame connection coefficients

The normalized Koszul coefficients depend on the chart only through the
inverse radius. The actual derivative of each coefficient, multiplied by
the radial component of a dual-frame vector, gives the directional term in
the finite Cartan calculation.
-/

noncomputable section

namespace SKEFTHawking.DoubleCopy.AcousticCartanDerivatives

open AcousticCartanCurvature AcousticChartFrame

/-- Radial derivative of a normalized Koszul connection coefficient in the
acoustic chart. -/
theorem gamma_hasDerivAt (c A B r : ℝ) (k j l : Fin 4) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => gamma (A / c) (B / c) x⁻¹ k j l)
      (-(r⁻¹ ^ 2 * koszul cOne k j l) -
        2 * r⁻¹ ^ 3 * koszul (cTwo (A / c) (B / c)) k j l) r := by
  have hInv : HasDerivAt (fun x : ℝ => x⁻¹) (-(r⁻¹ ^ 2)) r := by
    simpa only [id_eq, div_eq_mul_inv, neg_mul, one_mul, inv_pow] using
      (hasDerivAt_id r).fun_inv hr.ne'
  have hInvSq : HasDerivAt (fun x : ℝ => x⁻¹ ^ 2) (-2 * r⁻¹ ^ 3) r := by
    simpa only [pow_two] using (hInv.fun_mul hInv).congr_deriv (by ring)
  have h := HasDerivAt.add (hInv.mul_const (koszul cOne k j l))
    (hInvSq.mul_const (koszul (cTwo (A / c) (B / c)) k j l))
  simpa only [gamma, Pi.add_def, neg_mul, sub_eq_add_neg] using h

/-- The chart directional derivative of an acoustic connection coefficient
is the radial derivative weighted by the radial entry of the dual frame. -/
theorem gammaDeriv_eq_chart (c A B r : ℝ) (i k j l : Fin 4) (hr : 0 < r) :
    gammaDeriv (A / c) (B / c) r⁻¹ i k j l =
      dualFrameMatrix c A B r 1 i *
        deriv (fun x : ℝ => gamma (A / c) (B / c) x⁻¹ k j l) r := by
  rw [(gamma_hasDerivAt c A B r k j l hr).deriv]
  fin_cases i <;> simp (config := { decide := true })
    [gammaDeriv, dualFrameMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      div_eq_mul_inv]

/-- The finite curvature expression in terms of actual chart radial
derivatives and chart bracket coefficients. -/
theorem curvature_eq_chart (c A B r : ℝ) (k l i j : Fin 4) (hc : 0 < c) (hr : 0 < r) :
    let a := A / c
    let b := B / c
    let w := r⁻¹
    curvature a b w k l i j =
      dualFrameMatrix c A B r 1 i * deriv (fun x : ℝ => gamma a b x⁻¹ k j l) r -
      dualFrameMatrix c A B r 1 j * deriv (fun x : ℝ => gamma a b x⁻¹ k i l) r +
      ∑ m : Fin 4, (gamma a b w k i m * gamma a b w m j l -
        gamma a b w k j m * gamma a b w m i l -
        chartCommutator c A B r m i j * gamma a b w k m l) := by
  dsimp only
  simp only [curvature, gammaDeriv_eq_chart c A B r _ _ _ _ hr,
    chartCommutator_eq c A B r _ _ _ hc hr]

end SKEFTHawking.DoubleCopy.AcousticCartanDerivatives
