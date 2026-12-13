import SKEFTHawking.SurfaceOverlapSelection

/-!
# Orientation of the transverse Clifford product

The second and third rows contribute the first column of the adjugate.
For an orthogonal matrix this is the first row scaled by the determinant.
Thus the ordered product records the orientation of the transverse frame.
-/

namespace SKEFTHawking.SurfaceNormalOrientation

open SurfaceComparison Matrix

noncomputable section

/-- Clifford multiplication by a vector in the ordered transverse frame. -/
def transverseRow (X Y Z : Mat) (v : Fin 3 → ℝ) : Mat :=
  (v 0 : ℂ) • X + (v 1 : ℂ) • Y + (v 2 : ℂ) • Z

private theorem transverse_pair (X Y Z : Mat)
    (hX : X * X = 1) (hY : Y * Y = 1) (hZ : Z * Z = 1)
    (hXY : X * Y = -(Y * X)) (hXZ : X * Z = -(Z * X)) (hYZ : Y * Z = -(Z * Y))
    (u v : Fin 3 → ℝ) :
    transverseRow X Y Z u * transverseRow X Y Z v =
      ((u ⬝ᵥ v : ℝ) : ℂ) • (1 : Mat) +
      ((u 1 * v 2 - u 2 * v 1 : ℝ) : ℂ) • (Y * Z) -
      ((-(u 0 * v 2) + u 2 * v 0 : ℝ) : ℂ) • (X * Z) +
      ((u 0 * v 1 - u 1 * v 0 : ℝ) : ℂ) • (X * Y) := by
  simp only [transverseRow, dotProduct, Fin.sum_univ_three, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, hX, hY, hZ, hXY, hXZ, hYZ]
  module

private theorem transverse_dual (X Y Z : Mat)
    (hX : X * X = 1) (hY : Y * Y = 1) (hZ : Z * Z = 1)
    (hXY : X * Y = -(Y * X)) (hXZ : X * Z = -(Z * X)) (hYZ : Y * Z = -(Z * Y))
    (v : Fin 3 → ℝ) :
    transverseRow X Y Z v * (X * (Y * Z)) =
      (v 0 : ℂ) • (Y * Z) - (v 1 : ℂ) • (X * Z) + (v 2 : ℂ) • (X * Y) := by
  have hx : X * (X * (Y * Z)) = Y * Z := by rw [← mul_assoc, hX, one_mul]
  have hy : Y * (X * (Y * Z)) = -(X * Z) := by
    rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr hXY, neg_mul, mul_assoc, ← mul_assoc Y, hY, one_mul]
  have hz : Z * (X * (Y * Z)) = X * Y := by
    rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr hXZ, neg_mul, mul_assoc, ← mul_assoc Z,
      ← neg_eq_iff_eq_neg.mpr hYZ, neg_mul, mul_assoc, hZ, mul_one, mul_neg, neg_neg]
  rw [transverseRow, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    hx, hy, hz, smul_neg, sub_eq_add_neg]

/-- An orthogonal recombination changes the ordered Clifford product by its determinant. -/
theorem transverse_volume (X Y Z : Mat)
    (hX : X * X = 1) (hY : Y * Y = 1) (hZ : Z * Z = 1)
    (hXY : X * Y = -(Y * X)) (hXZ : X * Z = -(Z * X)) (hYZ : Y * Z = -(Z * Y))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * Rᵀ = 1) :
    transverseRow X Y Z (R 0) * (transverseRow X Y Z (R 1) * transverseRow X Y Z (R 2)) =
      (R.det : ℂ) • (X * (Y * Z)) := by
  have h00 : R 0 ⬝ᵥ R 0 = 1 := by
    change (R * Rᵀ) 0 0 = 1
    rw [hR, one_apply_eq]
  have h12 : R 1 ⬝ᵥ R 2 = 0 := by
    change (R * Rᵀ) 1 2 = 0
    rw [hR, one_apply_ne (by decide)]
  have hsq : transverseRow X Y Z (R 0) * transverseRow X Y Z (R 0) = 1 := by
    rw [transverse_pair X Y Z hX hY hZ hXY hXZ hYZ, h00]
    simp [mul_comm]
  have hadj : adjugate R = R.det • Rᵀ := by
    calc
      _ = adjugate R * (R * Rᵀ) := by rw [hR, mul_one]
      _ = _ := by rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
  have hp : transverseRow X Y Z (R 1) * transverseRow X Y Z (R 2) =
      (R.det : ℂ) • (transverseRow X Y Z (R 0) * (X * (Y * Z))) := by
    rw [transverse_pair X Y Z hX hY hZ hXY hXZ hYZ, h12, Complex.ofReal_zero, zero_smul,
      zero_add, transverse_dual X Y Z hX hY hZ hXY hXZ hYZ]
    have he : ∀ i, ((adjugate R i 0 : ℝ) : ℂ) = (R.det : ℂ) * R 0 i := by
      intro i
      rw [hadj, Matrix.smul_apply, smul_eq_mul, transpose_apply, Complex.ofReal_mul]
    rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, ← he, ← he, ← he,
      adjugate_fin_three]
    rfl
  rw [hp, mul_smul_comm, ← mul_assoc, hsq, one_mul]

end
end SKEFTHawking.SurfaceNormalOrientation
