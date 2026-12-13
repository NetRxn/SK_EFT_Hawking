import SKEFTHawking.Spin4VectorGenerators

/-!
# Quaternion vector generators with a complementary curvature action

On the four vector axes, the two I generators square to minus the projection.
On the six complementary axes we require one ordered product to vanish. Hence the
product of the combined squares recovers the projection, even when neither
curvature block vanishes. This is a calculation in the associative algebra for
testing commutation only. Identifying these blocks in a model remains an input.
-/

namespace SKEFTHawking.ADW.Spin4VectorCarrier
open Spin10.Exterior Matrix

noncomputable section

variable (e : Fin 4 ↪ Axis) (B : Turn → Matrix Axis Axis ℝ)

/-- Each curvature matrix is supported off the four embedded vector axes. -/
structure CurvatureSupport : Prop where
  row : ∀ r i x, B r (e i) x = 0
  col : ∀ r i x, B r x (e i) = 0

/-- The vector orbit derivative together with the complementary block. -/
def combinedGenerator (r : Turn) : Matrix Axis Axis ℝ := generator e r + B r

/-- Projection onto the four embedded vector axes. -/
def vectorProjection : Matrix Axis Axis ℝ := ∑ i, Matrix.single (e i) (e i) 1

theorem generator_sq (r : Turn) :
    generator e r * generator e r = -vectorProjection e := by
  cases r <;>
    simp +decide [generator_leftI, generator_rightI, generator_leftJ, generator_rightJ,
      vectorProjection, Fin.sum_univ_four, planeRotation, add_mul, mul_add, sub_mul, mul_sub] <;>
    abel

private theorem projection_mul_generator (r : Turn) :
    vectorProjection e * generator e r = generator e r := by
  cases r <;>
    simp +decide [generator_leftI, generator_rightI, generator_leftJ, generator_rightJ,
      vectorProjection, Fin.sum_univ_four, planeRotation, add_mul, mul_add, mul_sub]

private theorem generator_mul_projection (r : Turn) :
    generator e r * vectorProjection e = generator e r := by
  rw [← neg_neg (vectorProjection e), ← generator_sq e r, mul_neg, ← mul_assoc,
    generator_sq, neg_mul, neg_neg, projection_mul_generator]

private theorem projection_mul_block (h : CurvatureSupport e B) (r : Turn) :
    vectorProjection e * B r = 0 := by
  rw [vectorProjection, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  ext x y
  by_cases hx : x = e i <;> simp [hx, h.row]

private theorem block_mul_projection (h : CurvatureSupport e B) (r : Turn) :
    B r * vectorProjection e = 0 := by
  rw [vectorProjection, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  ext x y
  by_cases hy : y = e i <;> simp [hy, h.col]

private theorem combined_sq (h : CurvatureSupport e B) (r : Turn) :
    combinedGenerator e B r * combinedGenerator e B r =
      -vectorProjection e + B r * B r := by
  have hv : generator e r * B r = 0 := by
    rw [← generator_mul_projection e r, mul_assoc, projection_mul_block e B h, mul_zero]
  have hb : B r * generator e r = 0 := by
    rw [← projection_mul_generator e r, ← mul_assoc, block_mul_projection e B h, zero_mul]
  simp [combinedGenerator, add_mul, mul_add, hv, hb, generator_sq]

/-- One ordered annihilation suffices to extract the projection by multiplication. -/
theorem combined_projection (h : CurvatureSupport e B)
    (hop : B .leftI * B .rightI = 0) :
    combinedGenerator e B .leftI ^ 2 * combinedGenerator e B .rightI ^ 2 =
      vectorProjection e := by
  have hp : vectorProjection e * vectorProjection e = vectorProjection e := by
    calc
      _ = vectorProjection e * -(generator e .leftI * generator e .leftI) := by
        rw [generator_sq, neg_neg]
      _ = _ := by rw [mul_neg, ← mul_assoc, projection_mul_generator, generator_sq, neg_neg]
  rw [pow_two, pow_two, combined_sq e B h, combined_sq e B h, add_mul, mul_add, mul_add,
    neg_mul_neg, hp, neg_mul, ← mul_assoc, projection_mul_block e B h, zero_mul,
    mul_neg, mul_assoc, block_mul_projection e B h, mul_zero, mul_assoc,
    ← mul_assoc (B .leftI) (B .rightI), hop]
  simp

/-- Only commutation is propagated through the product, with no Lie membership claim. -/
theorem commute_vector_of_combined (h : CurvatureSupport e B)
    (hop : B .leftI * B .rightI = 0) (J : Matrix Axis Axis ℝ)
    (hc : ∀ r, Commute (combinedGenerator e B r) J) (r : Turn) :
    Commute (generator e r) J := by
  have hp := ((hc .leftI).pow_left 2).mul_left ((hc .rightI).pow_left 2)
  rw [combined_projection e B h hop] at hp
  simpa [combinedGenerator, mul_add, projection_mul_generator, projection_mul_block e B h]
    using hp.mul_left (hc r)

/-- The two pairs of signed derivatives recover rotations sharing the unit axis.
No common real complex structure survives the combined action. -/
theorem curvature_obstruction (h : CurvatureSupport e B)
    (hop : B .leftI * B .rightI = 0) (J : Matrix Axis Axis ℝ) (hJ : J * J = -1)
    (hc : ∀ r, Commute (combinedGenerator e B r) J) : False := by
  have hv := commute_vector_of_combined e B h hop J hc
  refine shared_axis_obstruction (a := e 0) (b := e 1) (c := e 2)
    (by simp) (by simp) (by simp) J hJ ?_ ?_
  · have he : (1 / 2 : ℝ) • (generator e .rightI - generator e .leftI) =
        planeRotation (e 0) (e 1) := by
      rw [generator_rightI, generator_leftI]
      module
    rw [← he]
    exact ((hv .rightI).sub_left (hv .leftI)).smul_left _
  · have he : (1 / 2 : ℝ) • (generator e .rightJ - generator e .leftJ) =
        planeRotation (e 0) (e 2) := by
      rw [generator_rightJ, generator_leftJ]
      module
    rw [← he]
    exact ((hv .rightJ).sub_left (hv .leftJ)).smul_left _

/-- Full even-sector closure conditional on the complementary action, skewness,
visible-sector preservation by the extra terms, and stability under the total operators. -/
theorem top_of_curvature_generators (h : CurvatureSupport e B)
    (hop : B .leftI * B .rightI = 0) (skew : ∀ r x y, B r x y = -B r y x)
    {W : Submodule ℂ State} (hw : visible ≤ W)
    (T : Turn → Module.End ℂ State) (hT : ∀ r, ∀ v ∈ visible, T r v ∈ visible)
    (stable : ∀ r, ∀ v ∈ W, (T r + spinGenerator (combinedGenerator e B r)) v ∈ W) :
    W = ⊤ := by
  have hs (r : Turn) (x y : Axis) :
      combinedGenerator e B r x y = -combinedGenerator e B r y x := by
    simp only [combinedGenerator, Matrix.add_apply, generator_skew e r x y, skew r x y]
    abel
  letI : LieRing (Matrix Axis Axis ℝ) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℝ (Matrix Axis Axis ℝ) := LieAlgebra.ofAssociativeAlgebra
  apply top_of_no_complex_structure (combinedGenerator e B) hw hs T hT stable
  intro J hJ hc
  exact curvature_obstruction e B h hop J hJ fun r ↦
    hc _ (LieSubalgebra.subset_lieSpan (Set.mem_range_self r))

end
end SKEFTHawking.ADW.Spin4VectorCarrier
