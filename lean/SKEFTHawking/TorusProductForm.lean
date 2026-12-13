import SKEFTHawking.ArfInvariant
import SKEFTHawking.BrownSurgeryReduction
import SKEFTHawking.CharSurfacePDTransport

/-!
# Quadratic enhancement with vanishing product-basis values

On the abstract genus-one symplectic plane, the values zero on the two
coordinate generators specify a unique `ZMod 4` refinement. Its Brown invariant
is zero. A shift that changes both generator values to two has Brown invariant
four. The older `hyperbolic2` witness is a different shift of Brown invariant
zero. Connecting these coordinates and values to a geometric construction
requires separate input.
-/

namespace SKEFTHawking.SurfaceAdapted

open Brown CharSurfacePDTransport

/-- The enhancement determined by the two zero values on the product basis. -/
def productForm : Z4Quadratic (Fin 2) where
  q x := embed2 (x 0 * x 1)
  B := hyperbolic2.B
  refine' := by decide
  B_add_left := hyperbolic2.B_add_left
  B_symm := hyperbolic2.B_symm
  nondeg := hyperbolic2.nondeg

/-- Both enhancements refine the same symplectic pairing. -/
theorem productForm_B : productForm.B = hyperbolic2.B := rfl

theorem productForm_on_basis :
    productForm.q ![1, 0] = 0 ∧ productForm.q ![0, 1] = 0 := by decide

theorem productForm_q_one : productForm.q ![1, 1] = 2 := by decide

private theorem productCoordinates (x : Arf.V) :
    x = 0 ∨ x = Arf.e0 ∨ x = Arf.e1 ∨ x = Arf.e0 + Arf.e1 := by
  revert x
  decide

/-- The pairing and the two generator values determine the entire refinement. -/
theorem productForm_unique (Q : Z4Quadratic (Fin 2)) (hB : Q.B = hyperbolic2.B)
    (h0 : Q.q ![1, 0] = 0) (h1 : Q.q ![0, 1] = 0) : Q = productForm := by
  apply Z4Quadratic.ext
  funext x
  rcases productCoordinates x with rfl | rfl | rfl | rfl
  · rw [Q.q_zero, productForm.q_zero]
  · exact h0.trans productForm_on_basis.1.symm
  · exact h1.trans productForm_on_basis.2.symm
  · rw [Q.refine', productForm.refine', h0, h1, productForm_on_basis.1,
      productForm_on_basis.2, hB, productForm_B]

/-- The Gaussian integer sum consists of three positive units and one negative unit. -/
theorem productForm_gaussSum4 : gaussSum4 productForm.q = 2 := by
  rw [gaussSum4, Arf.sum_univ_V]
  decide

theorem productForm_brown : productForm.brown = 0 := by
  have hg : gaussSum4 productForm.q = zeta4 3 * (1 + I) ^ Fintype.card (Fin 2) := by
    rw [productForm_gaussSum4, Fintype.card_fin]
    decide
  have h := zeta4_mul_pow_right_inj (productForm.gaussSum4_eq_brownUnit.symm.trans hg)
  rw [Z4Quadratic.brown, h, Fintype.card_fin]
  decide

/-- Translating by the sum of the generators changes both generator values. -/
theorem productForm_shift_one_on_basis :
    (productForm.shift ![1, 1]).q ![1, 0] = 2 ∧
      (productForm.shift ![1, 1]).q ![0, 1] = 2 := by decide

theorem productForm_shift_one_brown : (productForm.shift ![1, 1]).brown = 4 := by
  have h := productForm.brown_shift ![1, 1]
  rw [productForm_q_one, productForm_brown] at h
  rw [eq_sub_of_add_eq h]
  decide

/-- The Taylor-coordinate witness is the shift along the first generator. -/
theorem hyperbolic2_eq_productForm_shift : hyperbolic2 = productForm.shift ![1, 0] := by
  apply Z4Quadratic.ext
  funext x
  change embed2 (x 1 + x 0 * x 1) = embed2 (x 0 * x 1) + embed2 (1 * x 1 + 0 * x 0)
  rw [one_mul, zero_mul, add_zero, embed2_add, add_comm]

theorem hyperbolic2_ne_productForm : hyperbolic2 ≠ productForm := by
  intro h
  have hq := congrArg (fun Q : Z4Quadratic (Fin 2) ↦ Q.q ![0, 1]) h
  exact (show hyperbolic2.q ![0, 1] ≠ productForm.q ![0, 1] from by decide) hq

theorem hyperbolic2_brown_eq_productForm : hyperbolic2.brown = productForm.brown := by
  rw [hyperbolic2_eq_productForm_shift]
  have h := productForm.brown_shift ![1, 0]
  simpa [productForm_on_basis.1] using h

end SKEFTHawking.SurfaceAdapted
