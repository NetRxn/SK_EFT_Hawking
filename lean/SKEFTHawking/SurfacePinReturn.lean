import SKEFTHawking.PinPlusSemicircle

/-!
# The equatorial meridian return in the ADW frame

For travel along axis zero the three transverse generators occur in order
`1, 2, 3`. Axis 1 is tangent to the equatorial surface and axes 2 and 3 form
the normal pair. The signed return is the ordered triple times
`-l.firstSign`, the scalar in `Deck.action`. The Clifford commutation relations recover the tangent
return under twisted conjugation.
-/

namespace SKEFTHawking.SurfacePinReturn

open ADW.FiniteGrassmannCoframe Matrix PinPlusSpinorRestriction PinPlusSpinorTower
open PinPlusSymbol

noncomputable section

private theorem dirac_zero : diracIndex.symm 0 = Sum.inl 0 := rfl
private theorem dirac_one : diracIndex.symm 1 = Sum.inl 1 := rfl
private theorem dirac_two : diracIndex.symm 2 = Sum.inr 0 := rfl
private theorem dirac_three : diracIndex.symm 3 = Sum.inr 1 := rfl
private theorem dirac_two_mk (h : 2 < 4) : diracIndex.symm ⟨2, h⟩ = Sum.inr 0 := rfl
private theorem dirac_three_mk (h : 3 < 4) : diracIndex.symm ⟨3, h⟩ = Sum.inr 1 := rfl

private theorem clifford_apply (z : ℂ × (Fin 4 → ℂ)) (v : Spinor) :
    clifford z v =
      let t := z.1
      let a := z.2 3 - Complex.I * z.2 2
      let b := -z.2 1 - Complex.I * z.2 0
      let c := z.2 1 - Complex.I * z.2 0
      let d := z.2 3 + Complex.I * z.2 2
      ![t * v 0 + a * v 2 + b * v 3, t * v 1 + c * v 2 + d * v 3,
        d * v 0 - b * v 1 - t * v 2, a * v 1 - c * v 0 - t * v 3] := rfl

private theorem gamma_apply (i : Fin 4) (v : Spinor) :
    gamma i *ᵥ v = clifford (0, Pi.single i 1) v := by
  rw [clifford_apply]
  funext j
  fin_cases i <;> fin_cases j <;>
    simp +decide [gamma, reindex_apply, dirac_zero, dirac_one, dirac_two, dirac_three,
      q, σ_x, σ_y, σ_z, conjTranspose_apply, mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val, Matrix.cons_val', neg_mul]

private theorem gamma5_apply (v : Spinor) : gamma5 *ᵥ v = clifford (1, 0) v := by
  rw [clifford_apply]
  funext j
  fin_cases j <;>
    norm_num [gamma5, reindex_apply, dirac_zero, dirac_one, dirac_two, dirac_three,
      dirac_two_mk, dirac_three_mk, mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val,
      Matrix.cons_val', Matrix.one_apply]

/-- The coordinate Pin⁺ symbol is the ADW matrix product of chirality and the axis. -/
theorem symbol_matrix (i : Fin 4) (v : Spinor) :
    C i v = (gamma5 * gamma i) *ᵥ v := by
  rw [← mulVec_mulVec, gamma_apply, gamma5_apply]
  rfl

/-- A complex matrix commuting with all four ADW generators is scalar. -/
theorem gamma_central (A : Matrix (Fin 4) (Fin 4) ℂ) (h : ∀ i, Commute A (gamma i)) :
    ∃ c : ℂ, A = c • 1 := by
  have h5 : Commute A gamma5 := by
    rw [← gamma_order_chirality]
    exact (((h 0).mul_right (h 1)).mul_right (h 2)).mul_right (h 3)
  have hs (i : Fin 4) (v : Spinor) : A.mulVecLin (C i v) = C i (A.mulVecLin v) := by
    rw [symbol_matrix, symbol_matrix, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      mulVec_mulVec, (h5.mul_right (h i)).eq]
  obtain ⟨c, hc⟩ := PinPlusSymbol.commutant A.mulVecLin hs
  refine ⟨c, Matrix.mulVec_injective ?_⟩
  funext v
  rw [smul_mulVec, one_mulVec]
  exact hc v

theorem axis_sq (i : Fin 4) : gamma i * gamma i = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec, gamma_apply, gamma_apply, clifford_square, one_mulVec]
  simp [Pi.single_apply, ite_pow]

private theorem chirality_anticommutes (i : Fin 4) :
    gamma5 * gamma i = -(gamma i * gamma5) := by
  apply Matrix.mulVec_injective
  funext v
  rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, gamma_apply, gamma_apply,
    gamma5_apply, gamma5_apply]
  apply eq_neg_of_add_eq_zero_left
  simpa using clifford_anticomm (1, 0) (0, Pi.single i 1) v

/-- Distinct ambient Clifford axes anticommute in the ADW representation. -/
theorem axis_anticommutes {i j : Fin 4} (h : i ≠ j) :
    gamma i * gamma j = -(gamma j * gamma i) := by
  apply Matrix.mulVec_injective
  funext v
  rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [gamma_apply]
  apply eq_neg_of_add_eq_zero_left
  simpa [Pi.single_apply, h, Ne.symm h] using
    clifford_anticomm (0, Pi.single i 1) (0, Pi.single j 1) v

theorem axisZero_anticommutes (i : Fin 3) :
    gamma 0 * gamma i.succ = -(gamma i.succ * gamma 0) :=
  axis_anticommutes (Fin.succ_ne_zero i).symm

/-- The unsigned transverse triple, ordered as the surface axis followed by the normal pair. -/
def triple : Matrix (Fin 4) (Fin 4) ℂ := gamma 1 * (gamma 2 * gamma 3)

/-- Identify the product on the actual parallel frame along the zeroth semicircle. -/
theorem triple_frame (t : ℝ) (v : Spinor) :
    triple *ᵥ v =
      clifford (PinPlusAngularOperator.complexify (Semicircle.frame 0 1 t))
        (clifford (PinPlusAngularOperator.complexify (Semicircle.frame 0 2 t))
          (clifford (PinPlusAngularOperator.complexify (Semicircle.frame 0 3 t)) v)) := by
  have h (i : Fin 4) (hi : i ≠ 0) :
      PinPlusAngularOperator.complexify (Semicircle.frame 0 i t) = (0, Pi.single i 1) := by
    ext j <;> simp [PinPlusAngularOperator.complexify, Semicircle.frame, hi, Pi.single_apply]
    split <;> simp
  rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), triple, ← mulVec_mulVec,
    ← mulVec_mulVec, gamma_apply, gamma_apply, gamma_apply]

private theorem triple_eq : triple = gamma 0 * gamma5 := by
  have h : gamma 0 * triple = gamma5 := by
    simpa only [triple, mul_assoc] using gamma_order_chirality
  rw [← h, ← mul_assoc, axis_sq, one_mul]

private theorem axisZero_symbol (v : Spinor) : C 0 v = (-triple) *ᵥ v := by
  rw [symbol_matrix, triple_eq, chirality_anticommutes]

/-- The axis-zero return is the ordered triple times the scalar in `Deck.action`. -/
theorem returned_zero (l : Deck.Sign) (v : Spinor) :
    Semicircle.returned l 0 v = (l.firstSign : ℂ) • ((-triple) *ᵥ v) := by
  rw [Semicircle.return_formula, axisZero_symbol]

/-- The unsigned transverse triple has square minus the identity. -/
theorem triple_sq : triple * triple = -1 := by
  apply Matrix.mulVec_injective
  funext v
  have h (u : Spinor) : triple *ᵥ u = -C 0 u := by
    simpa only [neg_mulVec, neg_neg] using congrArg Neg.neg (axisZero_symbol u).symm
  rw [← mulVec_mulVec, h, h, map_neg, Semicircle.C_square, neg_neg, neg_mulVec, one_mulVec]

/-- The triple anticommutes with the longitudinal Clifford axis. -/
theorem triple_anticommutes_zero : triple * gamma 0 = -(gamma 0 * triple) := by
  rw [triple_eq, mul_assoc, chirality_anticommutes, mul_neg]

/-- The triple commutes with every transverse Clifford axis. -/
theorem triple_commutes_succ (i : Fin 3) : Commute triple (gamma i.succ) := by
  change triple * gamma i.succ = gamma i.succ * triple
  rw [triple_eq, mul_assoc, chirality_anticommutes, mul_neg, ← mul_assoc,
    axisZero_anticommutes, neg_mul, neg_neg, mul_assoc]

end
end SKEFTHawking.SurfacePinReturn
