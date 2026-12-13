import SKEFTHawking.SurfaceEquatorialLift

/-!
# Ordered compensation on opposite sheets

At any opposite-sheet overlap the source representative determines a perpendicular
direction by a positive quarter turn of its radial projection. Use its lift with
the ordered normal pair as the reference. The transition and reference may be
conjugated together. The test presupposes this ordering and the projective polar
form. It constructs neither holonomy nor an intrinsic enhancement on bordisms.
-/

namespace SKEFTHawking.SurfaceNormalOrientation

open RP2PointSet SurfaceComparison SurfaceDoubleLift PinPlusSymbol Brown Brown.Z4Quadratic

noncomputable section

/-- Reference before applying the deck sign, in the order of the source coordinates. -/
def overlapReference (x : S2) : Mat :=
  lift (-x.val 2 / rho x) (x.val 1 / rho x)

/-- The transition on opposite sheets selects the refinement with the matching sign. -/
theorem overlap_selects (l : Deck.Sign) {i j : S2} {p : RP2}
    (hp : p ∈ region i ∩ region j) (hop : sheet j p = -sheet i p)
    (Q : Z4Quadratic (Fin 1)) (hQ : Q.B = (stdQuadratic 1).B) :
    lifts l i j p * turn (overlapReference (sheet i p)) ((Q.q testVector).val * Real.pi) = -1 ↔
      Q = candidate l := by
  have hr := rho_ne (sheet i p) (sheet_info hp.1).2.2 (hop ▸ (sheet_info hp.2).2.2)
  let J := overlapReference (sheet i p)
  have hJ : J * J = -1 := square _ _ (across (sheet i p) hr).unit
  have hl : lifts l i j p = (-(l.firstSign : ℂ)) • J := by
    rw [lifts, hop, changeLift, if_neg (Ne.symm (ne_neg_of_mem_unit_sphere ℝ _))]
    rfl
  have hm : (1 : Mat) ≠ -1 := by
    intro he
    have e := congrArg (fun A : Mat ↦ A 0 0) he
    norm_num at e
  have hn : stdQuadratic 1 ≠ neg (stdQuadratic 1) := by
    intro he
    exact (show (stdQuadratic 1).q 1 ≠ (neg (stdQuadratic 1)).q 1 by decide)
      (congrArg (fun R ↦ R.q 1) he)
  rw [hl, turn_mul_pi J hJ, testVector_one]
  rcases alternatives Q hQ with rfl | rfl <;> cases l <;>
    simp [candidate, PinPlusSpectralResponse.Lift.firstSign,
      show ((stdQuadratic 1).q 1).val = 1 by decide,
      show ((neg (stdQuadratic 1)).q 1).val = 3 by decide, pow_succ, hJ, hm, hn, Ne.symm hn]

/-- A simultaneous change of spinor coordinates preserves the ordered test. -/
theorem conjugated_overlap_selects (U : Matˣ) (l : Deck.Sign) {i j : S2} {p : RP2}
    (hp : p ∈ region i ∩ region j) (hop : sheet j p = -sheet i p)
    (Q : Z4Quadratic (Fin 1)) (hQ : Q.B = (stdQuadratic 1).B) :
    (↑U * lifts l i j p * ↑U⁻¹) *
      turn (↑U * overlapReference (sheet i p) * ↑U⁻¹) ((Q.q testVector).val * Real.pi) = -1 ↔
      Q = candidate l := by
  let e := MulSemiringAction.toAlgEquiv ℂ Mat (ConjAct.toConjAct U)
  conv_rhs => rw [← overlap_selects l hp hop Q hQ, ← e.injective.eq_iff]
  simp only [turn, map_mul, map_add, map_smul, map_neg, map_one]
  rfl

end
end SKEFTHawking.SurfaceNormalOrientation
