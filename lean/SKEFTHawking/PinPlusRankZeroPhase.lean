import SKEFTHawking.PinPlusKTPhaseDescent
import SKEFTHawking.PinPlusProjectiveDescent

/-!
# Phase detection on rank-zero representatives

An invariant of the actual bordism relation can replace the signature row
if it detects triviality on the rank-zero sector. Under a negative eighth
power and a rank-zero representative for the eighth multiple, detection
is equivalent to the two-value sector bound. The equivalence keeps this
geometric cost explicit. No invariant or reduction is assumed to exist.
-/

namespace SKEFTHawking.PinPlusKTPhaseDescent.SmoothPhase
open PinPlusKTKernelSector PinPlusKTExtension PinPlusKTAssemblyResiduals
open PinPlusProjectiveDescent T2TangentialBordism PinPlusCharPairData

variable {k : WithTop ℕ∞} (P : SmoothPhase k)

/-- Only the rank of the enhancement must vanish. The surface can be nonempty. -/
def DetectsRankZero : Prop :=
  ∀ p : Rep k, p.2.n = 0 → P.eval p = 1 →
    T2DataBordismGrp.mk (pinPlusCharPairData (residualProvK k)) p = 0

local notation "G" => T2DataBordismGrp (pinPlusCharPairData (residualProvK k))

theorem detects_of_sector (h : P.eval rp4Rep ^ 8 = -1)
    (hs : SpinImageIsTwo (residualProvK k)) : P.DetectsRankZero := by
  intro p hp hv
  rcases hs (T2DataBordismGrp.mk (pinPlusCharPairData (residualProvK k)) p)
    ⟨p, hp, rfl⟩ with e | e
  · exact e
  · change (P.descend (T2DataBordismGrp.mk (pinPlusCharPairData (residualProvK k)) p)).toMul
      = 1 at hv
    rw [e, P.kernel_value, h] at hv
    norm_num at hv

theorem detects_sector (hd : P.DetectsRankZero) (x : G)
    (hx : EmptySigmaRepresentable (residualProvK k) x) (hv : (P.descend x).toMul = 1) :
    x = 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact hd p hp hv

theorem sector_iff_detection (h : P.eval rp4Rep ^ 8 = -1)
    (h8 : EmptySigmaRepresentable (residualProvK k) (ktKernelRep (residualProvK k))) :
    SpinImageIsTwo (residualProvK k) ↔ P.DetectsRankZero := by
  refine ⟨P.detects_of_sector h, ?_⟩
  intro hd x hx
  have mul (a b : Additive ℂ) : (a + b).toMul = a.toMul * b.toMul := rfl
  have h2 := emptySigmaRepresentable_two_torsion _ _ hx
  have hs : (P.descend x).toMul ^ 2 = 1 := by
    rw [pow_two, ← mul, ← map_add, h2, map_zero]
    rfl
  rcases sq_eq_one_iff.mp hs with hp | hn
  · exact Or.inl (P.detects_sector hd x hx hp)
  · right
    have hz := P.detects_sector hd _ (emptySigmaRepresentable_add _ hx h8) (by
      rw [map_add, mul, hn, P.kernel_value, h]
      norm_num)
    exact add_right_cancel (hz.trans (emptySigmaRepresentable_two_torsion _ _ h8).symm)

/-- Conditional assembly at fixed regularity, without an integer signature. -/
theorem equiv_of_projective_descent (h : P.eval rp4Rep ^ 8 = -1)
    (h8 : EmptySigmaRepresentable (residualProvK k) (ktKernelRep (residualProvK k)))
    (hd : StrictProjectiveDescent (residualProvK k)) (ht : P.DetectsRankZero) :
    Nonempty (G ≃+ ZMod 16) :=
  kt_equiv_zmod16_of_sector _ (kernelReducesToSpin_of_descent _ h8 hd)
    ((P.sector_iff_detection h h8).mpr ht) (P.ktNonSplit h)

end SKEFTHawking.PinPlusKTPhaseDescent.SmoothPhase
