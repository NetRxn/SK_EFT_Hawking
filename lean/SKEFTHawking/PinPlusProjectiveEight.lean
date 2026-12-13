import SKEFTHawking.PinPlusCircleBlocks
import SKEFTHawking.KTCompletenessTether
import SKEFTHawking.PinPlusKTPhaseDescent

/-!
# The eight-copy kernel representative has no single attaching circle

Take three successive doubles of the projective characteristic pair.
The eight projective planes have diagonal polar form and only one component
can be hit by a continuous circle. If the eighth multiple is nonzero, excluding
the zero bordism class from the old universal supply therefore cannot repair it.
The argument neither assumes non-splitting for the circle obstruction nor rules
out a different representative of lower rank.
-/

open scoped Manifold
namespace SKEFTHawking.PinPlusProjectiveEight
open SingularCohomologyMod2 SingularHomologyMod2 SingularKroneckerBasisBridge
open Brown Brown.Z4Quadratic CharSurfacePDTransport PinPlusCharPairData
open T2TangentialBordism TangentialDataBordism KTCompletenessTether PinPlusKTExtension
open PinPlusKTPhaseDescent PinPlusKTAssemblyResiduals PinPlusCircleBlocks

noncomputable section

def DotPolar {n : ℕ} (Q : Z4Quadratic (Fin n)) : Prop :=
  ∀ x y, Q.B x y = ∑ i, x i * y i

theorem dot_sum {m n : ℕ} {Q : Z4Quadratic (Fin m)} {R : Z4Quadratic (Fin n)}
    (hQ : DotPolar Q) (hR : DotPolar R) :
    DotPolar ((orthSum Q R).reindex finSumFinEquiv) := by
  intro x y
  rw [← Equiv.sum_comp finSumFinEquiv (fun i ↦ x i * y i), Fintype.sum_sum_type]
  simp only [reindex, orthSum, hQ _ _, hR _ _]

theorem gram_id {n : ℕ} {Q : Z4Quadratic (Fin n)} (h : DotPolar Q) (x : Fin n → ZMod 2) :
    gramMap Q x = x := by
  funext i
  rw [gramMap_apply, h]
  simp [Pi.single_apply]

variable {k : WithTop ℕ∞}

def twice (p : Rep k) : Rep k :=
  ⟨p.1.sum p.1, charPairBundledSumStr p.2 p.2⟩

def eight : Rep k := twice (twice (twice rp4Rep))

theorem eight_rank : (eight (k := k)).2.n = 8 := rfl

theorem twice_class (p : Rep k) :
    T2DataBordismGrp.mk (pinPlusCharPairData (residualProvK k)) (twice p) =
      2 • T2DataBordismGrp.mk (pinPlusCharPairData (residualProvK k)) p := by
  rw [two_smul]
  rfl

theorem eight_class :
    T2DataBordismGrp.mk (pinPlusCharPairData (residualProvK k)) eight =
      ktKernelRep (residualProvK k) := by
  rw [eight,twice_class,twice_class,twice_class,smul_smul,smul_smul]
  rfl

theorem eight_brown :
    charPairBrown (residualProvK k)
      (T2DataBordismGrp.mk (pinPlusCharPairData (residualProvK k)) eight) = 0 := by
  rw [eight_class, charPairBrown_ktKernelRep]

theorem eight_dot : DotPolar (eight (k := k)).2.q := by
  have h : DotPolar (rp4Rep (k := k)).2.q := fun _ _ ↦ rfl
  have step (p : Rep k) (hp : DotPolar p.2.q) : DotPolar (twice p).2.q :=
    dot_sum hp hp
  exact step _ (step _ (step _ h))

theorem not_unit {n : ℕ} {Q : Z4Quadratic (Fin n)} (h : DotPolar Q)
    {x : Fin n → ZMod 2} (hq : Q.q x = 0) (i : Fin n) : x ≠ Pi.single i 1 := by
  intro hx
  have h0 := Q.B_self_eq_zero_of_q_eq_zero hq
  rw [h, hx] at h0
  simp [Pi.single_apply] at h0

theorem eight_support : UnitSupport (eight (k := k)).2.basis := by
  have step (p : Rep k) (h : UnitSupport p.2.basis) : UnitSupport (twice p).2.basis :=
    unitSupport_sumBasis p.2.basis p.2.basis h h
  exact step _ (step _ (step _ (unitSupport_one (rp4Rep (k := k)).2.basis)))

theorem no_attachment {p : Rep k} (hd : DotPolar p.2.q) (hs : UnitSupport p.2.basis)
    {x : Fin p.2.n → ZMod 2} (hx : x ≠ 0) (hq : p.2.q.q x = 0) :
    IsEmpty (IsotropicFramedAttachingDatum (residualProvK k) p x) := by
  constructor
  intro d
  have he := d.evaluations
  unfold PinPlusCircleAttachment.circleImage at he
  rw [← d.fund_eq, gram_id hd] at he
  rcases hs d.f d.fund with h | ⟨i, hi⟩
  · exact hx (he.symm.trans h)
  · exact not_unit hd hq i (he.symm.trans hi)

/-- The obstruction concerns this representative regardless of its bordism class. -/
theorem no_eight_attachment {x : Fin (eight (k := k)).2.n → ZMod 2}
    (hx : x ≠ 0) (hq : (eight (k := k)).2.q.q x = 0) :
    IsEmpty (IsotropicFramedAttachingDatum (residualProvK k) eight x) :=
  no_attachment (p := eight) eight_dot eight_support hx hq

/-- Conditional on non-splitting, even a supply restricted to nonzero classes fails. -/
theorem no_nonzero_supply (h : KTNonSplit (residualProvK k)) :
    ¬ ∀ p : Rep k, charPairBrown (residualProvK k)
      (T2DataBordismGrp.mk (pinPlusCharPairData (residualProvK k)) p) = 0 →
      0 < p.2.n →
      T2DataBordismGrp.mk (pinPlusCharPairData (residualProvK k)) p ≠ 0 →
      ∃ x, x ≠ 0 ∧ p.2.q.q x = 0 ∧
        Nonempty (IsotropicFramedAttachingDatum (residualProvK k) p x) := by
  intro H
  obtain ⟨x, hx, hq, ⟨d⟩⟩ := H eight eight_brown (by rw [eight_rank]; decide)
    (by rw [eight_class]; exact h)
  exact (no_eight_attachment hx hq).false d

end
end SKEFTHawking.PinPlusProjectiveEight
