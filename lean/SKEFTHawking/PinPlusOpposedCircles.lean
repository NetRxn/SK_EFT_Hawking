import SKEFTHawking.KTCompletenessTether
import SKEFTHawking.RP4CharPairWitness
import SKEFTHawking.PinPlusCharPairNegRealization
import SKEFTHawking.PinPlusCylComponentClsIdentDisc

/-!
# A disconnected obstruction to single-circle surgery

The reversed projective witness plus the original has zero bordism class.
Its characteristic surface is the disjoint union of two projective planes.
The nonzero isotropic vector requires both evaluations, but every continuous
circle factors through just one component. This rules out the universal H-1
and H-2 supplies on the original representative, at every regularity.

The weaker class-level reduction remains available. A sufficient condition
allows replacement by an equal-class representative of no greater rank
before asking for the surgery output. We do not construct such a replacement
in general or infer smooth convergence. The doubling bordism does supply an
actual rank drop for the example and for an opposite rank-one pair in the
presence of an arbitrary additional summand.
-/

open scoped Manifold
namespace SKEFTHawking.OpposedCircles
open SingularCohomologyMod2 SingularHomologyMod2 SingularFunctoriality
open SingularCohomologyDisjointSum PinPlusCharPairNegRealization
open SingularKroneckerBasisBridge PinPlusCharPairSurfaceTie CharSurface
open Brown Brown.Z4Quadratic PinPlusCharPairData PinPlusCharPairBorTethered
open RP4CharPairWitness RP4Manifold KTCompletenessTether
open T2TangentialBordism TangentialDataBordism CharSurfacePDTransport
noncomputable section

/-- A circle in a disjoint union misses an entire block of the dual basis. -/
theorem circle_support {A B : TopCat}
    (a : Cohomology A 1 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2))
    (b : Cohomology B 1 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2))
    (f : C(↑Circle1, ↑(sumSpace A B))) (c : Homology Circle1 1) :
    let w := homologyCoords (sumBasis a b) (Homology.map f 1 c)
    w 0 = 0 ∨ w 1 = 0 := by
  letI : PreconnectedSpace Circle1 := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp :
      1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) _ _)
  intro w
  rcases continuous_to_sum_factor f with h | h
  · right
    have hf : f = (inlMap A B).comp (factorLeft f h) :=
      ContinuousMap.ext fun z ↦ (inl_factorLeft f h z).symm
    unfold w
    rw [hf, Homology.map_comp, LinearMap.comp_apply, homologyCoords_sumBasis_map_inlMap]
    apply Finset.sum_eq_zero
    intro i _
    apply mul_eq_zero_of_left
    fin_cases i
    decide
  · left
    have hf : f = (inrMap A B).comp (factorRight f h) :=
      ContinuousMap.ext fun z ↦ (inr_factorRight f h z).symm
    unfold w
    rw [hf, Homology.map_comp, LinearMap.comp_apply, homologyCoords_sumBasis_map_inrMap]
    apply Finset.sum_eq_zero
    intro i _
    apply mul_eq_zero_of_left
    fin_cases i
    decide

/-- The enhancement of a reversed rank-one witness plus the original. -/
def opposed : Z4Quadratic (Fin 2) :=
  (orthSum (neg (stdQuadratic 1)) (stdQuadratic 1)).reindex finSumFinEquiv

theorem opposed_forces_both (x : Fin 2 → ZMod 2) (hx : x ≠ 0) (hq : opposed.q x = 0) :
    gramMap opposed x 0 ≠ 0 ∧ gramMap opposed x 1 ≠ 0 := by
  revert x
  decide

theorem opposed_brown : opposed.brown = 0 := by
  rw [opposed, reindex_brown, brown_orthSum, brown_neg, neg_add_cancel]

variable {k : WithTop ℕ∞} (prov : CharPairWProviderPerOp (𝓡 4) k)

def cancellingPair : StrMfd (pinPlusCharPairData prov).toTangentialData :=
  ⟨(rp4SM_k k).sum (rp4SM_k k),
    charPairBundledSumStr (charPairBundledRevStr (rp4CharPairK k)) (rp4CharPairK k)⟩

/-- Even dropping the annular and framing requirements would leave the
homology of this pair incompatible with a single attaching circle. -/
theorem no_universal_attachment : ¬ BrownZeroHasIsotropicFramedAttachment prov := by
  intro h
  obtain ⟨x, hx, hq, ⟨d⟩⟩ := h (cancellingPair prov) opposed_brown (Nat.zero_lt_succ 1)
  have hdual := d.evaluations
  have hs := circle_support (rp4CharPairK.{1} k).basis (rp4CharPairK.{1} k).basis d.f d.fund
  have ht := opposed_forces_both x hx hq
  unfold PinPlusCircleAttachment.circleImage at hdual
  rw [← d.fund_eq] at hdual
  exact hs.elim (fun he ↦ ht.1 ((congrFun hdual (0 : Fin 2)).symm.trans he))
    (fun he ↦ ht.2 ((congrFun hdual (1 : Fin 2)).symm.trans he))

theorem no_universal_output : ¬ IsotropicSurgeryOutputSupply prov := by
  intro h
  apply no_universal_attachment prov
  intro p hb hn
  obtain ⟨x, hx, hq, ⟨o⟩⟩ := h p hb hn
  exact ⟨x, hx, hq, ⟨o.toIsotropicFramedAttachingDatum⟩⟩

/-- The regularity-generic obstruction has an inhabited analytic instance. -/
theorem smooth_instance :
    ∃ w : CharPairWProviderPerOp (𝓡 4) ⊤, ¬ BrownZeroHasIsotropicFramedAttachment w := by
  obtain ⟨w⟩ := PinPlusCylComponentClsIdentDisc.nonempty_charPairWProviderPerOp
    (I := 𝓡 4) (k := ⊤)
  exact ⟨w, no_universal_attachment w⟩

theorem cancellingPair_zero :
    T2DataBordismGrp.mk (pinPlusCharPairData prov) (cancellingPair prov) = 0 :=
  neg_add_cancel (T2DataBordismGrp.mk (pinPlusCharPairData prov) ⟨rp4SM_k k, rp4CharPairK k⟩)

open PinPlusKTKernelSpinRoute PinPlusKTSurgeryTrace

open BordismTheory

/-- The same example has a concrete rank-drop datum through doubling.
This weaker interface carries a vector and a tethered bordism, without
requiring a circle realizing the vector on the starting surface. -/
def pairDatum : AmbientSurgeryDatum prov (cancellingPair prov) := by
  let a : StrMfd (pinPlusCharPairData prov).toTangentialData := ⟨rp4SM_k k, rp4CharPairK k⟩
  letI := a.2.t2
  exact fromForwardTrace (p := cancellingPair prov) (p' := ⟨emptySM, charPairBundledEmpty⟩)
    (fun _ ↦ 1) (by change (fun _ : Fin 2 ↦ (1 : ZMod 2)) ≠ 0; decide)
    (by change opposed.q (fun _ ↦ 1) = 0; decide) rfl
    (doublingBordism a.1) (inferInstanceAs (T2Space (a.1.M × unitInterval)))
    (negBorTethered prov a.2)

/-- Adjoin an opposite pair to any representative. -/
def padded (a p : StrMfd (pinPlusCharPairData prov).toTangentialData) :
    StrMfd (pinPlusCharPairData prov).toTangentialData :=
  ⟨(a.1.sum a.1).sum p.1, charPairBundledSumStr
    (charPairBundledSumStr (charPairBundledRevStr a.2) a.2) p.2⟩

/-- Keep the empty end of the doubling bordism and the unchanged summand. -/
def residual (p : StrMfd (pinPlusCharPairData prov).toTangentialData) :
    StrMfd (pinPlusCharPairData prov).toTangentialData :=
  ⟨emptySM.sum p.1, charPairBundledSumStr charPairBundledEmpty p.2⟩

/-- Equal vectors on the two opposite blocks, zero on the third. -/
def diag (m n : ℕ) : Fin (m + m + n) → ZMod 2 :=
  fun i ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    ((finSumFinEquiv : Fin (m + m) ⊕ Fin n ≃ _).symm i)

theorem diag_ne {m n : ℕ} (hm : m = 1) : diag m n ≠ 0 := by
  subst m
  intro h
  have he := congrFun h (finSumFinEquiv (Sum.inl (0 : Fin (1 + 1)) : Fin (1 + 1) ⊕ Fin n))
  simp [diag] at he

theorem diag_q {m n : ℕ} (A : Z4Quadratic (Fin m)) (B : Z4Quadratic (Fin n)) :
    ((orthSum ((orthSum (neg A) A).reindex finSumFinEquiv) B).reindex finSumFinEquiv).q
      (diag m n) = 0 := by
  simp [reindex, orthSum, neg, diag]
  exact B.q_zero

/-- Remove any opposite rank-one pair using doubling on the first two
summands and the cylinder on the third. The isotropic vector is supported
on the cancelling pair. No condition on the remaining summand is needed. -/
def cancelRankOne (a p : StrMfd (pinPlusCharPairData prov).toTangentialData)
    (ha : a.2.n = 1) : AmbientSurgeryDatum prov (padded prov a p) := by
  letI := a.2.t2
  letI := p.2.t2
  exact fromForwardTrace (p := padded prov a p) (p' := residual prov p)
    (diag a.2.n p.2.n) (diag_ne ha) (diag_q a.2.q p.2.q)
    (by change 0 + p.2.n + 2 = a.2.n + a.2.n + p.2.n; omega)
    ((doublingBordism a.1).add (reflCylinder p.1))
    (inferInstanceAs (T2Space ((a.1.M × unitInterval) ⊕ (p.1.M × unitInterval))))
    (addBorTethered prov (negBorTethered prov a.2) (cylBorTethered prov p.2))

/-- It suffices to find a representative of no greater rank with either
rank zero or an output at a suitable class on that representative. This is
an alternative formulation of the reduction target. Conversely, the existing
rank induction supplies the rank-zero branch via `emptySigmaRep_of_surgeryReduces`. -/
theorem surgery_of_normalization
    (h : ∀ p : StrMfd (pinPlusCharPairData prov).toTangentialData,
      charPairBrown prov (T2DataBordismGrp.mk (pinPlusCharPairData prov) p) = 0 →
      0 < p.2.n →
      ∃ r : StrMfd (pinPlusCharPairData prov).toTangentialData,
        T2DataBordismGrp.mk (pinPlusCharPairData prov) r =
          T2DataBordismGrp.mk (pinPlusCharPairData prov) p ∧ r.2.n ≤ p.2.n ∧
        (r.2.n = 0 ∨ ∃ x, x ≠ 0 ∧ r.2.q.q x = 0 ∧ Nonempty (IsotropicSurgeryOutput prov r x))) :
    KTSurgeryReduces prov := by
  intro p hb hn
  obtain ⟨r, heq, hr, h0 | ⟨x, hx, hq, ⟨o⟩⟩⟩ := h p hb hn
  · exact ⟨r, h0.symm ▸ hn, heq⟩
  · let d := o.toAmbientSurgeryDatum hx hq
    exact ⟨d.p', lt_of_lt_of_le (ambientSurgeryDatum_lt d) hr,
      (ambientSurgeryDatum_mk_eq d).trans heq⟩

end
end SKEFTHawking.OpposedCircles
