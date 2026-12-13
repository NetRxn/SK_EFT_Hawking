import SKEFTHawking.PinPlusRimChart

/-!
# Transfer a rim chart to a handle attachment

Two open face parametrizations suffice if they meet the attaching sets
exactly on the standard ray and agree there. Saturation is then automatic.
No regularity of the resulting chart transitions is asserted.
-/
namespace SKEFTHawking.PinPlusRimChart
open SurgeryFoundation Set Topology
noncomputable section

structure RimData (H : HandleAttachment) where
  cyl : Half Tangent → H.B
  disk : Half Tangent → H.Ha
  ec : IsOpenEmbedding cyl
  ed : IsOpenEmbedding disk
  hc : ∀ x, cyl x ∈ range H.φ → x ∈ ray Tangent
  hd : ∀ x, disk x ∈ H.S → x ∈ ray Tangent
  agree : ∀ x ∈ ray Tangent, H.fromCyl (cyl x) = H.fromHandle (disk x)

namespace RimData
variable {H : HandleAttachment} (d : RimData H)

def into : Weld Tangent → H.carrier :=
  Quotient.lift (Sum.elim (H.fromCyl ∘ d.cyl) (H.fromHandle ∘ d.disk)) (by
    intro a b h
    cases a <;> cases b
    · exact congrArg (H.fromCyl ∘ d.cyl) h
    · obtain ⟨hx,rfl⟩ := h
      exact d.agree _ hx
    · obtain ⟨hx,rfl⟩ := h
      exact (d.agree _ hx).symm
    · exact congrArg (H.fromHandle ∘ d.disk) h)

theorem hit_left {x : Half Tangent} {y : H.Ha}
    (h : H.fromHandle y = H.fromCyl (d.cyl x)) :
    x ∈ ray Tangent ∧ y = d.disk x := by
  obtain ⟨ha,hb⟩ := Quotient.eq.mp h
  have hx := d.hc x ⟨⟨y,ha⟩,hb⟩
  exact ⟨hx,H.fromHandle_injective (h.trans (d.agree x hx))⟩

theorem hit_right {x : Half Tangent} {y : H.B}
    (h : H.fromCyl y = H.fromHandle (d.disk x)) :
    x ∈ ray Tangent ∧ y = d.cyl x := by
  obtain ⟨ha,_⟩ := Quotient.eq.mp h
  have hx := d.hd x ha
  exact ⟨hx,H.fromCyl_injective (h.trans (d.agree x hx).symm)⟩

theorem inj : Function.Injective d.into := by
  intro u v
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      intro h
      cases u with
      | inl x =>
        cases v with
        | inl y => exact congrArg L (d.ec.injective (H.fromCyl_injective h))
        | inr y =>
          obtain ⟨hx,he⟩ := d.hit_left (x := x) (y := d.disk y) h.symm
          exact (same ((u_zero _).mpr hx)).trans (congrArg R (d.ed.injective he).symm)
      | inr x =>
        cases v with
        | inr y => exact congrArg R (d.ed.injective (H.fromHandle_injective h))
        | inl y =>
          obtain ⟨hx,he⟩ := d.hit_right (x := x) (y := d.cyl y) h.symm
          exact (same ((u_zero _).mpr hx)).symm.trans (congrArg L (d.ec.injective he).symm)

theorem left_preimage (U : Set (Weld Tangent)) :
    H.fromCyl ⁻¹' (d.into '' U) = d.cyl '' (L ⁻¹' U) := by
  ext b
  constructor
  · rintro ⟨q,hq,he⟩
    induction q using Quotient.inductionOn with
    | _ a =>
      cases a with
      | inl x => exact ⟨x,hq,H.fromCyl_injective he⟩
      | inr x =>
        obtain ⟨hx,rfl⟩ := d.hit_right (x := x) he.symm
        exact ⟨x, show L x ∈ U by rw [same ((u_zero _).mpr hx)]; exact hq, rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨L x,hx,rfl⟩

theorem right_preimage (U : Set (Weld Tangent)) :
    H.fromHandle ⁻¹' (d.into '' U) = d.disk '' (R ⁻¹' U) := by
  ext b
  constructor
  · rintro ⟨q,hq,he⟩
    induction q using Quotient.inductionOn with
    | _ a =>
      cases a with
      | inr x => exact ⟨x,hq,H.fromHandle_injective he⟩
      | inl x =>
        obtain ⟨hx,rfl⟩ := d.hit_left (x := x) he.symm
        exact ⟨x, show R x ∈ U by rw [← same ((u_zero _).mpr hx)]; exact hq, rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨R x,hx,rfl⟩

theorem embedding : IsOpenEmbedding d.into := by
  refine .of_continuous_injective_isOpenMap ?_ d.inj ?_
  · apply continuous_quot_lift
    exact (H.continuous_fromCyl.comp d.ec.continuous).sumElim
      (H.continuous_fromHandle.comp d.ed.continuous)
  intro U hu
  have hq : IsQuotientMap (Quotient.mk (adjSetoid H.hφinj)) := isQuotientMap_quotient_mk'
  refine hq.isOpen_preimage.mp (isOpen_sum_iff.mpr ?_)
  change IsOpen (H.fromCyl ⁻¹' (d.into '' U)) ∧ IsOpen (H.fromHandle ⁻¹' (d.into '' U))
  rw [d.left_preimage,d.right_preimage]
  exact ⟨d.ec.isOpenMap _ (hu.preimage (continuous_quotient_mk'.comp continuous_inl)),
    d.ed.isOpenMap _ (hu.preimage (continuous_quotient_mk'.comp continuous_inr))⟩

/-- The actual open neighborhood, with its ambient subspace topology. -/
def chart : ↥(range d.into) ≃ₜ KTModel :=
  d.embedding.toIsEmbedding.toHomeomorph.symm.trans traceChart

theorem chart_left (x : Half Tangent) :
    d.chart ⟨H.fromCyl (d.cyl x), ⟨L x,rfl⟩⟩ = traceChart (L x) := by
  exact congrArg traceChart
    (d.embedding.toIsEmbedding.toHomeomorph.symm_apply_apply (L x))

theorem chart_right (x : Half Tangent) :
    d.chart ⟨H.fromHandle (d.disk x), ⟨R x,rfl⟩⟩ = traceChart (R x) := by
  exact congrArg traceChart
    (d.embedding.toIsEmbedding.toHomeomorph.symm_apply_apply (R x))

/-- On the cylinder face, the chart height vanishes on the free face and its rim. -/
theorem chart_left_boundary (x : Half Tangent) :
    (d.chart ⟨H.fromCyl (d.cyl x), ⟨L x,rfl⟩⟩).2.val 0 = 0 ↔
      x.2.1 ≤ 0 ∧ x.2.2.val = 0 := by
  rw [d.chart_left]
  exact (trace_boundary x).1

/-- On the handle face, the chart height vanishes on the free face and its rim. -/
theorem chart_right_boundary (x : Half Tangent) :
    (d.chart ⟨H.fromHandle (d.disk x), ⟨R x,rfl⟩⟩).2.val 0 = 0 ↔
      x.2.1 ≤ 0 ∧ x.2.2.val = 0 := by
  rw [d.chart_right]
  exact (trace_boundary x).2

end RimData
end
end SKEFTHawking.PinPlusRimChart
