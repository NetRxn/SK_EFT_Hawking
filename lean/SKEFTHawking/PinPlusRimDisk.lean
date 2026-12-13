import SKEFTHawking.PinPlusRimCylinder
import SKEFTHawking.PinPlusTraceDiskSphereCycle

/-!
# The handle side of a KT rim chart

Puncture the closed five-ball at its centre and use direction and positive
radius as coordinates. An open chart of the bounding four-sphere now gives
a half-space chart in the handle. To obtain the weld one must still supply
spatial and spherical charts straightening the attachment, with compatible
parametrizations. This is a local topological statement.
-/
namespace SKEFTHawking.PinPlusRimChart
open Set Topology Metric SurgeryFoundation DiskChartGeneric PinPlusTraceDiskSphereCycle
noncomputable section

abbrev Ambient := EuclideanSpace ℝ (Fin 5)
abbrev Punctured := { x : D5 // (x.val : Ambient) ≠ 0 }
abbrev Radius := { t : Icc (0 : ℝ) 1 // 0 < t.val }

def radial (x : NSphere 4 × Radius) : Punctured := by
  have hn : ‖x.2.val.val • (x.1.val : Ambient)‖ = x.2.val.val := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos x.2.property,
      mem_sphere_zero_iff_norm.mp x.1.property, mul_one]
  exact ⟨⟨_, mem_closedBall_zero_iff.mpr (hn.le.trans x.2.val.property.2)⟩,
    norm_pos_iff.mp (lt_of_lt_of_eq x.2.property hn.symm)⟩

theorem radial_norm (x : NSphere 4 × Radius) :
    ‖(radial x).val.val‖ = x.2.val.val := by
  change ‖x.2.val.val • (x.1.val : Ambient)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos x.2.property,
    mem_sphere_zero_iff_norm.mp x.1.property, mul_one]

/-- Polar coordinates on the punctured closed handle, including radius one. -/
def unitCollar : NSphere 4 × Radius ≃ₜ Punctured where
  toFun := radial
  invFun x := (diskDir 4 x.val, ⟨⟨‖x.val.val‖, norm_nonneg _,
    mem_closedBall_zero_iff.mp x.val.property⟩, norm_pos_iff.mpr x.property⟩)
  left_inv x := Prod.ext (diskDir_scaled x.1 x.2.property x.2.val.property.2
    (radial x).val.property) (Subtype.ext (Subtype.ext (radial_norm x)))
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change ‖x.val.val‖ • (diskDir 4 x.val).val = _
    rw [diskDir_coe x.property, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.property),
      one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := by
    apply Continuous.prodMk
    · exact continuousOn_iff_continuous_restrict.mp (continuousOn_diskDir 4)
    · exact ((continuous_subtype_val.comp continuous_subtype_val).norm.subtype_mk _).subtype_mk _

/-- Use the same inward coordinate as on the cylinder side. -/
def diskFace (s : Tangent × ℝ → NSphere 4) (x : Half Tangent) : D5 :=
  (radial (s (x.1,x.2.1), topHeight x.2.2)).val

theorem diskFace_open {s : Tangent × ℝ → NSphere 4} (hs : IsOpenEmbedding s) :
    IsOpenEmbedding (diskFace s) := by
  have ho : IsOpen { x : D5 | (x.val : Ambient) ≠ 0 } :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  exact ho.isOpenEmbedding_subtypeVal.comp (unitCollar.isOpenEmbedding.comp
    ((hs.prodMap topHeight.isOpenEmbedding).comp
      (Homeomorph.prodAssoc Tangent ℝ (Ici (0 : ℝ))).symm.isOpenEmbedding))
/-- Include a boundary direction in the closed handle. -/
def rimInclusion (u : NSphere 4) : D5 :=
  ⟨u.val, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u.property).le⟩

theorem diskFace_at_rim (s : Tangent × ℝ → NSphere 4)
    (p : Half Tangent) (hp : p.2.2.val = 0) :
    diskFace s p = rimInclusion (s (p.1,p.2.1)) := by
  apply Subtype.ext
  change (topHeight p.2.2).val.val • (s (p.1,p.2.1)).val = _
  rw [(topHeight_eq_one_iff _).mpr hp, one_smul]
  rfl

/-- For an attachment on the sphere there are no extra hits inside the ball. -/
theorem diskFace_preimage {s : Tangent × ℝ → NSphere 4} {S : Set D5}
    (hb : S ⊆ Ssph) (hs : (rimInclusion ∘ s) ⁻¹' S = {z | 0 ≤ z.2}) :
    diskFace s ⁻¹' S = ray Tangent := by
  ext p
  have hh : rimInclusion (s (p.1,p.2.1)) ∈ S ↔ 0 ≤ p.2.1 :=
    Set.ext_iff.mp hs (p.1,p.2.1)
  change diskFace s p ∈ S ↔ 0 ≤ p.2.1 ∧ p.2.2.val = 0
  constructor
  · intro h
    have he : ‖(diskFace s p).val‖ = 1 := hb h
    have h0 := (topHeight_eq_one_iff p.2.2).mp
      ((radial_norm (s (p.1,p.2.1),topHeight p.2.2)).symm.trans he)
    rw [diskFace_at_rim s p h0] at h
    exact ⟨hh.mp h,h0⟩
  · rintro ⟨hx,h0⟩
    rw [diskFace_at_rim s p h0]
    exact hh.mpr hx

/-- Both collar coordinates from dimension-four attaching charts. -/
def RimData.ofBoundaryCoordinates {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {S : Set D5} {φ : S → M × Icc (0 : ℝ) 1}
    (hS : IsClosed S) (hφ : Continuous φ) (hφinj : Function.Injective φ)
    (htop : ∀ a, (φ a).2.val = 1) (hb : S ⊆ Ssph)
    (e : Tangent × ℝ → M) (s : Tangent × ℝ → NSphere 4)
    (he : IsOpenEmbedding e) (hs : IsOpenEmbedding s)
    (hc : e ⁻¹' range (Prod.fst ∘ φ) = { z | 0 ≤ z.2 })
    (hd : (rimInclusion ∘ s) ⁻¹' S = {z | 0 ≤ z.2})
    (ha : ∀ z (hz : rimInclusion (s z) ∈ S), (φ ⟨_,hz⟩).1 = e z) :
    RimData (ktHandleAttachment M D5 S hS φ hφ hφinj) := by
  refine RimData.ofCylinderCoordinates hS hφ hφinj he htop hc (diskFace s)
    (diskFace_open hs) (fun p hp ↦ (Set.ext_iff.mp (diskFace_preimage hb hd) p).mp hp) ?_
  intro p hp
  rw [diskFace_at_rim s p hp.2]
  exact ⟨(Set.ext_iff.mp hd (p.1,p.2.1)).mpr hp.1, ha _ _⟩

end
end SKEFTHawking.PinPlusRimChart
