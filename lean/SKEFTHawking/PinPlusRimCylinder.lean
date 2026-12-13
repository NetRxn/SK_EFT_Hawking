import SKEFTHawking.PinPlusRimNeighborhood

/-!
# The cylinder side of a KT rim chart

Spatial coordinates straighten the top attaching region to a half-space.
An explicit inward coordinate then gives the open cylinder face and its
exact attaching ray.
-/
namespace SKEFTHawking.PinPlusRimChart

open Set SurgeryFoundation Topology

noncomputable section

/-- Inward height on the cylinder, with height zero at the top of the interval. -/
def topHeight : Ici (0 : ℝ) ≃ₜ { t : Icc (0 : ℝ) 1 // 0 < t.val } where
  toFun h := by
    have hh : 0 < 1 + h.val := add_pos_of_pos_of_nonneg zero_lt_one h.property
    have hp : 0 < 1 / (1 + h.val) := div_pos zero_lt_one hh
    exact ⟨⟨1 / (1 + h.val), hp.le, (div_le_one hh).mpr
      (le_add_of_nonneg_right h.property)⟩, hp⟩
  invFun t := ⟨1 / t.val.val - 1, sub_nonneg.mpr (one_le_one_div t.property t.val.property.2)⟩
  left_inv h := by
    apply Subtype.ext
    change 1 / (1 / (1 + h.val)) - 1 = h.val
    rw [one_div, one_div, inv_inv]
    ring
  right_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    change 1 / (1 + (1 / t.val.val - 1)) = t.val.val
    rw [show 1 + (1 / t.val.val - 1) = 1 / t.val.val by ring, one_div, one_div, inv_inv]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_const.div (continuous_const.add continuous_subtype_val)
      (fun h ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one h.property))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.div (continuous_subtype_val.comp continuous_subtype_val)
      (fun t ↦ ne_of_gt t.property)).sub continuous_const

/-- The coordinate takes the value one exactly on the boundary of the half-line. -/
theorem topHeight_eq_one_iff (h : Ici (0 : ℝ)) :
    (topHeight h).val.val = 1 ↔ h.val = 0 := by
  have hh : 0 < 1 + h.val := add_pos_of_pos_of_nonneg zero_lt_one h.property
  change 1 / (1 + h.val) = 1 ↔ h.val = 0
  rw [div_eq_iff (ne_of_gt hh), one_mul]
  constructor <;> intro he <;> linarith

variable {M : Type}

/-- Combine the spatial coordinates and the inward cylinder coordinate. -/
def cylinderFace (e : Tangent × ℝ → M) (p : Half Tangent) : M × Icc (0 : ℝ) 1 :=
  (e (p.1, p.2.1), (topHeight p.2.2).val)

theorem isOpenEmbedding_cylinderFace [TopologicalSpace M] {e : Tangent × ℝ → M}
    (he : IsOpenEmbedding e) :
    IsOpenEmbedding (cylinderFace e) := by
  have hopen : IsOpen { t : Icc (0 : ℝ) 1 | 0 < t.val } :=
    isOpen_lt continuous_const continuous_subtype_val
  have hheight : IsOpenEmbedding (fun h : Ici (0 : ℝ) ↦ (topHeight h).val) :=
    hopen.isOpenEmbedding_subtypeVal.comp topHeight.isOpenEmbedding
  exact (he.prodMap hheight).comp
    (Homeomorph.prodAssoc Tangent ℝ (Ici (0 : ℝ))).symm.isOpenEmbedding

variable {Ha : Type} {S : Set Ha}
variable {φ : S → M × Icc (0 : ℝ) 1} {e : Tangent × ℝ → M}

/-- A top attachment with straightened spatial image pulls back to the full standard ray. -/
theorem cylinderFace_preimage
    (htop : ∀ a, (φ a).2.val = 1)
    (hspatial : e ⁻¹' range (Prod.fst ∘ φ) = { z | 0 ≤ z.2 }) :
    cylinderFace e ⁻¹' range φ = ray Tangent := by
  ext p
  have hs : e (p.1, p.2.1) ∈ range (Prod.fst ∘ φ) ↔ 0 ≤ p.2.1 :=
    Set.ext_iff.mp hspatial (p.1, p.2.1)
  change cylinderFace e p ∈ range φ ↔ 0 ≤ p.2.1 ∧ p.2.2.val = 0
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨hs.mp ⟨a, congrArg Prod.fst ha⟩, (topHeight_eq_one_iff _).mp ?_⟩
    exact (congrArg (fun q : M × Icc (0 : ℝ) 1 ↦ q.2.val) ha).symm.trans (htop a)
  · rintro ⟨hx, hh⟩
    obtain ⟨a, ha⟩ := hs.mpr hx
    exact ⟨a, Prod.ext ha (Subtype.ext ((htop a).trans ((topHeight_eq_one_iff _).mpr hh).symm))⟩

variable [TopologicalSpace M] [CompactSpace M] [T2Space M]
variable [TopologicalSpace Ha] [CompactSpace Ha] [T2Space Ha]

/-- The remaining inputs are the open handle-side chart and its spatial attaching-map agreement. -/
def RimData.ofCylinderCoordinates
    (hS : IsClosed S) (hφ : Continuous φ) (hφinj : Function.Injective φ)
    (he : IsOpenEmbedding e) (htop : ∀ a, (φ a).2.val = 1)
    (hspatial : e ⁻¹' range (Prod.fst ∘ φ) = { z | 0 ≤ z.2 })
    (disk : Half Tangent → Ha) (ed : IsOpenEmbedding disk)
    (hd : ∀ p, disk p ∈ S → p ∈ ray Tangent)
    (hattach : ∀ p ∈ ray Tangent, ∃ ha : disk p ∈ S,
      (φ ⟨disk p, ha⟩).1 = e (p.1, p.2.1)) :
    RimData (ktHandleAttachment M Ha S hS φ hφ hφinj) where
  cyl := cylinderFace e
  disk := disk
  ec := isOpenEmbedding_cylinderFace he
  ed := ed
  hc p hp := (Set.ext_iff.mp (cylinderFace_preimage htop hspatial) p).mp hp
  hd := hd
  agree p hp := by
    let H := ktHandleAttachment M Ha S hS φ hφ hφinj
    obtain ⟨ha, hspace⟩ := hattach p hp
    have hcoord : φ ⟨disk p, ha⟩ = cylinderFace e p :=
      Prod.ext hspace (Subtype.ext ((htop _).trans ((topHeight_eq_one_iff _).mpr hp.2).symm))
    exact (congrArg H.fromCyl hcoord).symm.trans (H.glue ⟨disk p, ha⟩)

end
end SKEFTHawking.PinPlusRimChart
