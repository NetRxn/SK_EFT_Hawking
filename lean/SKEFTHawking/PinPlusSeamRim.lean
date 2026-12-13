import SKEFTHawking.PinPlusTraceDiskSphereCycle
import SKEFTHawking.SingularFaceLocalHomologyVanish
import SKEFTHawking.SingularSurgerySeamCollar

/-!
# A welded interior chart cannot cover an attachment with a rim

A free point of the disk boundary has zero local homology in degree five. If it
also belonged to the welded neighborhood, the overlap would transport an open
Euclidean chart back to the disk, forcing nonzero local homology there. Thus the
welded neighborhood misses every free boundary point. Covering the whole seam
would make the attaching region relatively open as well as closed in the sphere.

This obstructs the existing whole-seam input for a proper attachment. An interior
weld away from the rim, with a separate boundary model at the rim, is not excluded.
No chart-independence of a model boundary on the assembled trace is assumed.
-/

namespace SKEFTHawking.PinPlusSeamRim
open Topology TopologicalSpace Set SurgeryFoundation SingularFaceLocalHomologyVanish
noncomputable section

def intervalHomeo : ↥weldedInterval ≃ₜ ↥(Set.Ioo (-1 : ℝ) 1) where
  toFun t := ⟨t.val.val, t.property⟩
  invFun t := ⟨⟨t.val, t.property.1.le, t.property.2.le⟩, t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E5 := EuclideanSpace ℝ (Fin 5)

variable {W : Type} [TopologicalSpace W] (cd : SeamCollarDatum W)

def lineChart : OpenPartialHomeomorph ↥weldedInterval ℝ :=
  letI : Nonempty ↥(Set.Ioo (-1 : ℝ) 1) := ⟨⟨0, by constructor <;> norm_num⟩⟩
  intervalHomeo.toOpenPartialHomeomorph.trans
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph)

def seamChart (x : ↥cd.seamNbhd) : OpenPartialHomeomorph ↥cd.seamNbhd E5 :=
  (cd.hHomeo.toOpenPartialHomeomorph.trans
    ((chartAt E4 (cd.hHomeo x).1).prod lineChart)).transHomeomorph
      (cylEuclEquiv 2).toHomeomorph

theorem seamChart_mem (x : ↥cd.seamNbhd) : x ∈ (seamChart cd x).source := by
  simp [seamChart, lineChart, mem_chart_source]

/-- Every overlap of the two open charts inherits a Euclidean chart. -/
theorem local_chart {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    (f : ↥U → ↥cd.seamNbhd) (hf : IsOpenEmbedding f) (x : X) (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph X E5, x ∈ e.source := by
  let y : ↥U := ⟨x, hx⟩
  letI : Nonempty ↥U := ⟨y⟩
  let a := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let b := hf.toOpenPartialHomeomorph
  have hy : y ∈ a.source := by simp [a]
  have ht := a.map_source hy
  refine ⟨a.symm.trans (b.trans (seamChart cd (f y))), ?_⟩
  change a y ∈ _
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨ht, ?_⟩
  change a.symm (a y) ∈ (b.trans (seamChart cd (f y))).source
  rw [a.left_inv hy, OpenPartialHomeomorph.trans_source]
  exact ⟨by simp [b], seamChart_mem cd (f y)⟩

open SKEFTHawking.BordismTheory SKEFTHawking.PinPlusKTSurgeryTraceConsumers

open DiskChartGeneric (D5)
open PinPlusTraceDiskSphereCycle (Ssph sphHomeoSph)

variable (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
  (S : Set D5) (hS : IsClosed S) (φ : ↥S → M × Set.Icc (0 : ℝ) 1)
  (hφ : Continuous φ) (hi : Function.Injective φ)

local notation "H" => ktHandleAttachment M D5 S hS φ hφ hi

/-- The collar misses every free sphere point, even without assuming seam coverage. -/
theorem free_outside (d : SeamCollarDatum (H).carrier) {x : D5} (hx : x ∈ Ssph) (h : x ∉ S) :
    (H).fromHandle x ∉ d.seamNbhd := by
  intro he
  let U : Set D5 := Sᶜ ∩ (H).fromHandle ⁻¹' (d.seamNbhd : Set (H).carrier)
  have hU : IsOpen U := hS.isOpen_compl.inter (d.seamNbhd.isOpen.preimage (H).continuous_fromHandle)
  let f : ↥U → ↥d.seamNbhd := fun y ↦ ⟨(H).fromHandle y.val, y.property.2⟩
  have hf : IsOpenEmbedding f := by
    apply IsOpenEmbedding.of_comp f d.seamNbhd.isOpen.isOpenEmbedding_subtypeVal
    refine ⟨(H).isClosedEmbedding_fromHandle.isEmbedding.comp (IsEmbedding.subtypeVal), ?_⟩
    have hr : range (Subtype.val ∘ f) =
        (H).handleInteriorRegion ∩ (d.seamNbhd : Set (H).carrier) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨⟨z.val,z.property.1,rfl⟩,z.property.2⟩
      · rintro ⟨⟨z,hz,rfl⟩,hy⟩
        exact ⟨⟨z,hz,hy⟩,rfl⟩
    exact (congrArg IsOpen hr).mpr ((H).isOpen_handleInteriorRegion.inter d.seamNbhd.isOpen)
  obtain ⟨e, hxe⟩ := local_chart d hU f hf x ⟨h,he⟩
  obtain ⟨α,hα⟩ := exists_ne_zero_localHomology_of_openChart (W := TopCat.of D5)
    (m := 3) e.open_source hxe e.open_target (e.map_source hxe)
    e.toHomeomorphSourceTarget rfl
  exact hα (closedBall_faceLocalHomology_zero (m := 3) x hx 3 α)

/-- Whole-seam coverage forces any nonempty closed sphere attachment to be the whole sphere. -/
theorem full_sphere (d : SeamCollarDatum (H).carrier) (hseam : (H).seamRegion ⊆ d.seamNbhd)
    (hsub : S ⊆ Ssph) (hne : S.Nonempty) : S = Ssph := by
  have hpc : IsPreconnected (Metric.sphere (0 : E5) 1) :=
    isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [E5])) _ _
  letI : PreconnectedSpace (SingularSphereAcyclic.Sph 4) :=
    isPreconnected_iff_preconnectedSpace.mp hpc
  letI : PreconnectedSpace ↥Ssph :=
    preconnectedSpace_iff_univ.mpr (by
      have hp := isPreconnected_range sphHomeoSph.symm.continuous
      rw [sphHomeoSph.symm.surjective.range_eq] at hp
      exact hp)
  let g : ↥Ssph → (H).carrier := fun x ↦ (H).fromHandle x.val
  have hcont : Continuous g := (H).continuous_fromHandle.comp continuous_subtype_val
  have he : (Subtype.val ⁻¹' S : Set ↥Ssph) = g ⁻¹' (d.seamNbhd : Set (H).carrier) := by
    ext x
    exact ⟨fun hx ↦ hseam ⟨x.val,hx,rfl⟩, fun h ↦ by
      by_contra hn
      exact free_outside M S hS φ hφ hi d x.property hn h⟩
  have hc : IsClopen (Subtype.val ⁻¹' S : Set ↥Ssph) :=
    ⟨hS.preimage continuous_subtype_val, by rw [he]; exact d.seamNbhd.isOpen.preimage hcont⟩
  obtain ⟨x,hx⟩ := hne
  have hall := hc.eq_univ ⟨⟨x,hsub hx⟩,hx⟩
  refine Set.Subset.antisymm hsub fun y hy ↦ ?_
  exact show (⟨y, hy⟩ : ↥Ssph) ∈ Subtype.val ⁻¹' S by rw [hall]; exact mem_univ _
end
end SKEFTHawking.PinPlusSeamRim
