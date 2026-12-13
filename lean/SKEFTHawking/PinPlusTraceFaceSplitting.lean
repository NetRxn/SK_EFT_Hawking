import SKEFTHawking.PinPlusTraceBoundaryAdaptation
import SKEFTHawking.PinPlusTraceCapstoneSeamSplit
import SKEFTHawking.PoincareLefschetzRelFundClassCylinderOpenTopVanish
import SKEFTHawking.SingularSphereAcyclic
import SKEFTHawking.SingularGoodCompactEuclidean
import SKEFTHawking.SingularExcisionIso
import SKEFTHawking.SingularHomotopyInvariance

/-!
# Splitting trace faces by compression

Small chains split over an open cover, but the attaching region can be closed.
A homotopy compressing the first open set into the region and keeping the second
away from the seam core gives an actual split of a homologous representative.
The overlap controls the boundary of the attaching chain. Local detection on
each face fixes its attaching class when the core pair has rank one over ℤ/2.
This supplies both splits and their relative agreement for the C⁰ trace.
-/

open scoped Manifold
open SKEFTHawking.BordismTheory SKEFTHawking.SurgeryFoundation
open SKEFTHawking.SurgeryFoundation.HandleAttachment
open SKEFTHawking.DiskChartGeneric (D5)
open SKEFTHawking.SingularHomologyMod2 SKEFTHawking.SingularRelativeHomologyMod2
open SKEFTHawking.SingularFunctoriality SKEFTHawking.SingularPairLES
open SKEFTHawking.SingularMayerVietoris SKEFTHawking.SingularRelativeCoverMV
open SKEFTHawking.SingularRelativeCoverMVTransport
open SKEFTHawking.SingularMayerVietorisLES
open SKEFTHawking.PinPlusTraceCapstoneInhabit SKEFTHawking.PinPlusTraceCapstoneCoverGlue
open SKEFTHawking.PinPlusTraceCapstoneSeamTransfer
open SKEFTHawking.PinPlusTraceCapstoneSeamTransferSupply
open SKEFTHawking.PinPlusTraceCapstoneCollarPair SKEFTHawking.PinPlusTraceCapstoneCollarPairGeom
open SKEFTHawking.PinPlusTraceCapstoneCollarPairMatch
open SKEFTHawking.PinPlusTraceDiskCorePair SKEFTHawking.PinPlusTraceDiskSphereCycle
open SKEFTHawking.PinPlusTraceExplicitDiskChain
open SKEFTHawking.PinPlusTraceCapstoneCollarPairFace
open SKEFTHawking.PinPlusTraceCapstoneCollarPairEnd
open SKEFTHawking.SingularRelativeCrossProduct
open SKEFTHawking.SingularRelativeFunctoriality
open SKEFTHawking.SingularHomotopyInvariance SKEFTHawking.SingularExcisionIso
open SKEFTHawking.PinPlusTraceCapstoneSeamSplit SKEFTHawking.PinPlusTraceBoundaryAdaptation

namespace SKEFTHawking.PinPlusTraceFaceSplitting

noncomputable section

variable {A X : TopCat} {f : C(↑A, ↑X)} {K : Set ↑A}

/-- Geometric data only. For a collared region one can take an enlarged open
neighbourhood and collapse its outer collar onto the rim, off the core. -/
structure FaceCompression (f : C(↑A, ↑X)) (K : Set ↑A) where
  U : Set ↑X
  V : Set ↑X
  hU : IsOpen U
  hV : IsOpen V
  cover : U ∪ V = Set.univ
  r : C(↥U, ↑A)
  H : C(↑X × unitInterval, ↑X)
  start : slice H 0 = ContinuousMap.id ↑X
  factor : (slice H 1).comp (ambIncl U) = f.comp r
  away : Set.MapsTo (slice H 1) V (f '' K)ᶜ

/-- Split an arbitrary face class, producing a relative cycle on the attaching region. -/
theorem FaceCompression.split [T2Space ↑X] (D : FaceCompression f K) (n : ℕ)
    (x : Homology X (n + 1)) :
    ∃ (z : cycles X (n + 1)) (u : SingularChain A (n + 1)) (w : SingularChain X (n + 1)),
      Homology.mk X (n + 1) z = x ∧ z.val = mapChain f (n + 1) u + w ∧
      w ∈ subspaceChains (f '' K)ᶜ (n + 1) ∧
      chainBoundary A n u ∈ subspaceChains Kᶜ n := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨μ, d, e, he, _, hhom⟩ := exists_subtype_cover_split_homologous_cycle
    D.hU D.hV c.val (by rw [D.cover]; exact mem_subspaceChains_univ _ _) c.property
  let s := mapChain (ambIncl D.U) (n + 1) d + e
  have hsum : c.val + s ∈ boundaries X (n + 1) := ⟨_, hhom.symm⟩
  have hs : s ∈ cycles X (n + 1) := by
    simpa using (cycles X (n + 1)).sub_mem (boundaries_le_cycles _ _ hsum) c.property
  let z : cycles X (n + 1) := ⟨s, hs⟩
  have hz : Homology.mk X (n + 1) c = Homology.mk X (n + 1) z := by
    apply (Submodule.Quotient.eq _).mpr
    change c.val - s ∈ boundaries X (n + 1)
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (ZModModule.add_self _)]
    exact hsum
  refine ⟨cyclesMap (slice D.H 1) (n + 1) z, mapChain D.r (n + 1) d,
    mapChain (slice D.H 1) (n + 1) e, ?_, ?_,
    mapChain_mem_subspaceChains _ D.away _ _ he, ?_⟩
  · rw [← Homology.map_mk, Homology.map_slice_eq D.H n, D.start, Homology.map_id]
    exact hz.symm
  · change mapChain (slice D.H 1) (n + 1) (mapChain (ambIncl D.U) (n + 1) d + e) = _
    rw [map_add, ← mapChain_comp, D.factor, mapChain_comp]
  · have hover : Set.MapsTo D.r (Subtype.val ⁻¹' D.V) Kᶜ := by
      intro p hp hk
      exact D.away hp ⟨D.r p, hk, (ContinuousMap.congr_fun D.factor p).symm⟩
    rw [chainBoundary_mapChain]
    refine mapChain_mem_subspaceChains (X := sub D.U) (Y := A) D.r hover n _ ?_
    apply (chainIncl_mem_subspaceChains_iff D.V D.U _).mp
    change chainBoundary X n (mapChain (ambIncl D.U) (n + 1) d + e) = 0 at hs
    rw [map_add, chainBoundary_mapChain, mapChain_ambIncl] at hs
    rw [eq_neg_of_add_eq_zero_left hs]
    exact Submodule.neg_mem _ (chainBoundary_mem_subspaceChains D.V n e he)

/-- Point detection of the whole face forces nonvanishing of its attaching part.
The remainder disappears in the pair at the chosen point. -/
theorem attachingClass_ne_zero (m : ℕ) (hf : Function.Injective f)
    {a : ↑A} (ha : a ∈ K) {z : cycles X (m + 2)}
    (hz : homProj ({f a}ᶜ) (m + 2) (Homology.mk X (m + 2) z) ≠ 0)
    {u : SingularChain A (m + 2)} {w : SingularChain X (m + 2)}
    (hs : z.val = mapChain f (m + 2) u + w)
    (hw : w ∈ subspaceChains (f '' K)ᶜ (m + 2))
    (hu : chainBoundary A (m + 1) u ∈ subspaceChains Kᶜ (m + 1)) :
    relClassOf Kᶜ m u hu ≠ 0 := by
  have hpair : Set.MapsTo f Kᶜ {f a}ᶜ := by
    intro b hb heq
    exact hb ((hf (show f b = f a from heq)).symm ▸ ha)
  have hsub : (f '' K)ᶜ ⊆ {f a}ᶜ :=
    Set.subset_compl_singleton_iff.mpr (not_not.mpr ⟨a, ha, rfl⟩)
  have hproj : homProj ({f a}ᶜ) (m + 2) (Homology.mk X (m + 2) z) =
      RelativeHomology.map f hpair (m + 2) (relClassOf Kᶜ m u hu) := by
    rw [homProj_mk, relMap_relClassOf]
    apply congrArg (RelativeHomology.mk _ _)
    apply Subtype.ext
    apply (Submodule.Quotient.eq _).mpr
    change z.val - mapChain f (m + 2) u ∈ subspaceChains ({f a}ᶜ) (m + 2)
    rw [hs, add_sub_cancel_left]
    exact subspaceChains_mono hsub _ hw
  intro h
  exact hz (by rw [hproj, h, map_zero])

/-- For a mod-two relative line, a detected face determines the unique generator.
A further inclusion transports the split to the ambient cylinder or disk. -/
theorem FaceCompression.splitLeg [T2Space ↑X] {Y : TopCat} (D : FaceCompression f K)
    (hf : Function.Injective f) (g : C(↑X, ↑Y)) (hg : Function.Injective g)
    (leg : C(↑A, ↑Y)) (hleg : g.comp f = leg) (m : ℕ)
    (G : RelativeHomology Kᶜ (m + 2) ≃ₗ[ZMod 2] ZMod 2)
    {a : ↑A} (ha : a ∈ K) {x : Homology X (m + 2)}
    (hx : homProj ({f a}ᶜ) (m + 2) x ≠ 0) :
    ∃ (z : cycles X (m + 2)) (u : SingularChain A (m + 2)) (w : SingularChain Y (m + 2))
      (hu : chainBoundary A (m + 1) u ∈ subspaceChains Kᶜ (m + 1)),
      Homology.mk X (m + 2) z = x ∧ mapChain g (m + 2) z.val = mapChain leg (m + 2) u + w ∧
      relClassOf Kᶜ m u hu = G.symm 1 ∧
      ∀ b ∈ K, w ∈ subspaceChains ({leg b}ᶜ) (m + 2) := by
  obtain ⟨z, u, w, hz, hs, hw, hu⟩ := D.split (m + 1) x
  refine ⟨z, u, mapChain g (m + 2) w, hu, hz, ?_, ?_, ?_⟩
  · rw [hs, map_add, ← mapChain_comp, hleg]
  · exact eq_linearEquiv_symm_one_of_ne_zero G
      (attachingClass_ne_zero m hf ha (z := z) (hz.symm ▸ hx) hs hw hu)
  · intro b hb
    refine mapChain_mem_subspaceChains g ?_ _ _ hw
    intro y hy heq
    have h : g y = leg b := heq
    rw [← hleg] at h
    exact hy ⟨b, hb, (hg h).symm⟩

/-- Point projection commutes with an injective continuous map. -/
theorem map_homProj_point (hf : Function.Injective f) (a : ↑A) (n : ℕ) (x : Homology A n) :
    RelativeHomology.map f (show Set.MapsTo f {a}ᶜ {f a}ᶜ from
      fun _ h heq => h (hf heq)) n (homProj {a}ᶜ n x) =
      homProj {f a}ᶜ n (Homology.map f n x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The sphere generator detects every point of the actual boundary sphere.
Transport to the round sphere, whose punctured complement is acyclic. -/
theorem sphere_local (x : ↥Ssph) :
    homProj (X := sub (X := TopCat.of D5) Ssph) {x}ᶜ 4 zSclass ≠ 0 := by
  let e := PinPlusCharPairRealizationTied.homeoHomologyEquiv
    (X := sub (X := TopCat.of D5) Ssph) (Y := SingularSphereAcyclic.Sph 4) sphHomeoSph 4
  let j : C(↑(sub (X := TopCat.of D5) Ssph), ↑(SingularSphereAcyclic.Sph 4)) :=
    ⟨sphHomeoSph, sphHomeoSph.continuous⟩
  intro hz
  have h := map_homProj_point (f := j) sphHomeoSph.injective x 4 zSclass
  rw [hz, map_zero] at h
  apply zSclass_ne_zero
  apply e.injective
  rw [map_zero]
  apply (SingularSphereAcyclic.homProj_sphere_bijective (n := 4) (v := j x) 2).injective
  rw [map_zero]
  exact h.symm

variable (s t : SingularManifold.{0} PUnit.{1} (0 : WithTop ℕ∞) (𝓡 4)) [T2Space s.M]
  [CompactSpace s.M] [Nonempty s.M] [PreconnectedSpace s.M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) s.M]
  (S : Set D5) (hS : IsClosed S) (φ : ↥S → s.M × Set.Icc (0 : ℝ) 1)
  (hφ : Continuous φ) (hφinj : Function.Injective φ)
  (cd : SeamCollarDatum (ktHandleAttachment s.M D5 S hS φ hφ hφinj).carrier)
  (hseam : (ktHandleAttachment s.M D5 S hS φ hφ hφinj).seamRegion ⊆ cd.seamNbhd)
  (d : SurgeredEndDatum s t S hS φ hφ hφinj cd hseam)

/-- Projection of the attaching map to the manifold at the cylinder's top. -/
def topFaceMap : C(↑(TopCat.of ↥S), ↑(TopCat.of s.M)) := ⟨fun a => (φ a).1, hφ.fst⟩

/-- Inclusion of the attaching region into the actual sphere of the disk. -/
def sphereFaceMap (hsphere : S ⊆ Ssph) :
    C(↑(TopCat.of ↥S), ↑(sub (X := TopCat.of D5) Ssph)) :=
  ⟨fun a => ⟨a.val, hsphere a.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- A relative line in any degree rules out an empty core. -/
theorem nonempty_of_relative_line {n : ℕ}
    (G : RelativeHomology Kᶜ n ≃ₗ[ZMod 2] ZMod 2) : K.Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn] at G
  have h := SingularGoodCompactEuclidean.relativeHomology_compl_empty_eq_zero n (G.symm 1)
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrArg G h)

include hφinj in
/-- Split the two faces over an arbitrary common core. The two attaching chains
represent the same generator, with both remainders supported off every core point.
Only the original cylinder and disk enter here. No chart on their union is needed. -/
theorem matching_splits {K : Set ↥S}
    (hφtop : ∀ a : ↥S, ((φ a).2 : ℝ) = 1) (hsphere : S ⊆ Ssph)
    (Dtop : FaceCompression (topFaceMap s S φ hφ) K)
    (Dsph : FaceCompression (sphereFaceMap S hsphere) K)
    (G : RelativeHomology (X := TopCat.of ↥S) Kᶜ 4 ≃ₗ[ZMod 2] ZMod 2) :
    ∃ (z : cycles (TopCat.of s.M) 4) (y : cycles (sub (X := TopCat.of D5) Ssph) 4)
      (u v : SingularChain (TopCat.of ↥S) 4) (w : SingularChain (cyl (TopCat.of s.M)) 4)
      (r : SingularChain (TopCat.of D5) 4)
      (hu : chainBoundary (TopCat.of ↥S) 3 u ∈ subspaceChains (X := TopCat.of ↥S) Kᶜ 3)
      (hv : chainBoundary (TopCat.of ↥S) 3 v ∈ subspaceChains (X := TopCat.of ↥S) Kᶜ 3),
      Homology.mk _ 4 z = SingularFundamentalClass.fundamentalClass (m := 2) (M := s.M) ∧
      Homology.mk _ 4 y = zSclass ∧
      mapChain (slice (graphHom (TopCat.of s.M)) 1) 4 z.val =
        mapChain (seamLegCyl s S φ hφ) 4 u + w ∧
      chainIncl (X := TopCat.of D5) Ssph 4 y.val =
        mapChain (ambIncl (X := TopCat.of D5) S) 4 v + r ∧
      relClassOf (X := TopCat.of ↥S) Kᶜ 2 u hu = G.symm 1 ∧
      relClassOf (X := TopCat.of ↥S) Kᶜ 2 v hv = G.symm 1 ∧
      (∀ b ∈ K, w ∈ subspaceChains (X := cyl (TopCat.of s.M)) {φ b}ᶜ 4) ∧
      ∀ b ∈ K, r ∈ subspaceChains (X := TopCat.of D5) {b.val}ᶜ 4 := by
  obtain ⟨a, ha⟩ := nonempty_of_relative_line G
  let p := slice (graphHom (TopCat.of s.M)) 1
  have hp : Function.Injective p := fun _ _ h ↦ congrArg Prod.fst h
  have hleg : p.comp (topFaceMap s S φ hφ) = seamLegCyl s S φ hφ :=
    ContinuousMap.ext fun b ↦ Prod.ext rfl (Subtype.ext (hφtop b).symm)
  have hf : Function.Injective (topFaceMap s S φ hφ) := by
    intro b c h
    apply hφinj
    exact Prod.ext h (Subtype.ext ((hφtop b).trans (hφtop c).symm))
  have hx : homProj (X := TopCat.of s.M) {topFaceMap s S φ hφ a}ᶜ 4
      (SingularFundamentalClass.fundamentalClass (m := 2) (M := s.M)) ≠ 0 := by
    intro h
    apply SingularFundamentalClass.fundamentalClass_ne_zero (m := 2) (topFaceMap s S φ hφ a)
    apply PoincareLefschetzRelFundClassCylinderOpenTopVanish.homProj_localPoint_injective
      (m' := 2) (topFaceMap s S φ hφ a)
    rw [map_zero]
    exact h
  obtain ⟨z, u, w, hu, hz, hw, hgu, hwout⟩ := Dtop.splitLeg hf p hp
    (seamLegCyl s S φ hφ) hleg 2 G ha hx
  have hg : Function.Injective (sphereFaceMap S hsphere) :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : ↥Ssph ↦ x.val) h)
  obtain ⟨y, v, r, hv, hy, hr, hgv, hrout⟩ := Dsph.splitLeg hg
    (ambIncl (X := TopCat.of D5) Ssph) Subtype.val_injective
    (ambIncl (X := TopCat.of D5) S) rfl 2 G ha (sphere_local (sphereFaceMap S hsphere a))
  rw [mapChain_ambIncl] at hr
  exact ⟨z, y, u, v, w, r, hu, hv, hz, hy, hw, hr, hgu, hgv, hwout, hrout⟩

/- This specialization retains the whole-seam collar hypothesis. For a proper
attachment at a rim use `matching_splits` independently of the welded model. -/
/-- No attaching chains, agreement, or detection certificates are inputs.
The geometric obligations are two compatible compressions for the same nonempty
core and a mod-two relative line there. The conclusion concerns the C⁰ trace. -/
theorem coreRow_of_compressions
    (hφtop : ∀ a : ↥S, ((φ a).2 : ℝ) = 1) (hsphere : S ⊆ Ssph)
    (Dtop : FaceCompression (topFaceMap s S φ hφ)
      (seamCore s t S hS φ hφ hφinj cd hseam d))
    (Dsph : FaceCompression (sphereFaceMap S hsphere)
      (seamCore s t S hS φ hφ hφinj cd hseam d))
    (G : RelativeHomology (X := TopCat.of ↥S)
      (seamCore s t S hS φ hφ hφinj cd hseam d)ᶜ 4 ≃ₗ[ZMod 2] ZMod 2) :
    ∃ R : CollarPairCoreRow s t S hS φ hφ hφinj cd hseam d,
      qGen s S hS φ hφ hφinj R.z R.cHa ≠ 0 := by
  obtain ⟨a, ha⟩ := nonempty_of_relative_line G
  obtain ⟨z, y, u, v, w, r, hu, hv, hz, hy, hw, hr, hgu, hgv, hwout, hrout⟩ :=
    matching_splits s S φ hφ hφinj hφtop hsphere Dtop Dsph G
  exact coreRow_of_localSphere s t S hS φ hφ hφinj cd hseam d hφtop hsphere z hz.symm y
    ⟨a, ha, by rw [hy]; exact sphere_local _⟩ u v w r hw hr
    (correction_of_relative_equality _ 2 u v hu hv (hgu.trans hgv.symm)) hwout hrout

end
end SKEFTHawking.PinPlusTraceFaceSplitting
