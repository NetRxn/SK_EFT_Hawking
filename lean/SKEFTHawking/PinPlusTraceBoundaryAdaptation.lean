import SKEFTHawking.PinPlusTraceDetectionClosure
import SKEFTHawking.PinPlusTraceDiskSphereCycle
import SKEFTHawking.PinPlusTraceExplicitDiskChain

/-!
# Changing the disk boundary for a top-face trace

A fundamental sphere cycle prescribes the exact boundary of a detecting disk chain.
Its difference from the canonical boundary bounds on the sphere itself, so the
correction does not affect any disk-interior local class. One nonzero local class
on the sphere determines the global mod-two class.

For the C⁰ trace the two attaching chains may then be aligned by a second
correction supported on the attaching region. The remaining geometric inputs
are splits on the two separate faces, a real core point with local sphere
detection, and agreement of the attaching chains relative to the
complement of the core. This does not produce the splits or assert a smooth result.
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

namespace SKEFTHawking.PinPlusTraceBoundaryAdaptation

noncomputable section

/-- A single nonzero local restriction fixes the class on the mod-two sphere. -/
theorem sphereClass_of_local (z : cycles (sub (X := TopCat.of D5) Ssph) 4) (x : ↥Ssph)
    (hx : homProj (X := sub (X := TopCat.of D5) Ssph) ({x}ᶜ) 4
      (Homology.mk _ 4 z) ≠ 0) :
    Homology.mk _ 4 z = zSclass := by
  rw [zSclass_eq_sphGen]
  apply eq_linearEquiv_symm_one_of_ne_zero
  intro h
  exact hx (by rw [h, map_zero])

/-- Lift a change of boundary representative through the inclusion of the subspace. -/
theorem boundaryCorrection {X : TopCat} (B : Set ↑X) (n : ℕ)
    (u : relCycleLift B n) (z : cycles (sub B) n)
    (h : Homology.mk _ n z = connectingLift B n u) :
    ∃ e : SingularChain X (n + 1), e ∈ subspaceChains B (n + 1) ∧
      chainBoundary X n (u.val + e) = chainIncl B n z.val := by
  change Homology.mk _ n z =
    Homology.mk _ n ⟨boundaryExtract B n u, boundaryExtract_mem_cycles B n u⟩ at h
  have hb := (Submodule.Quotient.eq _).mp h
  change z.val - boundaryExtract B n u ∈ boundaries (sub B) n at hb
  obtain ⟨w, hw⟩ := hb
  refine ⟨chainIncl B (n + 1) w, ⟨w, rfl⟩, ?_⟩
  rw [map_add, ← chainIncl_chainBoundary, hw, map_sub, chainIncl_boundaryExtract,
    add_sub_cancel]

/-- Change the canonical representative by a chain on the sphere only. -/
theorem diskCorrection (y : cycles (sub (X := TopCat.of D5) Ssph) 4)
    (hy : Homology.mk _ 4 y = zSclass) :
    ∃ e : SingularChain (TopCat.of D5) 5, e ∈ subspaceChains (X := TopCat.of D5) Ssph 5 ∧
      chainBoundary (TopCat.of D5) 4 (diskDetectChain + e) =
        chainIncl (X := TopCat.of D5) Ssph 4 y.val :=
  boundaryCorrection (X := TopCat.of D5) Ssph 4 dcLift y hy

/-- The boundary prescription leaves every interior detection intact. -/
theorem adaptedDisk (y : cycles (sub (X := TopCat.of D5) Ssph) 4)
    (hy : Homology.mk _ 4 y = zSclass) :
    ∃ c : SingularChain (TopCat.of D5) 5,
      chainBoundary (TopCat.of D5) 4 c = chainIncl (X := TopCat.of D5) Ssph 4 y.val ∧
      ∃ hc : chainBoundary (TopCat.of D5) 4 c ∈ subspaceChains (X := TopCat.of D5) Ssph 4,
      ∀ x : D5, ∀ hx : x ∉ Ssph, relClassOf (X := TopCat.of D5) ({x}ᶜ) 3 c
        (subspaceChains_mono (Set.subset_compl_singleton_iff.mpr hx) 4 hc) ≠ 0 := by
  obtain ⟨e, he, hd⟩ := diskCorrection y hy
  have hh : diskDetectChain + e =
      diskDetectChain + chainBoundary (TopCat.of D5) 5 0 + e := by rw [map_zero, add_zero]
  exact ⟨_, hd, explicitDiskChain_hc _ 0 e he hh, explicitDiskChain_hdet _ 0 e he hh⟩

/-- The supported correction needed below follows from equality in relative homology.
Here `B` is the complement of the seam core in the attaching region. -/
theorem correction_of_relative_equality {X : TopCat} (B : Set ↑X) (m : ℕ)
    (u t : SingularChain X (m + 2))
    (hu : chainBoundary X (m + 1) u ∈ subspaceChains B (m + 1))
    (ht : chainBoundary X (m + 1) t ∈ subspaceChains B (m + 1))
    (heq : relClassOf B m u hu = relClassOf B m t ht) :
    ∃ b : SingularChain X (m + 3),
      t + chainBoundary X (m + 2) b - u ∈ subspaceChains B (m + 2) := by
  have hsum : relClassOf B m (u + t) (by rw [map_add]; exact Submodule.add_mem _ hu ht) = 0 := by
    rw [relClassOf_add B m u t hu ht, heq, ZModModule.add_self]
  rw [relClassOf, RelativeHomology.mk_eq_zero_iff] at hsum
  obtain ⟨w, hw⟩ := hsum
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  change Submodule.Quotient.mk (p := subspaceChains B (m + 2))
    (chainBoundary X (m + 2) b) = Submodule.Quotient.mk (u + t) at hw
  rw [Submodule.Quotient.eq] at hw
  refine ⟨b, ?_⟩
  rw [show t + chainBoundary X (m + 2) b - u =
      (t + t) + (chainBoundary X (m + 2) b - (u + t)) by abel,
    ZModModule.add_self, zero_add]
  exact hw

/-- Two attaching chains may differ by a boundary on the attaching region plus
an error away from the core. Absorb the former into the ambient chain and the
latter into its remainder. No closedness or openness of the core is required. -/
theorem adjustOnSubset {X : TopCat} (S : Set ↑X) (K : Set ↥S) (n : ℕ)
    {c : SingularChain X (n + 1)} {v : SingularChain X n}
    (u t : SingularChain (sub S) n)
    (hc : chainBoundary X n c = mapChain (ambIncl S) n t + v)
    (hv : ∀ a ∈ K, v ∈ subspaceChains ({a.val}ᶜ) n)
    (hrel : ∃ b : SingularChain (sub S) (n + 1),
      t + chainBoundary (sub S) n b - u ∈ subspaceChains (X := sub S) Kᶜ n) :
    ∃ e : SingularChain X (n + 1), e ∈ subspaceChains S (n + 1) ∧
      ∃ r : SingularChain X n, chainBoundary X n (c + e) = mapChain (ambIncl S) n u + r ∧
        ∀ a ∈ K, r ∈ subspaceChains ({a.val}ᶜ) n := by
  obtain ⟨b, hb⟩ := hrel
  let δ := t + chainBoundary (sub S) n b - u
  refine ⟨chainIncl S (n + 1) b, ⟨b, rfl⟩, chainIncl S n δ + v, ?_, ?_⟩
  · rw [map_add, hc, ← chainIncl_chainBoundary, mapChain_ambIncl, add_right_comm,
      ← map_add, ← add_assoc, ← map_add, show u + δ = t + chainBoundary (sub S) n b
        from add_sub_cancel _ _]
  · intro a ha
    refine Submodule.add_mem _ ?_ (hv a ha)
    apply (SingularExcisionIso.chainIncl_mem_subspaceChains_iff ({a.val}ᶜ) S δ).mpr
    have hK : Kᶜ ⊆ Subtype.val ⁻¹' ({a.val}ᶜ : Set ↑X) := by
      intro p hp he
      exact hp ((Subtype.ext (show p.val = a.val from he)) ▸ ha)
    exact subspaceChains_mono (X := sub S) hK n hb

/-- A second correction supported on the attaching set still preserves detection. -/
private theorem preserveDisk {S : Set D5} (hS : S ⊆ Ssph)
    {c e : SingularChain (TopCat.of D5) 5}
    (hc : chainBoundary (TopCat.of D5) 4 c ∈ subspaceChains (X := TopCat.of D5) Ssph 4)
    (hdet : ∀ x : D5, ∀ hx : x ∉ Ssph, relClassOf (X := TopCat.of D5) ({x}ᶜ) 3 c
      (subspaceChains_mono (Set.subset_compl_singleton_iff.mpr hx) 4 hc) ≠ 0)
    (he : e ∈ subspaceChains (X := TopCat.of D5) S 5) :
    ∃ hc' : chainBoundary (TopCat.of D5) 4 (c + e) ∈ subspaceChains (X := TopCat.of D5) Ssph 4,
      ∀ x : D5, ∀ hx : x ∉ Ssph, relClassOf (X := TopCat.of D5) ({x}ᶜ) 3 (c + e)
        (subspaceChains_mono (Set.subset_compl_singleton_iff.mpr hx) 4 hc') ≠ 0 := by
  have he' := subspaceChains_mono (X := TopCat.of D5) hS 5 he
  refine ⟨?_, ?_⟩
  · rw [map_add]
    exact Submodule.add_mem _ hc (chainBoundary_mem_subspaceChains _ 4 e he')
  · intro x hx
    exact relClassOf_ne_zero_of_congr (Set.subset_compl_singleton_iff.mpr hx) 3
      rfl he' _ _ (hdet x hx)

/-- Pushforward takes a chain missing a given point to one missing its image. -/
private theorem push_away {P W : Type} [TopologicalSpace P] [TopologicalSpace W]
    {j : P → W} (hj : Topology.IsEmbedding j) {a : P} {x : W} (hx : j a = x)
    {n : ℕ} {c : SingularChain (TopCat.of P) n}
    (hc : c ∈ subspaceChains (X := TopCat.of P) ({a}ᶜ) n) :
    closedEmbeddingChain hj n c ∈ subspaceChains (X := TopCat.of W) ({x}ᶜ) n := by
  subst x
  have hsub : ({a}ᶜ : Set P) ⊆ j ⁻¹' ({j a}ᶜ : Set W) :=
    fun _ hb he => hb (hj.injective he)
  exact (closedEmbeddingChain_mem_iff_preimage hj n c).mpr
    (subspaceChains_mono (X := TopCat.of P) hsub n hc)

private theorem cancel_common {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} (h : x = y) (a b : V) : x + a + (y + b) = a + b := by
  rw [h, add_add_add_comm, ZModModule.add_self, zero_add]

private theorem cancel_push {P Q W : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace W] {f : P → W} {g : Q → W}
    (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g)
    {n : ℕ} {p : P} {q : Q} (hfg : f p = g q)
    {c u w : SingularChain (TopCat.of P) n} {d t v : SingularChain (TopCat.of Q) n}
    (hc : c = u + w) (hd : d = t + v)
    (hu : closedEmbeddingChain hf n u = closedEmbeddingChain hg n t)
    (hw : w ∈ subspaceChains (X := TopCat.of P) ({p}ᶜ) n)
    (hv : v ∈ subspaceChains (X := TopCat.of Q) ({q}ᶜ) n) :
    closedEmbeddingChain hf n c + closedEmbeddingChain hg n d ∈
      subspaceChains (X := TopCat.of W) ({g q}ᶜ) n := by
  rw [hc, hd, closedEmbeddingChain_add, closedEmbeddingChain_add, cancel_common hu]
  exact Submodule.add_mem _ (push_away hf hfg hw) (push_away hg rfl hv)

variable (s t : SingularManifold.{0} PUnit.{1} (0 : WithTop ℕ∞) (𝓡 4)) [T2Space s.M]
  [CompactSpace s.M] [Nonempty s.M] [PreconnectedSpace s.M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) s.M]
  (S : Set D5) (hS : IsClosed S) (φ : ↥S → s.M × Set.Icc (0 : ℝ) 1)
  (hφ : Continuous φ) (hφinj : Function.Injective φ)
  (cd : SeamCollarDatum (ktHandleAttachment s.M D5 S hS φ hφ hφinj).carrier)
  (hseam : (ktHandleAttachment s.M D5 S hS φ hφ hφinj).seamRegion ⊆ cd.seamNbhd)
  (d : SurgeredEndDatum s t S hS φ hφ hφinj cd hseam)

/-- The attaching chains need only agree modulo a boundary relative to the
complement of the actual seam core. The zero filling covers literal agreement.
The remainders may meet the attaching locus away from the core.
A local degree check at a core point supplies the sphere class and rules out an
empty core. The resulting glued chain is nonzero by seam detection. -/
theorem coreRow_of_localSphere
    (hφtop : ∀ a : ↥S, ((φ a).2 : ℝ) = 1) (hsphere : S ⊆ Ssph)
    (z : cycles (TopCat.of s.M) (2 + 2))
    (hz : SingularFundamentalClass.fundamentalClass (m := 2) (M := s.M)
      = Homology.mk (TopCat.of s.M) (2 + 2) z)
    (y : cycles (sub (X := TopCat.of D5) Ssph) 4)
    (hlocal : ∃ a ∈ seamCore s t S hS φ hφ hφinj cd hseam d,
      homProj (X := sub (X := TopCat.of D5) Ssph) ({⟨a.val, hsphere a.property⟩}ᶜ) 4
        (Homology.mk _ 4 y) ≠ 0)
    (u uDisk : SingularChain (TopCat.of ↥S) 4)
    (w : SingularChain (cyl (TopCat.of s.M)) 4)
    (v : SingularChain (TopCat.of (ktHandleAttachment s.M D5 S hS φ hφ hφinj).Ha) 4)
    (hw : topSliceB s S hS φ hφ hφinj z = mapChain (seamLegCyl s S φ hφ) 4 u + w)
    (hv : chainIncl (X := TopCat.of D5) Ssph 4 y.val =
      mapChain (seamLegHa s S hS φ hφ hφinj) 4 uDisk + v)
    (hrel : ∃ b : SingularChain (TopCat.of ↥S) 5,
      uDisk + chainBoundary (TopCat.of ↥S) 4 b - u ∈ subspaceChains (X := TopCat.of ↥S)
        (seamCore s t S hS φ hφ hφinj cd hseam d)ᶜ 4)
    (hwout : ∀ a ∈ seamCore s t S hS φ hφ hφinj cd hseam d,
      w ∈ subspaceChains (X := TopCat.of (ktHandleAttachment s.M D5 S hS φ hφ hφinj).B)
        ({φ a}ᶜ) 4)
    (hvout : ∀ a ∈ seamCore s t S hS φ hφ hφinj cd hseam d,
      v ∈ subspaceChains (X := TopCat.of D5) ({a.val}ᶜ) 4) :
    ∃ R : CollarPairCoreRow s t S hS φ hφ hφinj cd hseam d,
      qGen s S hS φ hφ hφinj R.z R.cHa ≠ 0 := by
  obtain ⟨a, haCore, ha⟩ := hlocal
  obtain ⟨c, hc, hbd, hdet⟩ :=
    adaptedDisk y (sphereClass_of_local y ⟨a, hsphere a.property⟩ ha)
  obtain ⟨e, he, r, hr, hrout⟩ := adjustOnSubset (X := TopCat.of D5) S
    (seamCore s t S hS φ hφ hφinj cd hseam d) 4 (c := c) (v := v) u uDisk
    (hc.trans hv) hvout hrel
  obtain ⟨hbd', hdet'⟩ := preserveDisk hsphere hbd hdet he
  suffices h : Nonempty (CollarPairCoreRow s t S hS φ hφ hφinj cd hseam d) by
    obtain ⟨R⟩ := h
    exact ⟨R, R.qGen_ne_zero_of_seamCore_nonempty ⟨a, haCore⟩⟩
  refine ⟨PinPlusTraceDetectionClosure.CollarPairCoreRow.ofTopSeamCancellation
    s t S hS φ hφ hφinj cd hseam d hφtop z hz (c + e) hbd' hdet' ?_⟩
  intro b hb
  let A := ktHandleAttachment s.M D5 S hS φ hφ hφinj
  have hg := closedEmbeddingChain_mapChain_glue_eq
    A.isClosedEmbedding_fromCyl.isEmbedding A.isClosedEmbedding_fromHandle.isEmbedding
    (seamLegCyl s S φ hφ) (seamLegHa s S hS φ hφ hφinj)
    (ContinuousMap.ext (fun p => A.glue p)) 4 u
  exact cancel_push A.isClosedEmbedding_fromCyl.isEmbedding
    A.isClosedEmbedding_fromHandle.isEmbedding (n := 4) (p := φ b) (q := b.val)
    (A.glue b) hw hr hg (hwout b hb) (hrout b hb)

end
end SKEFTHawking.PinPlusTraceBoundaryAdaptation
