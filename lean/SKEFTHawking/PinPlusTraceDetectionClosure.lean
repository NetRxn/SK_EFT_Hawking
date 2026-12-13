import SKEFTHawking.PinPlusTraceCapstoneCollarPairSeamDetect
import SKEFTHawking.SingularRelativeCoverMV
import SKEFTHawking.SingularChainSupport

/-!
# Detection at a top-face attachment by closure

Local detection for the very same chain extends to closure points where it remains
a local cycle. A relative filling has a representative with a finite error chain away
from the point. The compact image of that error is closed in a Hausdorff space.

For the existing degree-zero trace model, take points just below the top face.
At each such point the handle summand dies. Detection of the glued chain passes
to the seam itself without any one-sided congruence there. The attachment must
land at the top, and the actual seam cancellation is still needed. This does
not construct adapted cycles, show the core is nonempty, or change regularity.
-/

namespace SKEFTHawking.SingularDetectionClosure

open SKEFTHawking.SingularHomologyMod2 SKEFTHawking.SingularRelativeHomologyMod2
open SKEFTHawking.SingularExcision SKEFTHawking.SingularChainSupport
open SKEFTHawking.SingularRelativeCoverMV

variable {X : TopCat} [T2Space ↑X]

/-- A nonzero local class persists at every closure point where the chain is a local cycle. -/
theorem relClassOf_ne_zero_of_mem_closure {S : Set ↑X} (m : ℕ)
    (c : SingularChain X (m + 2))
    (hdet : ∀ y ∈ S, ∃ hy : chainBoundary X (m + 1) c ∈ subspaceChains ({y}ᶜ) (m + 1),
      relClassOf ({y}ᶜ) m c hy ≠ 0)
    {x : ↑X} (hx : x ∈ closure S)
    (hbd : chainBoundary X (m + 1) c ∈ subspaceChains ({x}ᶜ) (m + 1)) :
    relClassOf ({x}ᶜ) m c hbd ≠ 0 := by
  intro hz
  rw [relClassOf, RelativeHomology.mk_eq_zero_iff] at hz
  obtain ⟨w, hw⟩ := hz
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  change Submodule.Quotient.mk (p := subspaceChains ({x}ᶜ) (m + 2))
    (chainBoundary X (m + 2) u) = Submodule.Quotient.mk c at hw
  rw [Submodule.Quotient.eq] at hw
  let e := chainBoundary X (m + 2) u - c
  have hmiss : x ∉ chainImage e :=
    fun he => chainImage_subset_of_mem_subspaceChains hw he rfl
  obtain ⟨y, hy, hyS⟩ := mem_closure_iff.mp hx (chainImage e)ᶜ
    (isCompact_chainImage e).isClosed.isOpen_compl hmiss
  obtain ⟨hby, hny⟩ := hdet y hyS
  apply hny
  rw [relClassOf, RelativeHomology.mk_eq_zero_iff]
  refine ⟨RelativeChain.mk ({y}ᶜ) (m + 3) u, ?_⟩
  change Submodule.Quotient.mk (p := subspaceChains ({y}ᶜ) (m + 2))
    (chainBoundary X (m + 2) u) = Submodule.Quotient.mk c
  rw [Submodule.Quotient.eq]
  apply mem_subspaceChains_of_support
  intro τ hτ z hz hzy
  rw [Set.mem_singleton_iff] at hzy
  subst z
  exact hy ((mem_chainImage_iff e y).mpr ⟨τ, hτ, hz⟩)

end SKEFTHawking.SingularDetectionClosure

open scoped Manifold
open SKEFTHawking.BordismTheory
open SKEFTHawking.SurgeryFoundation
open SKEFTHawking.SurgeryFoundation.HandleAttachment
open SKEFTHawking.DiskChartGeneric (D5)
open SKEFTHawking.SingularHomologyMod2
open SKEFTHawking.SingularRelativeHomologyMod2
open SKEFTHawking.SingularFunctoriality
open SKEFTHawking.SingularRelativeFunctoriality
open SKEFTHawking.SingularMayerVietoris
open SKEFTHawking.SingularExcision
open SKEFTHawking.SingularRelativeCoverMV
open SKEFTHawking.SingularRelativeCoverMVTransport
open SKEFTHawking.SingularHomotopyInvariance
open SKEFTHawking.SingularRelativeCrossProduct
open SKEFTHawking.SingularRelativeCrossProductRel
open SKEFTHawking.PoincareLefschetzRelFundClass
open SKEFTHawking.PoincareLefschetzRelFundClassCylinder
open SKEFTHawking.PoincareLefschetzRelFundClassCylinderCrossLocalAlphaU
open SKEFTHawking.PinPlusTraceCapstoneSeamTransfer
open SKEFTHawking.PinPlusTraceCapstoneInhabit
open SKEFTHawking.PinPlusTraceCapstoneCoverGlue
open SKEFTHawking.PinPlusTraceDiskCorePair
open SKEFTHawking.PinPlusTraceCapstoneCollarPair
open SKEFTHawking.PinPlusTraceCapstoneCollarPairGeom
open SKEFTHawking.PinPlusTraceCapstoneCollarPairCore
open SKEFTHawking.PinPlusTraceCapstoneCollarPairFace
open SKEFTHawking.PinPlusTraceCapstoneCollarPairEnd
open SKEFTHawking.PinPlusTraceCapstoneCollarPairMatch
open SKEFTHawking.PinPlusTraceCapstoneCollarPairSeamLocal

open SKEFTHawking.PinPlusTraceCapstoneCoverGlueCyl
open SKEFTHawking.PinPlusTraceCapstoneCollarPairSeamDetect
open SKEFTHawking.SingularDetectionClosure SKEFTHawking.SingularSurgeryCoreDetect
namespace SKEFTHawking.PinPlusTraceDetectionClosure

noncomputable section

variable (s t : SingularManifold.{0} PUnit.{1} (0 : WithTop ℕ∞) (𝓡 4)) [T2Space s.M]
  [CompactSpace s.M] [Nonempty s.M] [PreconnectedSpace s.M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) s.M]
  (S : Set D5) (hS : IsClosed S) (φ : ↥S → s.M × Set.Icc (0 : ℝ) 1)
  (hφ : Continuous φ) (hφinj : Function.Injective φ)
  (cd : SeamCollarDatum (ktHandleAttachment s.M D5 S hS φ hφ hφinj).carrier)
  (hseam : (ktHandleAttachment s.M D5 S hS φ hφ hφinj).seamRegion ⊆ cd.seamNbhd)
  (d : SurgeredEndDatum s t S hS φ hφ hφinj cd hseam)

/-- Build the core row using only the seam cancellation on top-face attachments, given the
usual piece data. For a genuine use also establish that the seam core is nonempty. -/
def CollarPairCoreRow.ofTopSeamCancellation (hφtop : ∀ a : ↥S, ((φ a).2 : ℝ) = 1) (z : cycles (TopCat.of s.M) (2 + 2))
    (hz : SKEFTHawking.SingularFundamentalClass.fundamentalClass (m := 2) (M := s.M)
      = Homology.mk (TopCat.of s.M) (2 + 2) z)
    (cHa : SingularChain (TopCat.of (ktHandleAttachment s.M D5 S hS φ hφ hφinj).Ha) (3 + 2))
    (hcHa : chainBoundary (TopCat.of (ktHandleAttachment s.M D5 S hS φ hφ hφinj).Ha) (3 + 1) cHa
      ∈ subspaceChains (X := TopCat.of (ktHandleAttachment s.M D5 S hS φ hφ hφinj).Ha)
          {v : D5 | ‖(v : EuclideanSpace ℝ (Fin 5))‖ = 1} (3 + 1))
    (hdetHa : ∀ (y : (ktHandleAttachment s.M D5 S hS φ hφ hφinj).Ha)
        (hy : y ∉ {v : D5 | ‖(v : EuclideanSpace ℝ (Fin 5))‖ = 1}),
      relClassOf (X := TopCat.of (ktHandleAttachment s.M D5 S hS φ hφ hφinj).Ha) ({y}ᶜ) 3 cHa
        (subspaceChains_mono (Set.subset_compl_singleton_iff.mpr hy) (3 + 1) hcHa) ≠ 0)
    (hlocal : ∀ a ∈ seamCore s t S hS φ hφ hφinj cd hseam d,
      seamMatchGen s S hS φ hφ hφinj z cHa
        ∈ subspaceChains (X := TopCat.of (ktHandleAttachment s.M D5 S hS φ hφ hφinj).carrier)
            ({seamPoint s S hS φ hφ hφinj a}ᶜ) (3 + 1)) :
    CollarPairCoreRow s t S hS φ hφ hφinj cd hseam d := by
  refine CollarPairCoreRow.ofSeamCoreLocal z hz cHa hcHa hdetHa hlocal ?_
  intro a _ hq
  let A := ktHandleAttachment s.M D5 S hS φ hφ hφinj
  letI : T2Space A.carrier := capstone_t2Space s t S hS φ hφ hφinj cd hseam d
  -- A vertical line approaches the seam from within the cylinder.
  let f : Set.Icc (0 : ℝ) 1 → A.carrier := fun u => A.fromCyl ((φ a).1, u)
  have hcont : Continuous f :=
    A.isClosedEmbedding_fromCyl.continuous.comp (continuous_const.prodMk continuous_id)
  have hcl : seamPoint s S hS φ hφ hφinj a ∈ closure (f '' Set.Ioo ⊥ ⊤) := by
    rw [show seamPoint s S hS φ hφ hφinj a = f (φ a).2 from (A.glue a).symm]
    apply image_closure_subset_closure_image hcont
    exact Set.mem_image_of_mem _ (by rw [closure_Ioo (bot_ne_top : (⊥ : Set.Icc (0 : ℝ) 1) ≠ ⊤)]
                                     exact ⟨bot_le, le_top⟩)
  refine relClassOf_ne_zero_of_mem_closure (X := TopCat.of A.carrier) 3 _ ?_ hcl hq
  rintro _ ⟨u, hu, rfl⟩
  -- Strictly below the top the handle is absent, even when the seam itself is large.
  have ho : f u ∉ Set.range A.fromHandle := by
    intro h
    obtain ⟨b, hb⟩ := (mem_range_both_iff_exists_seamPoint (s := s) (hφinj := hφinj)
      (hS := hS) (hφ := hφ) (f u)).mp ⟨⟨_, rfl⟩, h⟩
    have he : φ b = ((φ a).1, u) := A.isClosedEmbedding_fromCyl.injective ((A.glue b).trans hb)
    exact hu.2.ne (Subtype.ext (by simpa [he] using hφtop b))
  let C := capstoneCylBdB s S hS φ hφ hφinj
  have ht : f u ∉ A.fromCyl '' C := by
    rintro ⟨v, hv, he⟩
    have hvu : v = ((φ a).1, u) := A.isClosedEmbedding_fromCyl.injective he
    unfold C at hv
    rw [hvu, capstoneCylBdB, cyl_boundary_eq] at hv
    exact (hv.2 : u = ⊥ ∨ u = ⊤).elim hu.1.ne' hu.2.ne
  have habs : ∀ v ∈ C, A.fromCyl v ∈ A.fromCyl '' C ∪ Set.range A.fromHandle :=
    fun v hv => Or.inl ⟨v,hv,rfl⟩
  have hc := capstoneCylT_hc s S hS φ hφ hφinj z
  have hp := chainBoundary_closedEmbeddingChain_mem_compl A.isClosedEmbedding_fromCyl.isEmbedding
    habs 3 _ hc ht ho
  have hn := cylCore_relClassOf_ne_zero A habs 3 _ hc
    (capstoneCylT_hdet s S hS φ hφ hφinj z hz) ht ho hp
  -- Remove the handle only at the approaching points, never at the limit.
  have he := closedEmbeddingChain_mem_subspaceChains A.isClosedEmbedding_fromHandle.isEmbedding
    (3 + 2) cHa
  have haway := Set.subset_compl_singleton_iff.mpr ho
  have hsum : chainBoundary (TopCat.of A.carrier) (3 + 1) (qGen s S hS φ hφ hφinj z cHa)
      ∈ subspaceChains (X := TopCat.of A.carrier) ({f u}ᶜ) (3 + 1) := by
    rw [qGen, map_add]
    exact Submodule.add_mem _ hp (subspaceChains_mono haway _ (SingularRelativeHomologyMod2.chainBoundary_mem_subspaceChains _ _ _ he))
  exact ⟨hsum, fun hh => hn ((relClassOf_eq_of_congr haway 3 rfl he hsum hp).symm.trans hh)⟩

end
end SKEFTHawking.PinPlusTraceDetectionClosure
