/-
Copyright (c) 2026 SK_EFT_Hawking contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import SKEFTHawking.KummerHomologyT2
import SKEFTHawking.ManifoldModelTransport
import SKEFTHawking.PinPlusKTSphereProdReassoc
import SKEFTHawking.PinPlusKTSpinSigmaStockElement

/-!
# A smooth injection of the product of two circles into the four-sphere

Flatten the product atlas on the torus without changing the space used for singular homology.
The map includes each circle into its ambient plane, identifies the pair of planes with ℝ⁴
and takes an inverse stereographic chart. This supplies the smoothness and injectivity fields
of a characteristic pair. No immersion or characteristic-class assertion is needed here.
-/

noncomputable section

namespace SKEFTHawking.PinPlusTorusSphere

open scoped Manifold
open BordismTheory ManifoldModelTransport PinPlusKTSpinSigmaStockElement
open KummerHomologyT2 (TwoTorus)

variable {k : WithTop ℕ∞}

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev C1 := Metric.sphere (0 : E 2) 1
private abbrev T := C1 × C1

private def flatten : (E 1 × E 1) ≃L[ℝ] E 2 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin])

-- Expose the product model without its ModelProd tag for linear transport.
private local instance prodCharts : ChartedSpace (E 1 × E 1) T :=
  inferInstanceAs (ChartedSpace (ModelProd (E 1) (E 1)) T)

private local instance prodSmooth : IsManifold 𝓘(ℝ, E 1 × E 1) k T := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓡 1) (I' := 𝓡 1) C1 C1

private local instance flatCharts : ChartedSpace (E 2) T :=
  transportedChartedSpace flatten T

/-- The product torus with its charts written in the flat surface model. -/
def torusSM : SingularManifold.{0} PUnit.{1} k (𝓡 2) where
  M := ↑TwoTorus
  chartedSpace := flatCharts
  compactSpace := inferInstanceAs (CompactSpace T)
  isManifold := isManifold_transport T flatten
  f := fun _ ↦ PUnit.unit
  hf := continuous_const

/-- The underlying product of metric spheres is Hausdorff. -/
theorem torusT2 : T2Space (torusSM (k := k)).M := inferInstanceAs (T2Space T)

private def planes : T → E 2 × E 2 := Prod.map Subtype.val Subtype.val

private theorem planes_smooth : ContMDiff 𝓘(ℝ, E 1 × E 1) 𝓘(ℝ, E 2 × E 2) k planes := by
  rw [modelWithCornersSelf_prod]
  have h : ContMDiff (𝓡 1) (𝓡 2) k (Subtype.val : C1 → E 2) :=
    contMDiff_coe_sphere
  exact (h.comp contMDiff_fst).prodMk_space (h.comp contMDiff_snd)

-- In flattened coordinates the inverse chart first applies the inverse linear equivalence.
private theorem planes_flat : ContMDiff (𝓡 2) 𝓘(ℝ, E 2 × E 2) k planes := by
  intro x
  apply contMDiffAt_iff_source.mpr
  have h := contMDiffAt_iff_source.mp (planes_smooth (k := k) x)
  rw [modelWithCornersSelf_coe, Set.range_id, contMDiffWithinAt_univ] at h
  let y := extChartAt 𝓘(ℝ, E 1 × E 1) x x
  have h' : ContMDiffAt (𝓡 2) 𝓘(ℝ, E 2 × E 2) k
      ((planes ∘ (extChartAt 𝓘(ℝ, E 1 × E 1) x).symm) ∘ flatten.symm) (flatten y) := by
    refine ContMDiffAt.comp _ ?_ (flatten.symm.contDiff.contMDiff _)
    rw [flatten.symm_apply_apply]
    exact h
  exact h'.contMDiffWithinAt

private def chart4 := stereographic' 4 (SingularSphereBottom.basePoint 4)

private theorem chart4_smooth : ContMDiff (𝓡 4) (𝓡 4) k chart4.symm := by
  intro x
  apply contMDiffAt_symm_of_mem_maximalAtlas
  · apply IsManifold.subset_maximalAtlas
    exact ⟨SingularSphereBottom.basePoint 4, rfl⟩
  · simp [chart4]

/-- Map the product of circles into the four-sphere by inverse stereographic projection. -/
def emb : (torusSM (k := k)).M → (sphere4SM (k := k)).M :=
  chart4.symm ∘ SpinSigmaRoute.Lmerge ∘ planes

/-- The inclusion, linear identification and inverse chart are all smooth. -/
theorem embSmooth : ContMDiff (𝓡 2) (𝓡 4) k (emb (k := k)) :=
  chart4_smooth.comp (SpinSigmaRoute.Lmerge.contDiff.contMDiff.comp planes_flat)

/-- The chart recovers the ambient coordinates, hence also the two circle points. -/
theorem embInj : Function.Injective (emb (k := k)) := by
  have h : Function.Injective chart4.symm := by
    apply Function.LeftInverse.injective (g := chart4)
    intro x
    exact chart4.right_inv (by simp [chart4])
  have hp : Function.Injective planes := by
    intro x y hxy
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy))
  exact h.comp (SpinSigmaRoute.Lmerge.injective.comp hp)

end SKEFTHawking.PinPlusTorusSphere
