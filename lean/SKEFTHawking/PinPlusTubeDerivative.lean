import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Local invertibility along a proposed tube core

A chart calculation at each point of the core suffices for local invertibility in the
ambient space. The image must stay in the target chart near the point, since the coordinate
map alone cannot detect where the target chart is being used outside its source.

In dimension four one may check independence of the four derivative columns. In adapted
smooth product charts these encode the tangent and the three transverse directions of
a tube. Constructing the map and checking the columns remain geometric inputs.
-/

namespace SKEFTHawking.PinPlusTube

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {F : X → Y} {s : Set X}
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- An invertible strict derivative in local coordinates gives an ambient local homeomorphism
at every point of `s`. The charts and the derivative may vary with the point. -/
theorem isLocalHomeomorphOn_of_strictFDeriv [CompleteSpace E]
    (h : ∀ p ∈ s, ∃ (u : OpenPartialHomeomorph X E) (v : OpenPartialHomeomorph Y D)
        (A : E ≃L[ℝ] D), p ∈ u.source ∧ (∀ᶠ x in 𝓝 p, F x ∈ v.source) ∧
        HasStrictFDerivAt (v ∘ F ∘ u.symm) (A : E →L[ℝ] D) (u p)) :
    IsLocalHomeomorphOn F s := by
  apply IsLocalHomeomorphOn.mk
  intro p hp
  obtain ⟨u, v, A, hu, hv, hd⟩ := h p hp
  let e := hd.toOpenPartialHomeomorph (v ∘ F ∘ u.symm)
  refine ⟨((u.trans e).trans v.symm).restr (F ⁻¹' v.source), ?_, ?_⟩
  · refine ⟨⟨⟨hu, hd.mem_toOpenPartialHomeomorph_source⟩, ?_⟩, mem_interior_iff_mem_nhds.mpr hv⟩
    change v (F (u.symm (u p))) ∈ v.target
    rw [u.left_inv hu]
    exact v.map_source hv.self_of_nhds
  · intro x hx
    change F x = v.symm (v (F (u.symm (u x))))
    have hxv : x ∈ F ⁻¹' v.source := interior_subset hx.2
    rw [u.left_inv hx.1.1.1, v.left_inv hxv]

/-- In a common finite-dimensional model, a `C¹` coordinate map with injective derivative
at each point of the core suffices. -/
theorem isLocalHomeomorphOn_of_injective_fderiv [FiniteDimensional ℝ E]
    (h : ∀ p ∈ s, ∃ (u : OpenPartialHomeomorph X E) (v : OpenPartialHomeomorph Y E),
        p ∈ u.source ∧ (∀ᶠ x in 𝓝 p, F x ∈ v.source) ∧
        ContDiffAt ℝ 1 (v ∘ F ∘ u.symm) (u p) ∧
        Function.Injective (fderiv ℝ (v ∘ F ∘ u.symm) (u p))) :
    IsLocalHomeomorphOn F s := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply isLocalHomeomorphOn_of_strictFDeriv (E := E) (D := E)
  intro p hp
  obtain ⟨u, v, hu, hv, hc, hi⟩ := h p hp
  let L := fderiv ℝ (v ∘ F ∘ u.symm) (u p)
  let A := (LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv
  exact ⟨u, v, A, hu, hv, hc.hasStrictFDerivAt_fderiv one_ne_zero⟩

/-- A four-dimensional chart test using the images of the standard coordinate vectors. -/
theorem isLocalHomeomorphOn_of_independent_columns
    (h : ∀ p ∈ s, ∃ (u : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)))
        (v : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4))),
        p ∈ u.source ∧ (∀ᶠ x in 𝓝 p, F x ∈ v.source) ∧
        ContDiffAt ℝ 1 (v ∘ F ∘ u.symm) (u p) ∧
        LinearIndependent ℝ (fderiv ℝ (v ∘ F ∘ u.symm) (u p) ∘ EuclideanSpace.basisFun (Fin 4) ℝ)) :
    IsLocalHomeomorphOn F s := by
  apply isLocalHomeomorphOn_of_injective_fderiv (E := EuclideanSpace ℝ (Fin 4))
  intro p hp
  obtain ⟨u, v, hu, hv, hc, hcols⟩ := h p hp
  refine ⟨u, v, hu, hv, hc, ?_⟩
  exact LinearMap.injective_of_linearIndependent
    (f := (fderiv ℝ (v ∘ F ∘ u.symm) (u p)).toLinearMap)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq hcols

end SKEFTHawking.PinPlusTube
