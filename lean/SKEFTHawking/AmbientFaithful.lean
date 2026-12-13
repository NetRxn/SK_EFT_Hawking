import SKEFTHawking.AmbientClifford
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import SKEFTHawking.AmbientBladeSigns
import SKEFTHawking.SimultaneousSignIndependence

/-!
# Faithfulness of the real Clifford representation

The exterior algebra computes the real dimension. The gamma products
are independent by simultaneous conjugation, so they detect the entire
algebra. A linear left inverse also detects continuity in the module topology.
-/
namespace SKEFTHawking.AmbientPin
open CliffordAlgebra SurfaceComparison
noncomputable section

def exteriorBasis : Module.Basis (Finset (Fin 4)) ℝ (CliffordAlgebra Q) :=
  ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ExteriorAlgebra).map
    (CliffordAlgebra.equivExterior Q).symm

theorem real_dimension : Module.finrank ℝ (CliffordAlgebra Q) = 16 := by
  rw [Module.finrank_eq_card_basis exteriorBasis]
  simp

theorem faithful_of_independence (v : (Fin 4 → Bool) → CliffordAlgebra Q)
    (h : LinearIndependent ℝ (reprCl ∘ v)) : Function.Injective reprCl := by
  have hl := LinearIndependent.of_comp reprCl.toLinearMap (v := v) h
  apply LinearMap.injective_of_linearIndependent (f := reprCl.toLinearMap)
    (v := v) _ h
  apply hl.span_eq_top_of_card_eq_finrank
  rw [real_dimension]
  simp

open ADW.FiniteGrassmannCoframe

/-- The full real algebra is detected by the four gamma matrices. -/
theorem reprCl_injective : Function.Injective reprCl := by
  let op (i : Fin 4) : Mat →ₗ[ℝ] Mat :=
    { toFun := fun A ↦ gamma i * A * gamma i
      map_add' := by intros; simp [mul_add,add_mul]
      map_smul' := by intros; simp }
  apply faithful_of_independence blade
  exact simultaneous_independent _ op signs signs_injective reprCl_blade_ne_zero
    gamma_mul_reprCl_blade_mul_gamma

local instance clTopology : TopologicalSpace (CliffordAlgebra Q) :=
  moduleTopology ℝ (CliffordAlgebra Q)

local instance clModuleTopology : IsModuleTopology ℝ (CliffordAlgebra Q) := ⟨rfl⟩

/-- Detect continuity in the real, finite-dimensional module topology. -/
theorem continuous_of_repr
    {X : Type*} [TopologicalSpace X] {A : X → CliffordAlgebra Q} (hc : Continuous (reprCl ∘ A)) :
    Continuous A := by
  obtain ⟨g,hg⟩ := reprCl.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr reprCl_injective)
  have he : A = g ∘ (reprCl ∘ A) := by
    funext t
    exact (LinearMap.congr_fun hg (A t)).symm
  rw [he]
  letI := IsModuleTopology.topologicalAddGroup ℝ (CliffordAlgebra Q)
  exact g.continuous_of_finiteDimensional.comp hc

end
end SKEFTHawking.AmbientPin
