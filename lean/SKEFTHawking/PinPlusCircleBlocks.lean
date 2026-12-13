import SKEFTHawking.CharSurfaceCircle
import SKEFTHawking.PinPlusCharPairNegRealization

/-!
# Circle images in a blocked homology basis

A continuous circle lies in one summand of a disjoint union. In a blocked
basis built from rank-one pieces, its homology image has at most one
nonzero raw Kronecker coordinate. Each block retains its own basis.
-/

namespace SKEFTHawking.PinPlusCircleBlocks

open CharSurface SingularCohomologyMod2 SingularHomologyMod2 SingularFunctoriality
open SingularCohomologyDisjointSum SingularKroneckerBasisBridge
open PinPlusCharPairSurfaceTie PinPlusCharPairNegRealization

/-- Every circle image has zero or one nonzero raw Kronecker coordinate. -/
def UnitSupport {A : TopCat} {n : ℕ}
    (a : Cohomology A 1 ≃ₗ[ZMod 2] (Fin n → ZMod 2)) : Prop :=
  ∀ (f : C(↑Circle1, ↑A)) (c : Homology Circle1 1),
    let w := homologyCoords a (Homology.map f 1 c)
    w = 0 ∨ ∃ i, w = Pi.single i 1

/-- One coordinate over `ZMod 2` has only the zero and unit possibilities. -/
theorem unitSupport_one {A : TopCat}
    (a : Cohomology A 1 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2)) : UnitSupport a := by
  intro f c
  exact (show ∀ w : Fin 1 → ZMod 2, w = 0 ∨ ∃ i, w = Pi.single i 1 by decide) _

private theorem pushforward_unitSupport {n m : ℕ} (e : Fin n → Fin m)
    {v : Fin n → ZMod 2} {w : Fin m → ZMod 2}
    (hw : ∀ j, w j = ∑ i, (Pi.single j 1 : Fin m → ZMod 2) (e i) * v i)
    (hv : v = 0 ∨ ∃ i, v = Pi.single i 1) :
    w = 0 ∨ ∃ j, w = Pi.single j 1 := by
  rcases hv with rfl | ⟨i, rfl⟩
  · left
    funext j
    simp [hw]
  · right
    refine ⟨e i, funext fun j ↦ ?_⟩
    rw [hw, Finset.sum_eq_single i]
    · simp [Pi.single_apply, eq_comm]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp

/-- The disjoint-union basis inherits unit support from both summand bases. -/
theorem unitSupport_sumBasis {A B : TopCat} {n m : ℕ}
    (a : Cohomology A 1 ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (b : Cohomology B 1 ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (ha : UnitSupport a) (hb : UnitSupport b) : UnitSupport (sumBasis a b) := by
  letI : PreconnectedSpace Circle1 := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp :
      1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) _ _)
  intro f c
  change homologyCoords (sumBasis a b) (Homology.map f 1 c) = 0 ∨
    ∃ i, homologyCoords (sumBasis a b) (Homology.map f 1 c) = Pi.single i 1
  rcases continuous_to_sum_factor f with h | h
  · have hf : f = (inlMap A B).comp (factorLeft f h) :=
      ContinuousMap.ext fun z ↦ (inl_factorLeft f h z).symm
    rw [hf, Homology.map_comp, LinearMap.comp_apply]
    exact pushforward_unitSupport (fun i ↦ finSumFinEquiv (Sum.inl i))
      (homologyCoords_sumBasis_map_inlMap a b _) (ha (factorLeft f h) c)
  · have hf : f = (inrMap A B).comp (factorRight f h) :=
      ContinuousMap.ext fun z ↦ (inr_factorRight f h z).symm
    rw [hf, Homology.map_comp, LinearMap.comp_apply]
    exact pushforward_unitSupport (fun i ↦ finSumFinEquiv (Sum.inr i))
      (homologyCoords_sumBasis_map_inrMap a b _) (hb (factorRight f h) c)

end SKEFTHawking.PinPlusCircleBlocks
