import SKEFTHawking.RP2IntersectionForm
import SKEFTHawking.SingularSubHomSumEnd

/-!
# Projective loops with antipodal lifts

A path on the unit sphere from `u` to `-u` projects to a mod-two cycle. The Smith
representative of the generator of `H¹(ℝP²; ℤ/2)` evaluates to one on this cycle:
its pullback is a coboundary, and the endpoint simplices exhaust the two lifts of
one projective vertex. The rank-one intersection form then identifies the homology
class of the loop with the cap product of the generator and the fundamental class.
-/

namespace SKEFTHawking.SurfaceLoopClass

open RP2PointSet RP2Transfer RP2SmithCochain RP2CupLadder RP2IntersectionForm
open SingularFunctoriality SingularHomologyMod2 SingularCohomologyMod2
open SingularH0PathConnected SingularHomotopyInvariance
open SingularSubHomSumEnd (mapSimplex_constSimplex)
open SingularSurfaceIntersectionForm SingularCapHomology

variable {u : S2}

private theorem same_vertex (u : S2) :
    mapSimplex mkC (constSimplex (-u) 0) = mapSimplex mkC (constSimplex u 0) := by
  rw [mapSimplex_constSimplex, mapSimplex_constSimplex, show mkC (-u) = mkC u from
    RP2Manifold.mk_neg u]

/-- The projected chain is a cycle because the two endpoint vertices coincide downstairs. -/
theorem projectedPath_boundary (p : Path u (-u)) :
    chainBoundary (TopCat.of RP2) 0
      (Finsupp.single (mapSimplex mkC (pathSimplex p)) 1) = 0 := by
  rw [chainBoundary_single, boundaryBasis, Fin.sum_univ_two, face_mapSimplex, face_mapSimplex,
    face_zero_pathSimplex, face_one_pathSimplex, same_vertex, ZModModule.add_self]

/-- The mod-two singular cycle given by projecting an antipodal path. -/
noncomputable def loopCycle (p : Path u (-u)) : cycles (TopCat.of RP2) 1 :=
  ⟨Finsupp.single (mapSimplex mkC (pathSimplex p)) 1, LinearMap.mem_ker.mpr
    (projectedPath_boundary p)⟩

/-- The projected path's homology class. -/
noncomputable def loopClass (p : Path u (-u)) : Homology (TopCat.of RP2) 1 :=
  Homology.mk _ _ (loopCycle p)

private theorem section_endpoints (u : S2) :
    cochainSection 0 oneC (constSimplex (-u) 0) +
      cochainSection 0 oneC (constSimplex u 0) = 1 := by
  have hne : constSimplex (X := TopCat.of S2) (-u) 0 ≠ constSimplex u 0 := by
    intro h
    have he := congrArg (simplexPoint (X := TopCat.of S2)) h
    simp only [simplexPoint, constSimplex, Equiv.apply_symm_apply,
      ContinuousMap.const_apply] at he
    exact ne_neg_of_mem_unit_sphere ℝ u he.symm
  have ht := congrFun (cochainTransfer_cochainSection oneC)
    (mapSimplex mkC (constSimplex u 0))
  rw [cochainTransfer_apply] at ht
  have hm := mem_pair_of_pushforward (constSimplex (X := TopCat.of S2) (-u) 0)
  rw [same_vertex] at hm
  rcases hm with ha | ha <;>
    rcases mem_pair_of_pushforward (constSimplex (X := TopCat.of S2) u 0) with hb | hb
  · exact (hne (ha.trans hb.symm)).elim
  · rw [hb, ha]
    exact ht
  · rw [hb, ha, add_comm]
    exact ht
  · exact (hne (ha.trans hb.symm)).elim

/-- The Smith cocycle evaluates to one on the projected simplex. -/
theorem xRep_projectedPath (p : Path u (-u)) :
    xRep.1 (mapSimplex mkC (pathSimplex p)) = 1 := by
  have h := congrFun (cochainPullback_connectingCochain oneC (LinearMap.mem_ker.mp oneC_mem_ker))
    (pathSimplex (X := TopCat.of S2) p)
  change xRep.1 (mapSimplex mkC (pathSimplex p)) =
    ∑ i : Fin 2, cochainSection 0 oneC (face i (pathSimplex p)) at h
  rw [h, Fin.sum_univ_two, face_zero_pathSimplex, face_one_pathSimplex, section_endpoints]

/-- The generator of degree-one cohomology detects every projected antipodal path. -/
theorem kroneckerH_xRP2_loopClass (p : Path u (-u)) :
    kroneckerH 1 xRP2 (loopClass p) = 1 := by
  rw [xRP2, xpow_one_eq]
  change kronecker xRep.1 (Finsupp.single (mapSimplex mkC (pathSimplex p)) 1) = 1
  rw [kronecker_single, one_mul, xRep_projectedPath]

/-- On every degree-one class, evaluation on the loop is intersection with `xRP2`. -/
theorem kroneckerH_loopClass_eq_intersectionForm (p : Path u (-u))
    (a : Cohomology (TopCat.of RP2) 1) :
    kroneckerH 1 a (loopClass p) = intersectionForm (M := RP2) xRP2 a := by
  obtain ⟨c, rfl⟩ := h1_eq_smul_xRP2 a
  rw [map_smul, LinearMap.smul_apply, kroneckerH_xRP2_loopClass, map_smul,
    intersectionForm_xRP2_self]

/-- Each projected antipodal path represents the Poincaré dual of `xRP2`. -/
theorem loopClass_eq_cap (p : Path u (-u)) :
    loopClass p = capH 1 0 xRP2 (surfaceFundamentalClass (M := RP2)) := by
  apply sub_eq_zero.mp
  refine PoincareDualityConstruct.homology_eq_zero_of_kroneckerH 1 _ (fun a ↦ ?_)
  rw [map_sub, kroneckerH_loopClass_eq_intersectionForm, intersectionForm_eq_kronecker_cap,
    sub_self]

end SKEFTHawking.SurfaceLoopClass
