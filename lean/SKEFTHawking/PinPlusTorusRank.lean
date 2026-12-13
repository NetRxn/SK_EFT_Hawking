import SKEFTHawking.KummerHomologyT2
import SKEFTHawking.SingularKroneckerEquiv
import SKEFTHawking.SphereProdHTwoMod2

/-!
# Degree-one mod-2 cohomology of the two-torus

The integral degree-one classes reduce onto mod-2 homology because integral degree-zero homology
is torsion-free. The two reduced generators bound the dimension, and the Kronecker equivalence
transfers the bound to cohomology.
-/

namespace SKEFTHawking.PinPlusTorusRank

open KummerHomologyT2 (TwoTorus pathConnected_sph1 torusTwoH1EquivIntSph)
open SingularCohomologyMod2 (Cohomology)
open SingularHomologyInt (redHomology)
open SingularHomologyMod2 (Homology)
open SingularKroneckerEquiv (kroneckerHEquiv)
open SingularSphereAcyclic (Sph)

private theorem homologyZero_int_two_torsion_free
    (x : SingularHomologyInt.Homology TwoTorus 0) (hx : (2 : ℤ) • x = 0) : x = 0 := by
  haveI : PathConnectedSpace ↑(Sph 1) := pathConnected_sph1
  haveI : PathConnectedSpace ↑TwoTorus := KummerH0T4.pathConnectedSpace_prod
  let e := KummerH0T4.homologyZeroPathConnectedEquivInt TwoTorus
  have h := congrArg e hx
  rw [map_smul, map_zero] at h
  change (2 : ℤ) * e x = 0 at h
  apply e.injective
  rw [map_zero]
  omega

private noncomputable def gen0 : Homology TwoTorus 1 :=
  redHomology TwoTorus 1 (torusTwoH1EquivIntSph.symm (1, 0))

private noncomputable def gen1 : Homology TwoTorus 1 :=
  redHomology TwoTorus 1 (torusTwoH1EquivIntSph.symm (0, 1))

private theorem redHomology_symm_apply (s t : ℤ) :
    redHomology TwoTorus 1 (torusTwoH1EquivIntSph.symm (s, t)) =
      (s : ZMod 2) • gen0 + (t : ZMod 2) • gen1 := by
  have h : torusTwoH1EquivIntSph.symm (s, t) =
      s • torusTwoH1EquivIntSph.symm (1, 0) + t • torusTwoH1EquivIntSph.symm (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [h, map_add, map_zsmul, map_zsmul, gen0, gen1,
    Int.cast_smul_eq_zsmul (ZMod 2) s, Int.cast_smul_eq_zsmul (ZMod 2) t]

private noncomputable def homologyGenerators :
    (ZMod 2 × ZMod 2) →ₗ[ZMod 2] Homology TwoTorus 1 :=
  (LinearMap.toSpanSingleton (ZMod 2) _ gen0).coprod
    (LinearMap.toSpanSingleton (ZMod 2) _ gen1)

private theorem homologyGenerators_surjective : Function.Surjective homologyGenerators := by
  intro y
  obtain ⟨x, hx⟩ :=
    SphereProdHTwoMod2.redHomology_surjective 0 homologyZero_int_two_torsion_free y
  let p := torusTwoH1EquivIntSph x
  refine ⟨((p.1 : ZMod 2), (p.2 : ZMod 2)), ?_⟩
  change (p.1 : ZMod 2) • gen0 + (p.2 : ZMod 2) • gen1 = y
  rw [← redHomology_symm_apply, show (p.1, p.2) = p from rfl]
  simpa only [p, LinearEquiv.symm_apply_apply] using hx

/-- The actual degree-one mod-2 cohomology of the two-torus is finite-dimensional. -/
theorem finite : FiniteDimensional (ZMod 2) (Cohomology TwoTorus 1) := by
  haveI : FiniteDimensional (ZMod 2) (Homology TwoTorus 1) :=
    Module.Finite.of_surjective homologyGenerators homologyGenerators_surjective
  exact (kroneckerHEquiv (X := TwoTorus) 0).symm.finiteDimensional

/-- The degree-one mod-2 cohomology has dimension at most two. -/
theorem le_two : Module.finrank (ZMod 2) (Cohomology TwoTorus 1) ≤ 2 := by
  rw [(kroneckerHEquiv (X := TwoTorus) 0).finrank_eq, Subspace.dual_finrank_eq]
  simpa only [Module.finrank_prod, Module.finrank_self] using
    LinearMap.finrank_le_finrank_of_surjective homologyGenerators_surjective

end SKEFTHawking.PinPlusTorusRank
