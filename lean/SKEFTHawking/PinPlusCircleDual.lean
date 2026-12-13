import SKEFTHawking.CharSurfacePDTransport
import SKEFTHawking.PinPlusCharPairData
import SKEFTHawking.SingularCapChainIncl
import SKEFTHawking.SingularCapHomology

/-!
# The mod-two class a characteristic circle must represent

The polar identity on the bundled pair determines a target in surface homology for
each enhancement vector. The construction uses the carried surface class throughout.
Finding an embedded circle representing this target remains a geometric problem.
-/

namespace SKEFTHawking.PinPlusCircleDual

open scoped Manifold
open BordismTheory PinPlusCharPairData CharSurfacePDTransport
open SingularHomologyMod2 SingularCohomologyMod2 SingularCapHomology PoincareDualityConstruct

/-- Cup–cap adjunction in degree one, with the test class first in the cup product.
It holds against any mod-two two-cycle class. -/
theorem kroneckerH_cap_one {X : TopCat} (c : Homology X 2) (a b : Cohomology X 1) :
    kroneckerH 1 a (capH 1 0 b c) = kroneckerH 2 (cupH a b) c := by
  rw [cupH_symm a b]
  obtain ⟨fa, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨fb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  simp only [cupH_mk_mk, kroneckerH_mk_mk]
  exact (SingularCapChainIncl.kronecker_cup_cap fb.1 fa.1 z.1).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : WithTop ℕ∞}
variable {I : ModelWithCorners ℝ E (EuclideanSpace ℝ (Fin (2 + 2)))} [I.Boundaryless]
variable {s : SingularManifold PUnit k I} (σ : CharPairStrBundled I s) (x : Fin σ.n → ZMod 2)

/-- The homology class dual to the cohomology vector in the carried basis. -/
noncomputable def dualClass : Homology (TopCat.of σ.surf.M) 1 :=
  capH 1 0 (σ.basis.symm x) σ.surfClass

/-- Evaluation on the target is the polar pairing with the specified vector. -/
theorem kroneckerH_dualClass (a : Cohomology (TopCat.of σ.surf.M) 1) :
    kroneckerH 1 a (dualClass σ x) = σ.q.B (σ.basis a) x := by
  rw [dualClass, kroneckerH_cap_one, ← σ.hpolar, σ.basis.apply_symm_apply]

/-- A candidate class represents the vector exactly when all degree-one tests agree. -/
theorem eq_dualClass_iff (z : Homology (TopCat.of σ.surf.M) 1) :
    z = dualClass σ x ↔ ∀ a, kroneckerH 1 a z = σ.q.B (σ.basis a) x := by
  constructor
  · rintro rfl
    exact kroneckerH_dualClass σ x
  · intro h
    apply sub_eq_zero.mp
    apply homology_eq_zero_of_kroneckerH 1
    intro a
    rw [map_sub, h, kroneckerH_dualClass, sub_self]

/-- Gram-corrected homology coordinates recover the original vector. -/
theorem homologyBasisPD_dualClass :
    homologyBasisPD σ.q σ.basis (dualClass σ x) = x := by
  exact (homologyBasisPD_pd σ.q σ.basis σ.surfClass σ.hpolar
    (fun b ↦ capH 1 0 b σ.surfClass) (kroneckerH_cap_one σ.surfClass)
    (σ.basis.symm x)).trans (σ.basis.apply_symm_apply x)

/-- A nonzero vector rules out every null-homologous representative. -/
theorem dualClass_ne_zero (hx : x ≠ 0) : dualClass σ x ≠ 0 := by
  intro h
  apply hx
  rw [← homologyBasisPD_dualClass σ x, h, map_zero]

end SKEFTHawking.PinPlusCircleDual
