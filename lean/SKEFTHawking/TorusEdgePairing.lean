import SKEFTHawking.SurfaceFrameClosing
import SKEFTHawking.PinPlusTorusCup
import SKEFTHawking.SingularSimplexCoordinates

/-!
# Kronecker pairing on closed torus edges

An edge whose endpoints coincide represents a mod-two singular homology class.
The two cohomology classes in the torus cup table pair with that class by the
winding parities used by the product-frame closing test.
-/

namespace SKEFTHawking.SurfaceAdapted

open CategoryTheory
open CircleWindingCocycle KummerHomologyT2 KummerT4GramCross
open SingularCohomologyMod2 (face)
open SingularHomologyMod2
open SingularCohomologyInt (redC redC_apply)

private theorem edge_faces_eq (e : Edge) (he : rl (X := TwoTorus) e v1 = rl e v0) :
    face (0 : Fin 2) e = face (1 : Fin 2) e := by
  have h₀ : faceC (0 : Fin 2) (stdSimplex.vertex (0 : Fin 1)) = v1 := by
    rw [faceC_vertex]
    rfl
  have h₁ : faceC (1 : Fin 2) (stdSimplex.vertex (0 : Fin 1)) = v0 := by
    rw [faceC_vertex]
    rfl
  apply (TwoTorus.toSSetObjEquivStd _).injective
  change rl (SingularCohomologyInt.face (0 : Fin 2) e) =
    rl (SingularCohomologyInt.face (1 : Fin 2) e)
  rw [rl_face, rl_face]
  apply ContinuousMap.ext
  intro t
  rw [show t = stdSimplex.vertex (0 : Fin 1) from @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ _ _]
  simpa only [ContinuousMap.comp_apply, h₀, h₁] using he

/-- The class of the actual singular edge with coefficient one. The endpoint equality
cancels its two boundary terms over `ℤ/2`. -/
noncomputable def edgeClass (e : Edge) (he : rl (X := TwoTorus) e v1 = rl e v0) :
    Homology TwoTorus 1 :=
  Homology.mk _ _ ⟨Finsupp.single e 1, LinearMap.mem_ker.mpr (by
    rw [chainBoundary_single, boundaryBasis, Fin.sum_univ_two, edge_faces_eq e he,
      ZModModule.add_self])⟩

/-- The product frame's winding coordinates evaluate the torus cup-table generators
on the homology class of the closed edge. -/
theorem windVector_eq_kroneckerH (e : Edge) (he : rl (X := TwoTorus) e v1 = rl e v0) :
    windVector e =
      ![kroneckerH 1 PinPlusTorusCup.a (edgeClass e he),
        kroneckerH 1 PinPlusTorusCup.b (edgeClass e he)] := by
  have ha : kroneckerH 1 PinPlusTorusCup.a (edgeClass e he) = (a2f e : ZMod 2) := by
    change kronecker (redC TwoTorus 1 a2f) (Finsupp.single e 1) = _
    rw [kronecker_single, one_mul, redC_apply]
  have hb : kroneckerH 1 PinPlusTorusCup.b (edgeClass e he) = (a2s e : ZMod 2) := by
    change kronecker (redC TwoTorus 1 a2s) (Finsupp.single e 1) = _
    rw [kronecker_single, one_mul, redC_apply]
  rw [windVector, ha, hb]

end SKEFTHawking.SurfaceAdapted
