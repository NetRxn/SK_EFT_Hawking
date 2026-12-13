import SKEFTHawking.KummerT4GramCross
import SKEFTHawking.KroneckerRedCompat

/-!
# Mod-2 cup evaluations on the two-torus

The circle coordinate classes and the torus cycle are the mod-2 reductions of the
Kummer representatives. The Alexander–Whitney evaluations give the matrix
with zero diagonal and both off-diagonal entries equal to one.
-/

namespace SKEFTHawking.PinPlusTorusCup

open KummerHomologyT2 (TwoTorus)
open KummerT4GramCross (a2f a2s a2f_cocycle a2s_cocycle t2chain t2_cycle
  V2_ff V2_fs V2_sf V2_ss)
open SingularCohomologyInt (SingularCochainInt redKer redKer_coe redC_cup)
open SingularCohomologyMod2 (Cohomology cupH cupH_mk_mk)
open SingularHomologyInt (redHomology redHomology_mk kronecker_redCompat)
open SingularHomologyMod2 (Homology kroneckerH kroneckerH_mk_mk)

private noncomputable def reduceCocycle (f : SingularCochainInt TwoTorus 1)
    (hf : SingularCohomologyInt.coboundaryₗ TwoTorus 1 f = 0) : Cohomology TwoTorus 1 :=
  Cohomology.mk TwoTorus 1 (redKer TwoTorus 1 ⟨f, LinearMap.mem_ker.mpr hf⟩)

/-- The mod-2 first-circle coordinate class. -/
noncomputable def a : Cohomology TwoTorus 1 := reduceCocycle a2f a2f_cocycle

/-- The mod-2 second-circle coordinate class. -/
noncomputable def b : Cohomology TwoTorus 1 := reduceCocycle a2s a2s_cocycle

/-- The class of the mod-2 reduction of the integral torus cross cycle. -/
noncomputable def c : Homology TwoTorus 2 :=
  redHomology TwoTorus 2
    (SingularHomologyInt.Homology.mk TwoTorus 2 ⟨t2chain, LinearMap.mem_ker.mpr t2_cycle⟩)

private theorem evaluate (f g : SingularCochainInt TwoTorus 1)
    (hf : SingularCohomologyInt.coboundaryₗ TwoTorus 1 f = 0)
    (hg : SingularCohomologyInt.coboundaryₗ TwoTorus 1 g = 0) :
    kroneckerH 2 (cupH (reduceCocycle f hf) (reduceCocycle g hg)) c =
      (SingularHomologyInt.kronecker (SingularCohomologyInt.cup f g) t2chain : ZMod 2) := by
  simp only [reduceCocycle, Cohomology.mk, cupH_mk_mk, c, redHomology_mk,
    Homology.mk, kroneckerH_mk_mk, redKer_coe]
  exact ((kronecker_redCompat (SingularCohomologyInt.cup f g) t2chain).trans
    (congrArg (fun h => SingularHomologyMod2.kronecker h
      (SingularHomologyInt.redChain TwoTorus 2 t2chain)) (redC_cup f g))).symm

theorem aa : kroneckerH 2 (cupH a a) c = 0 := by
  rw [a, evaluate, V2_ff, Int.cast_zero]

theorem ab : kroneckerH 2 (cupH a b) c = 1 := by
  rw [a, b, evaluate, V2_fs]
  decide

theorem ba : kroneckerH 2 (cupH b a) c = 1 := by
  rw [b, a, evaluate, V2_sf, Int.cast_one]

theorem bb : kroneckerH 2 (cupH b b) c = 0 := by
  rw [b, evaluate, V2_ss, Int.cast_zero]

end SKEFTHawking.PinPlusTorusCup
