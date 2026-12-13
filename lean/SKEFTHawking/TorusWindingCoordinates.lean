import SKEFTHawking.PinPlusTorusCup
import SKEFTHawking.SurfaceLiftOverlap

/-!
# Ordered torus coordinates and the sign of a lifted rotation

Read the plane coordinates through the same isometry as the winding cocycles
that enter the mod-two cup table. The angle lift may traverse a circle in
either direction. Its half-angle turn detects the integral winding modulo two.
-/
namespace SKEFTHawking.SurfaceAdapted
open CategoryTheory Opposite SingularSphereAcyclic SingularFunctoriality
open CircleWindingCocycle KummerHomologyT2 KummerHomologyT4 KummerT4GramCross
open SurfaceComparison

noncomputable section

abbrev Edge := (TopCat.toSSet.obj TwoTorus).obj (op (SimplexCategory.mk 1))
abbrev Parameter := stdSimplex ℝ (Fin 2)

def firstCircle (e : Edge) : C(Parameter, Circle) :=
  s2c.comp ((SingularProdContractibleInt.prodFst (Sph 1) (Sph 1)).comp (rl e))

def secondCircle (e : Edge) : C(Parameter, Circle) :=
  s2c.comp ((TorusCrossPeel.prodSnd (Sph 1) (Sph 1)).comp (rl e))

theorem first_wind (e : Edge) : windMap (firstCircle e) = a2f e := by
  rw [a2f, SingularCohomologyFunctorialityInt.cochainPullbackInt_apply, windS_apply, windC_apply]
  simp only [rl, mapSimplex, Equiv.apply_symm_apply]
  rfl

theorem second_wind (e : Edge) : windMap (secondCircle e) = a2s e := by
  rw [a2s, SingularCohomologyFunctorialityInt.cochainPullbackInt_apply, windS_apply, windC_apply]
  simp only [rl, mapSimplex, Equiv.apply_symm_apply]
  rfl

def angleLift (f : C(Parameter, Circle)) : C(Parameter, ℝ) :=
  liftMap f v0 _ (Circle.exp_arg (f v0))

theorem lifted_exp (f : C(Parameter, Circle)) (d : Parameter) :
    Circle.exp (angleLift f d) = f d :=
  congrFun (liftMap_lifts f v0 _ (Circle.exp_arg (f v0))) d

theorem angleLift_end (f : C(Parameter, Circle)) (hf : f v1 = f v0) :
    angleLift f v1 = angleLift f v0 + windMap f * (2 * Real.pi) := by
  unfold angleLift
  rw [windMap_spec, liftMap_anchor, hf]

/-- The coordinates here are in the two original planes, before the dimension merge. -/
theorem plane_coordinates (x : ↑(Sph 1)) (t : ℝ) (ht : Circle.exp t = s2c x) :
    x.val 0 = Real.cos t ∧ x.val 1 = Real.sin t := by
  have h : c2s (Circle.exp t) = x := by
    rw [ht]
    exact circleHomeoSph1.apply_symm_apply x
  have he : x.val = complexEuclidLI (Circle.exp t : ℂ) :=
    congrArg Subtype.val h.symm
  rw [he, complexEuclidLI, Complex.isometryOfOrthonormal_apply, Circle.coe_exp]
  simp [Complex.exp_mul_I, EuclideanSpace.basisFun_apply]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_re]
  exact ⟨rfl,rfl⟩

theorem half_turn_wind (J : Mat) (f : C(Parameter, Circle)) (hf : f v1 = f v0) :
    turn J (angleLift f v1) = ((-1 : ℂ) ^ windMap f) • turn J (angleLift f v0) := by
  rw [angleLift_end _ hf, turn, turn, show
    (angleLift f v0 + windMap f * (2 * Real.pi)) / 2 =
    angleLift f v0 / 2 + windMap f * Real.pi by ring,
    Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  simp [smul_add, smul_smul]
end
end SKEFTHawking.SurfaceAdapted
