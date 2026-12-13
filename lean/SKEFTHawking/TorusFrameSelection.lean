import SKEFTHawking.SurfaceFrameClosing
import SKEFTHawking.SingularSimplexCoordinates

/-!
# Which enhancement passes the product-frame test?

Realize every pair of integral windings by a closed singular edge on the
same torus. Testing all nonzero mod-two coordinates singles out one
enhancement. The constant edge gives an explicit failure of an unrestricted
test. No identification with an intrinsic Pin⁻ construction is assumed.
-/
namespace SKEFTHawking.SurfaceAdapted
open CategoryTheory Opposite CircleWindingCocycle KummerHomologyT2 KummerT4GramCross
open SurfaceComparison Brown ADW.SimplicialSelection
noncomputable section

def angleEdge (m : ℤ) : C(Parameter, ℝ) :=
  ⟨fun d ↦ m * (2 * Real.pi) * (d : Fin 2 → ℝ) 1,
    continuous_const.mul ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)⟩

private theorem angleEdge_apply (m : ℤ) (d : Parameter) :
    angleEdge m d = m * (2 * Real.pi) * (d : Fin 2 → ℝ) 1 := rfl

def circleEdge (m : ℤ) : C(Parameter, Circle) := Circle.exp.comp (angleEdge m)

theorem circleEdge_closed (m : ℤ) : circleEdge m v1 = circleEdge m v0 := by
  simp [circleEdge, angleEdge_apply]

theorem circleEdge_wind (m : ℤ) : windMap (circleEdge m) = m := by
  apply windMap_eq_of_char _ (angleEdge m) rfl
  rw [circleEdge_closed, sub_self, sub_zero]
  simp [angleEdge_apply]

def productEdge (m n : ℤ) : Edge :=
  (TwoTorus.toSSetObjEquivStd (op (SimplexCategory.mk 1))).symm
    ((c2s.comp (circleEdge m)).prodMk (c2s.comp (circleEdge n)))

theorem productEdge_apply (m n : ℤ) (d : Parameter) :
    rl (X := TwoTorus) (productEdge m n) d =
      (c2s (circleEdge m d), c2s (circleEdge n d)) := by
  rw [rl, productEdge, Equiv.apply_symm_apply]
  rfl

theorem productEdge_closed (m n : ℤ) :
    rl (X := TwoTorus) (productEdge m n) v1 = rl (productEdge m n) v0 := by
  rw [productEdge_apply, productEdge_apply, circleEdge_closed, circleEdge_closed]

theorem windVector_productEdge (m n : ℤ) :
    windVector (productEdge m n) = ![(m : ZMod 2),(n : ZMod 2)] := by
  have h : firstCircle (productEdge m n) = circleEdge m := by
    apply ContinuousMap.ext
    intro d
    change s2c (rl (X := TwoTorus) (productEdge m n) d).1 = _
    rw [productEdge_apply]
    exact s2c_c2s _
  have k : secondCircle (productEdge m n) = circleEdge n := by
    apply ContinuousMap.ext
    intro d
    change s2c (rl (X := TwoTorus) (productEdge m n) d).2 = _
    rw [productEdge_apply]
    exact s2c_c2s _
  rw [windVector, ← first_wind, ← second_wind, h, k, circleEdge_wind, circleEdge_wind]

/-- Full normalized lift and endpoint coordinate freedom. The tested
frame is fixed by the two product coordinates along the entire edge. -/
def Passes (Q : Z4Quadratic (Fin 2)) : Prop :=
  ∀ e : Edge, rl (X := TwoTorus) e v1 = rl e v0 → windVector e ≠ 0 →
    ∀ A : Parameter → Mat, Continuous A →
    (∀ d, Carries (A d) (productAxes (coords e d))) →
    ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → ∀ U V : Matˣ,
      Closes U V (A v1 * sharp (A v0)) (productReference (coords e v0) u v) (Q.q (windVector e))

theorem passes_iff (Q : Z4Quadratic (Fin 2)) :
    Passes Q ↔ Q = productForm := by
  constructor
  · intro hp
    have readout (m n : ℤ) (h : (![(m : ZMod 2),(n : ZMod 2)] : Fin 2 → ZMod 2) ≠ 0) :
        Q.q ![(m : ZMod 2),(n : ZMod 2)] = productForm.q ![(m : ZMod 2),(n : ZMod 2)] := by
      let e := productEdge m n
      have hn : windVector e ≠ 0 := by rw [windVector_productEdge]; exact h
      have he := productEdge_closed m n
      have hc := continuous_productLift e
      have ha := productLift_carries e
      have hu : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
      have eq := (close_product e he _ hc ha _ _ hu 1 1 _).mp
        (hp e he hn _ hc ha _ _ hu 1 1)
      rw [if_neg hn, windVector_productEdge] at eq
      exact eq
    apply Z4Quadratic.ext
    funext x
    rcases (show ∀ y : Fin 2 → ZMod 2,
        y = 0 ∨ y = ![1,0] ∨ y = ![0,1] ∨ y = ![1,1] by decide) x with rfl|rfl|rfl|rfl
    · rw [Q.q_zero, productForm.q_zero]
    · simpa using readout 1 0 (by decide)
    · simpa using readout 0 1 (by decide)
    · simpa using readout 1 1 (by decide)
  · rintro rfl e he hn A ca ha u v hu U V
    rw [close_product e he A ca ha u v hu U V, if_neg hn]

/-- The constant product path cannot be admitted to the same test. -/
theorem zero_control (Q : Z4Quadratic (Fin 2)) :
    let e := productEdge 0 0
    ¬ Closes 1 1 (productLift e v1 * sharp (productLift e v0))
      (productReference (coords e v0) 1 0) (Q.q (windVector e)) := by
  let e := productEdge 0 0
  have hz : windVector e = 0 := by rw [windVector_productEdge]; decide
  dsimp only
  rw [close_product e (productEdge_closed 0 0) _ (continuous_productLift e)
    (productLift_carries e) 1 0 (by norm_num), if_pos hz, hz, Q.q_zero]
  decide

end
end SKEFTHawking.SurfaceAdapted
