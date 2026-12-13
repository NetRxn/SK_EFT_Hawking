import SKEFTHawking.AmbientPositiveCocycle
import SKEFTHawking.TorusCliffordReference

/-!
# Real Clifford closing for the framed product torus

The lifted path uses three spin rotations. The independent reference uses
the transverse velocity and the ordered normals. For a regular simple
periodic projection, the closing equation recovers the product enhancement
on the actual mod-two homology class. No choice of a reference from the
return element or general bordism invariance is assumed.
-/

namespace SKEFTHawking.AmbientPin
open CliffordAlgebra SurfaceAdapted SurfaceComparison
open CircleWindingCocycle KummerHomologyT2 KummerT4GramCross
open ADW.SimplicialSelection
noncomputable section

local instance : TopologicalSpace (CliffordAlgebra Q) :=
  moduleTopology ℝ (CliffordAlgebra Q)

def planePair (i j : Fin 4) (t : ℝ) : CliffordAlgebra Q :=
  ι Q (e i) * ι Q (Real.cos (t/2) • e i + Real.sin (t/2) • e j)

theorem pair_spin {i j : Fin 4} (h : i ≠ j) (t : ℝ) : planePair i j t ∈ spinGroup Q :=
  unit_pair_spin (q_e i) ((q_plane h _ _).trans (Real.cos_sq_add_sin_sq _))

theorem repr_pair (i j : Fin 4) (t : ℝ) : reprCl (planePair i j t) = rotor i j t := by
  rw [planePair,map_mul,repr_e,repr_plane,mul_add,mul_smul_comm,mul_smul_comm,
    SurfacePinReturn.axis_sq]
  rfl

/-- Lift the velocity rotation and the rotations in the two circle planes. -/
def framePath (a : Edge) (f : C(Parameter, Circle)) (d : Parameter) : CliffordAlgebra Q :=
  planePair 1 3 (angleLift f d) *
    (planePair 0 1 (angleLift (firstCircle a) d) * planePair 2 3 (angleLift (secondCircle a) d))

theorem framePath_spin (a : Edge) (f : C(Parameter, Circle)) (d : Parameter) :
    framePath a f d ∈ spinGroup Q :=
  Submonoid.mul_mem _ (pair_spin (by decide : (1 : Fin 4) ≠ 3) _)
    (Submonoid.mul_mem _ (pair_spin (by decide : (0 : Fin 4) ≠ 1) _)
      (pair_spin (by decide : (2 : Fin 4) ≠ 3) _))

theorem repr_framePath (a : Edge) (f : C(Parameter, Circle)) (d : Parameter) :
    reprCl (framePath a f d) = tangentLift a f d := by
  rw [framePath,map_mul,map_mul,repr_pair,repr_pair,repr_pair]
  rfl

theorem framePath_continuous
    (a : Edge) (f : C(Parameter, Circle)) : Continuous (framePath a f) := by
  apply continuous_of_repr
  rw [show reprCl ∘ framePath a f = tangentLift a f from funext (repr_framePath a f)]
  exact tangentLift_continuous a f

theorem framePath_norm
    (a : Edge) (f : C(Parameter, Circle)) (d : Parameter) :
    framePath a f d * reverse (framePath a f d) = 1 := by
  apply reprCl_injective
  rw [map_mul,repr_reverse,repr_framePath,map_one]
  exact (tangentLift_carries a f d).1

theorem framePath_return
    (a : Edge) (ha : rl (X := TwoTorus) a v1 = rl a v0)
    (f : C(Parameter, Circle)) (hf : f v1 = f v0) :
    framePath a f v1 * reverse (framePath a f v0) =
      ((-1 : ℝ) ^ (windMap f + (a2f a + a2s a))) • (1 : CliffordAlgebra Q) := by
  apply reprCl_injective
  rw [map_mul, repr_reverse, repr_framePath, repr_framePath, map_smul, map_one,
    tangent_return a ha f hf _ (tangentLift_continuous a f) (tangentLift_carries a f),
    smul_mul_assoc, (tangentLift_carries a f v0).1]
  rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
  split <;> simp

open SingularHomologyMod2

theorem reference_properties (a : Edge) (d : Parameter) (u v : ℝ)
    (hu : u ^ 2 + v ^ 2 = 1) :
    let J := realReference (coords a d) u v
    J ∈ positiveWords ∧ J * J = -1 ∧ reverse J = -J := by
  intro J
  have hj : J ∈ positiveWords :=
    positiveWords.mul_mem (vector_mem (q_transverseVec a d u v hu))
      (positiveWords.mul_mem (vector_mem (q_normalPlusVec a d))
        (vector_mem (q_normalMinusVec a d)))
  have hs : J * J = -1 := by
    apply reprCl_injective
    unfold J
    rw [map_mul, map_neg, map_one, repr_realReference]
    exact productReference_sq a d u v hu
  refine ⟨hj, hs, ?_⟩
  calc
    reverse J = -(J * J) * reverse J := by rw [hs, neg_neg, one_mul]
    _ = -J := by rw [neg_mul, mul_assoc, (reverse_inverse hj).1, mul_one]

/-- The actual Spin return and ordered Clifford reference recover the product form. -/
theorem real_closing {γ : ℝ → ℂ} (hc : ContDiff ℝ 1 γ)
    (hper : Function.Periodic (torusAngularProjection ∘ γ) 1)
    (hr : ∀ t, deriv γ t ≠ 0) (hs : SimpleProjection γ) :
    let a := angularEdge γ hc.continuous
    let f := velocityDirection γ hc hr
    let A := framePath a f
    let J := realReference (coords a v0) (-(f v0 : ℂ).im) (f v0 : ℂ).re
    Continuous A ∧ (∀ d, A d ∈ spinGroup Q) ∧ J ∈ positiveWords ∧
      J * J = -1 ∧ reverse J = -J ∧
      ∃ he : rl (X := TwoTorus) a v1 = rl a v0,
        ∀ q : ZMod 4, (A v1 * reverse (A v0)) * J ^ q.val = -1 ↔
          q = productForm.q ![kroneckerH 1 PinPlusTorusCup.a (edgeClass a he),
            kroneckerH 1 PinPlusTorusCup.b (edgeClass a he)] := by
  intro a f A J
  have hu : (-(f v0 : ℂ).im) ^ 2 + (f v0 : ℂ).re ^ 2 = 1 := by
    rw [neg_sq, add_comm, sq, sq]
    exact (Complex.normSq_apply (f v0 : ℂ)).symm.trans (Circle.normSq_coe _)
  obtain ⟨hp, hj, hrev⟩ := reference_properties a v0 _ _ hu
  obtain ⟨_, _, he, hm⟩ := canonical_closing hc hper hr hs
  refine ⟨framePath_continuous a f, framePath_spin a f, hp, hj, hrev, he, fun q ↦ ?_⟩
  have hh := hm 1 1 q
  rw [closes_iff _ _ _ _ _ (productReference_sq a v0 _ _ hu)] at hh
  unfold A J
  rw [← reprCl_injective.eq_iff, map_mul, map_mul, repr_reverse, repr_framePath,
    repr_framePath, map_pow, repr_realReference, map_neg, map_one]
  exact hh

end
end SKEFTHawking.AmbientPin
