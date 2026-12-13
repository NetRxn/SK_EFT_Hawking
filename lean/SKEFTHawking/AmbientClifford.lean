import SKEFTHawking.TorusSimpleClosure
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# Real Clifford representation of the adapted lifts

The real positive form gives unit vectors square +1. Reversion fixes those
vectors and intertwines with the ADW pairing adjoint. Mathlib's Clifford star
negates vectors. Thus a single such vector fails its unitary test, while a
pair lies in spinGroup. We construct real Clifford witnesses for the surface
matrices. The image statements here are pointwise. AmbientFaithful proves
faithfulness and AmbientPinCover constructs the ambient double cover.
The geometric reduction and physical particle identification remain open.
-/
namespace SKEFTHawking.AmbientPin
open ADW.FiniteGrassmannCoframe ADW.SimplicialSelection SurfaceComparison SurfacePinReturn
open CliffordAlgebra
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 4)

def Q : QuadraticForm ℝ E :=
  ∑ i : Fin 4, (QuadraticMap.sq (R := ℝ) (A := ℝ)).comp
    (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 4 ↦ ℝ) i).toLinearMap

theorem q_apply (v : E) : Q v = ∑ i, v i * v i := by
  rw [Q, QuadraticMap.sum_apply]
  rfl

def symbol : E →ₗ[ℝ] Mat where
  toFun v := ∑ i, v i • gamma i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum,smul_smul]

theorem symbol_square (v : E) : symbol v * symbol v = algebraMap ℝ Mat (Q v) := by
  let f := fun i : Fin 4 ↦ v i • gamma i
  have pair (i j : Fin 4) : f i * f j + f j * f i =
      if i = j then (v i * v i) • (1 : Mat) + (v i * v i) • (1 : Mat) else 0 := by
    by_cases h : i = j
    · subst j; simp only [f, smul_mul_assoc, mul_smul_comm, axis_sq, smul_smul, if_true]
    simp only [f, if_neg h, smul_mul_assoc, mul_smul_comm, smul_smul,
      axis_anticommutes h, smul_neg, mul_comm (v i) (v j), neg_add_cancel]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ ↦ Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ pair i j))
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_smul] at h
  rw [q_apply, Algebra.algebraMap_eq_smul_one]
  change (∑ i, f i) * (∑ i, f i) = _
  rw [← two_smul ℝ, ← two_smul ℝ] at h
  exact smul_right_injective Mat (by norm_num : (2 : ℝ) ≠ 0) h

def reprCl : CliffordAlgebra Q →ₐ[ℝ] Mat := CliffordAlgebra.lift Q ⟨symbol, symbol_square⟩

theorem reprCl_vec (v : E) : reprCl (ι Q v) = symbol v :=
  lift_ι_apply symbol symbol_square v

theorem positive_unit_not_mathlib_pin (v : E) (h : Q v = 1) : ι Q v ∉ pinGroup Q := by
  intro hv
  have he := congrArg reprCl (pinGroup.star_mul_self_of_mem hv)
  rw [star_ι, neg_mul, ι_sq_scalar, h, map_one, map_neg, map_one] at he
  have hh := congrArg (fun a : Mat ↦ a 0 0) he
  norm_num at hh

theorem repr_reverse (a : CliffordAlgebra Q) :
    reprCl (reverse a) = sharp (reprCl a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [reverse.commutes, reprCl.commutes, Algebra.algebraMap_eq_smul_one]
    change (r : ℂ) • (1 : Mat) = sharp ((r : ℂ) • 1)
    rw [sharp_smul,sharp_one]
  | ι v =>
    rw [reverse_ι,reprCl_vec]
    change (∑ i, (v i : ℂ) • gamma i) = sharp (∑ i, (v i : ℂ) • gamma i)
    simp only [Fin.sum_univ_four, sharp_add,sharp_smul,sharp_gamma]
  | mul a b ha hb => rw [reverse.map_mul,map_mul,map_mul,sharp_mul,ha,hb]
  | add a b ha hb => rw [map_add,map_add,map_add,sharp_add,ha,hb]

theorem unit_square {v : E} (h : Q v = 1) : ι Q v * ι Q v = 1 := by
  rw [ι_sq_scalar,h,map_one]

def vectorUnit (v : E) (h : Q v = 1) : (CliffordAlgebra Q)ˣ :=
  ⟨ι Q v,ι Q v,unit_square h,unit_square h⟩

theorem lipschitz {v : E} (h : Q v = 1) : vectorUnit v h ∈ lipschitzGroup Q :=
  Subgroup.subset_closure ⟨v,rfl⟩

theorem unit_pair_spin {v w : E} (hv : Q v = 1) (hw : Q w = 1) :
    ι Q v * ι Q w ∈ spinGroup Q := by
  apply spinGroup.mem_iff.mpr
  refine ⟨?_,ι_mul_ι_mem_evenOdd_zero Q v w⟩
  change ↑(vectorUnit v hv * vectorUnit w hw) ∈ pinGroup Q
  refine pinGroup.units_mem_iff.mpr ⟨Subgroup.mul_mem _ (lipschitz hv) (lipschitz hw), ?_⟩
  change ι Q v * ι Q w ∈ unitary (CliffordAlgebra Q)
  constructor
  · rw [star_mul,star_ι,star_ι,neg_mul_neg,mul_assoc,← mul_assoc (ι Q v),unit_square hv,one_mul,
      unit_square hw]
  · rw [star_mul,star_ι,star_ι,neg_mul_neg,mul_assoc,← mul_assoc (ι Q w),unit_square hw,one_mul,
      unit_square hv]

theorem reflection {x : E} (h : Q x = 1) (v : E) :
    -(ι Q x * ι Q v * ι Q x) = ι Q (v - QuadraticMap.polar Q x v • x) := by
  rw [ι_mul_ι_comm,sub_mul, mul_assoc (ι Q v),unit_square h,mul_one,neg_sub,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_sub,map_smul]

open SurfaceAdapted

def e (i : Fin 4) : E := EuclideanSpace.single i 1

theorem repr_e (i : Fin 4) : reprCl (ι Q (e i)) = gamma i := by
  rw [reprCl_vec]
  change (∑ j, e i j • gamma j) = _
  simp [e,ite_smul]

theorem q_e (i : Fin 4) : Q (e i) = 1 := by
  rw [q_apply]
  simp [e]

theorem q_plane {i j : Fin 4} (h : i ≠ j) (a b : ℝ) :
    Q (a • e i + b • e j) = a ^ 2 + b ^ 2 := by
  rw [q_apply]
  have hs (k : Fin 4) : (a • e i + b • e j) k * (a • e i + b • e j) k =
      (if k = i then a ^ 2 else 0) + (if k = j then b ^ 2 else 0) := by
    by_cases hi : k = i
    · subst k; simp [e,h,sq]
    by_cases hj : k = j
    · subst k; simp [e,h.symm,sq]
    simp [e,hi,hj]
  simp_rw [hs]
  simp [Finset.sum_add_distrib]

theorem repr_plane (i j : Fin 4) (a b : ℝ) :
    reprCl (ι Q (a • e i + b • e j)) = (a:ℂ) • gamma i + (b:ℂ) • gamma j := by
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,repr_e,repr_e]
  rfl

theorem rotor_spin {i j : Fin 4} (h : i ≠ j) (t : ℝ) :
    ∃ x ∈ spinGroup Q, reprCl x = rotor i j t := by
  let u := Real.cos (t/2) • e i + Real.sin (t/2) • e j
  have hu : Q u = 1 := (q_plane h _ _).trans (Real.cos_sq_add_sin_sq _)
  refine ⟨_,unit_pair_spin (q_e i) hu, ?_⟩
  unfold u
  rw [map_mul,repr_e,repr_plane,mul_add,mul_smul_comm,mul_smul_comm,axis_sq]
  rfl

def SpinImage (A : Mat) : Prop := ∃ x ∈ spinGroup Q, reprCl x = A

theorem SpinImage.mul {A B : Mat} (h : SpinImage A) (k : SpinImage B) : SpinImage (A * B) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := k
  exact ⟨_,Submonoid.mul_mem _ hx hy,map_mul reprCl x y⟩

theorem SpinImage.neg {A : Mat} (h : SpinImage A) : SpinImage (-A) := by
  have hm : SpinImage (-1) := by
    rw [← rotor_two_pi 0 1]
    exact rotor_spin (by decide) _
  simpa using hm.mul h

theorem tangent_spin (a : Edge) (f : C(Parameter, Circle)) (d : Parameter) (A : Mat)
    (h : Carries A (tangentAxes (productAxes (coords a d)) (f d))) : SpinImage A := by
  have k : SpinImage (tangentLift a f d) :=
    SpinImage.mul (rotor_spin (by decide : (1 : Fin 4) ≠ 3) _)
      (SpinImage.mul (rotor_spin (by decide : (0 : Fin 4) ≠ 1) _)
        (rotor_spin (by decide : (2 : Fin 4) ≠ 3) _))
  rcases h.sign (tangentLift_carries a f d) with rfl|rfl
  · exact k
  · exact k.neg

open SurfaceDoubleLift

theorem mirror_norm (r : SurfaceDoubleLift.Mirror) :
    ∃ x : (CliffordAlgebra Q)ˣ, x ∈ lipschitzGroup Q ∧
      reverse (x : CliffordAlgebra Q) = ↑x⁻¹ ∧
      star (x : CliffordAlgebra Q) = -↑x⁻¹ ∧
      reprCl x = SurfaceDoubleLift.lift r.a r.b := by
  let u := r.a • e 0 + r.b • e 1
  have hu : Q u = 1 := (q_plane (by decide : (0 : Fin 4) ≠ 1) _ _).trans r.unit
  refine ⟨vectorUnit _ hu * (vectorUnit _ (q_e 2) * vectorUnit _ (q_e 3)),
    Subgroup.mul_mem _ (lipschitz hu) (Subgroup.mul_mem _ (lipschitz (q_e 2)) (lipschitz (q_e 3))),
    ?_, ?_, ?_⟩
  · simp only [Units.val_mul,mul_inv_rev,vectorUnit,reverse.map_mul,reverse_ι]
    rfl
  · simp only [Units.val_mul,mul_inv_rev,vectorUnit,star_mul,star_ι,neg_mul,mul_neg,neg_neg]
    rfl
  · change reprCl (ι Q u * (ι Q (e 2) * ι Q (e 3))) = _
    unfold u
    rw [map_mul,map_mul,repr_e,repr_e,repr_plane,SurfaceDoubleLift.ambient]

theorem lift_word (rs : List Mirror) :
    ∃ x : (CliffordAlgebra Q)ˣ, x ∈ lipschitzGroup Q ∧
      reverse (x : CliffordAlgebra Q) = ↑x⁻¹ ∧
      star (x : CliffordAlgebra Q) = (transition rs).det • (↑x⁻¹ : CliffordAlgebra Q) ∧
      reprCl x = word rs := by
  induction rs with
  | nil =>
    exact ⟨1, Subgroup.one_mem _, by simp [reverse.map_one], by simp [transition], by simp [word]⟩
  | cons r rs ih =>
    obtain ⟨x,hx,hr,hs,he⟩ := ih
    obtain ⟨y,hy,kr,ks,ke⟩ := mirror_norm r
    refine ⟨x*y,Subgroup.mul_mem _ hx hy, ?_, ?_, ?_⟩
    · rw [Units.val_mul,reverse.map_mul,hr,kr,mul_inv_rev,Units.val_mul]
    · rw [Units.val_mul,star_mul,hs,ks,transition,Matrix.det_mul,mirror_det,mul_inv_rev,
        Units.val_mul,neg_mul,mul_smul_comm,neg_one_mul,neg_smul]
    · rw [Units.val_mul,map_mul,he,ke,word]

theorem ambient_word {T : Plane} {A : Mat} (h : Over T A) :
    ∃ x : (CliffordAlgebra Q)ˣ, x ∈ lipschitzGroup Q ∧
      reverse (x : CliffordAlgebra Q) = ↑x⁻¹ ∧ reprCl x = A ∧
      ((x : CliffordAlgebra Q) ∈ pinGroup Q ↔ T.det = 1) := by
  obtain ⟨rs,rfl,rfl⟩ := h.word_rep
  obtain ⟨x,hx,hr,hs,he⟩ := lift_word rs
  refine ⟨x,hx,hr,he,?_⟩
  rw [pinGroup.units_mem_iff]
  simp only [hx,true_and]
  constructor
  · intro hu
    have ha := hu.1
    rw [hs,smul_mul_assoc,Units.inv_mul] at ha
    have hb := congrArg reprCl ha
    rw [map_smul,map_one] at hb
    have hh := congrArg (fun a : Mat ↦ a 0 0) hb
    simpa using hh
  · intro hd
    rw [hd,one_smul] at hs
    exact ⟨by rw [hs,Units.inv_mul],by rw [hs,Units.mul_inv]⟩

open CircleWindingCocycle KummerHomologyT2 SingularHomologyMod2

theorem canonical_closing {γ : ℝ → ℂ} (hc : ContDiff ℝ 1 γ)
    (hper : Function.Periodic (torusAngularProjection ∘ γ) 1)
    (hr : ∀ t, deriv γ t ≠ 0) (hs : SimpleProjection γ) :
    let a := angularEdge γ hc.continuous
    let f := velocityDirection γ hc hr
    let A := tangentLift a f
    Continuous A ∧ (∀ d, SpinImage (A d)) ∧
      ∃ he : rl (X := TwoTorus) a v1 = rl a v0,
        ∀ (U V : Matˣ) (q : ZMod 4),
          Closes U V (A v1 * sharp (A v0))
            (productReference (coords a v0) (-(f v0 : ℂ).im) (f v0 : ℂ).re) q ↔
          q = productForm.q ![kroneckerH 1 PinPlusTorusCup.a (edgeClass a he),
            kroneckerH 1 PinPlusTorusCup.b (edgeClass a he)] := by
  intro a f A
  have he : rl (X := TwoTorus) a v1 = rl a v0 := by
    rw [angular_apply, angular_apply, show v1.val 1 = 1 from coe_v1_one,
      show v0.val 1 = 0 from coe_v0_one]
    simpa [Function.comp_def] using hper 0
  refine ⟨tangentLift_continuous a f, fun d ↦ tangent_spin a f d _ (tangentLift_carries a f d),
    he, fun U V q ↦ ?_⟩
  rw [← windVector_eq_kroneckerH a he]
  exact closes_simple hc hper hr hs A (tangentLift_continuous a f)
    (tangentLift_carries a f) U V q

end
end SKEFTHawking.AmbientPin
