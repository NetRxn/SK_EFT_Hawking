import SKEFTHawking.TorusCliffordClosing
import SKEFTHawking.AmbientPinCover

/-!
# Ordered normal transport for the product torus

Use the same normalized sum and difference of radial axes at both ends.
Changing this order at one end alone would reverse orientation. The
coordinate law acts oppositely on the forward and closing maps.
Reversing the reference negates the label with the directed passage fixed.
-/

namespace SKEFTHawking.AmbientPin

open CliffordAlgebra SurfaceAdapted CircleWindingCocycle KummerHomologyT2
open ADW.SimplicialSelection ADW.FiniteGrassmannCoframe

noncomputable section

theorem framePath_positive (a : Edge) (f : C(Parameter, Circle)) (d : Parameter) :
    framePath a f d ∈ positiveWords := by
  have hp {i j : Fin 4} (h : i ≠ j) (t : ℝ) : planePair i j t ∈ positiveWords :=
    positiveWords.mul_mem (vector_mem (q_e i))
      (vector_mem ((q_plane h _ _).trans (Real.cos_sq_add_sin_sq _)))
  exact positiveWords.mul_mem (hp (by decide : (1 : Fin 4) ≠ 3) _)
    (positiveWords.mul_mem (hp (by decide : (0 : Fin 4) ≠ 1) _)
      (hp (by decide : (2 : Fin 4) ≠ 3) _))

def torusFrame (a : Edge) (f : C(Parameter, Circle)) (d : Parameter) : Pos :=
  ⟨reverse (framePath a f d), reverse_mem (framePath_positive a f d)⟩

theorem torusFrame_axes (a : Edge) (f : C(Parameter, Circle)) (d : Parameter) (i : Fin 4) :
    reprCl (ι Q (projection (torusFrame a f d) (e i))) =
      tangentAxes (productAxes (coords a d)) (f d) i := by
  rw [projection_action]
  change reprCl (involute (reverse (framePath a f d)) * ι Q (e i) *
    reverse (reverse (framePath a f d))) = _
  rw [← reverse_involute, spinGroup.involute_eq (framePath_spin a f d), reverse_reverse,
    map_mul, map_mul, repr_reverse, repr_e, repr_framePath]
  exact (tangentLift_carries a f d).2 i

theorem torusFrame_normals (a : Edge) (f : C(Parameter, Circle)) (d : Parameter) :
    let T := projection (torusFrame a f d)
    T ((Real.sqrt 2)⁻¹ • (e 0 + e 2)) = normalPlusVec (coords a d) ∧
    T ((Real.sqrt 2)⁻¹ • (e 0 - e 2)) = normalMinusVec (coords a d) := by
  intro T
  have h₀ : reprCl (ι Q (T (e 0))) = radial 0 1 (coords a d).1 := torusFrame_axes a f d 0
  have h₂ : reprCl (ι Q (T (e 2))) = radial 2 3 (coords a d).2 := torusFrame_axes a f d 2
  have hp (z w : PlanePoint) :
      reprCl (ι Q (WithLp.toLp 2 ![z 0,z 1,w 0,w 1])) = radial 0 1 z + radial 2 3 w := by
    erw [reprCl_vec, symbol, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, radial, radial]
    exact add_assoc _ _ _
  constructor
  · rw [map_smul, map_add, normalPlusVec]
    congr 1
    apply vector_injective
    apply reprCl_injective
    rw [map_add, map_add, h₀, h₂]
    exact (hp _ _).symm
  · rw [map_smul, map_sub, normalMinusVec]
    congr 1
    apply vector_injective
    apply reprCl_injective
    rw [map_sub, map_sub, h₀, h₂]
    have hr (z : PlanePoint) : radial 2 3 (-z) = -radial 2 3 z := by simp [radial, add_comm]
    have he := hp (coords a d).1 (-(coords a d).2)
    rw [hr, ← sub_eq_add_neg] at he
    exact he.symm

/-- The forward and closing maps transform in opposite coordinate directions. -/
theorem real_covariance (U V : (CliffordAlgebra Q)ˣ) (A J : CliffordAlgebra Q) (q : ZMod 4) :
    (↑V * A * ↑U⁻¹) * (↑U * J ^ q.val * ↑V⁻¹) = -1 ↔ A * J ^ q.val = -1 := by
  have e : (↑V * A * ↑U⁻¹) * (↑U * J ^ q.val * ↑V⁻¹) =
      (V : CliffordAlgebra Q) * (A * J ^ q.val) * ↑V⁻¹ := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (↑U⁻¹ : CliffordAlgebra Q), Units.inv_mul,
      mul_one, mul_assoc (V : CliffordAlgebra Q) A]
  rw [e]
  constructor
  · intro h
    have k := congrArg (fun z : CliffordAlgebra Q ↦ ↑V⁻¹ * z * ↑V) h
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_neg, neg_mul, mul_one] at k
    rwa [mul_assoc _ (↑V⁻¹ : CliffordAlgebra Q), Units.inv_mul, mul_one] at k
  · intro h
    rw [h, mul_neg, mul_one, neg_mul, Units.mul_inv]

theorem real_reversal (A J : CliffordAlgebra Q) (h : J * J = -1) (q : ZMod 4) :
    A * (-J) ^ q.val = -1 ↔ A * J ^ (-q).val = -1 := by
  have hs : reprCl J * reprCl J = -1 := by rw [← map_mul, h, map_neg, map_one]
  have he := closes_reverse 1 1 (reprCl A) (reprCl J) hs q
  rw [closes_iff _ _ _ _ _ (by rw [neg_mul_neg, hs]), closes_iff _ _ _ _ _ hs] at he
  simpa only [← map_neg, ← map_pow, ← map_mul, ← map_one reprCl,
    reprCl_injective.eq_iff] using he

end
end SKEFTHawking.AmbientPin
