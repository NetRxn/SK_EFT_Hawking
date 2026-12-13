import SKEFTHawking.AmbientOrthogonalLift
import Mathlib.Topology.Covering.Quotient

/-!
# The real positive-square double covering of O(4)

Use the real module topology on the algebra and the topology of pointwise
convergence on orthogonal transformations. Reversion exchanges the right
frame convention with the left twisted adjoint. The bounded reflection
factorization gives compactness, and the discrete two-element kernel gives
a covering map. This is a statement about the ambient groups. No tangent
bundle reduction or bordism descent is supplied here.
-/

namespace SKEFTHawking.AmbientPin
open CliffordAlgebra Topology
noncomputable section

scoped instance clSpace : TopologicalSpace (CliffordAlgebra Q) :=
  moduleTopology ℝ (CliffordAlgebra Q)

scoped instance clMT : IsModuleTopology ℝ (CliffordAlgebra Q) := ⟨rfl⟩

scoped instance clFinite : Module.Finite ℝ (CliffordAlgebra Q) :=
  Module.finite_of_finrank_pos (by rw [real_dimension]; decide)

scoped instance clT2 : T2Space (CliffordAlgebra Q) := by
  have hc : Continuous reprCl := IsModuleTopology.continuous_of_linearMap reprCl.toLinearMap
  constructor
  intro x y h
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation (reprCl_injective.ne h)
  exact ⟨_,_,hu.preimage hc,hv.preimage hc,hx,hy,hd.preimage reprCl⟩

scoped instance clRing : IsTopologicalRing (CliffordAlgebra Q) :=
  IsModuleTopology.isTopologicalRing ℝ _
scoped instance oTop : TopologicalSpace Orth :=
  TopologicalSpace.induced (fun T : Orth ↦ (T : E → E)) inferInstance

scoped instance oT2 : T2Space Orth :=
  (show IsEmbedding (fun T : Orth ↦ (T : E → E)) from
    ⟨⟨rfl⟩, fun _ _ h ↦ LinearIsometryEquiv.ext (congrFun h)⟩).t2Space

abbrev Pos := ↥positiveWords

scoped instance posGroup : Group Pos where
  inv x := ⟨reverse x.val, reverse_mem x.property⟩
  inv_mul_cancel x := Subtype.ext (reverse_inverse x.property).2

private theorem continuous_reversion : Continuous (reverse (Q := Q)) :=
  IsModuleTopology.continuous_of_linearMap _

scoped instance posTop : IsTopologicalGroup Pos where
  continuous_inv := (continuous_reversion.comp continuous_subtype_val).subtype_mk _
  continuous_mul := continuous_mul

def project (x : Pos) : Orth :=
  (acts_with_orientation (reverse_mem x.property)).choose

theorem project_spec (x : Pos) : Acts (reverse x.val) (project x) :=
  (acts_with_orientation (reverse_mem x.property)).choose_spec.1

/-- The left twisted adjoint, as a group homomorphism. -/
def projection : Pos →* Orth where
  toFun := project
  map_one' := (project_spec 1).unique (by
    change Acts (reverse (1 : CliffordAlgebra Q)) 1
    rw [reverse.map_one]
    exact acts_one)
  map_mul' x y := (project_spec (x * y)).unique (by
    change Acts (reverse (x.val * y.val)) _
    rw [reverse.map_mul]
    exact (project_spec x).mul (project_spec y))

theorem projection_action (x : Pos) (v : E) :
    ι Q (projection x v) = involute x.val * ι Q v * reverse x.val := by
  have h := project_spec x v
  rw [star_def, reverse_involute, reverse_reverse] at h
  exact h.symm

theorem onto : Function.Surjective projection := by
  intro T
  obtain ⟨x,hx,h⟩ := lift_exists T
  let y : Pos := ⟨reverse x, reverse_mem hx⟩
  refine ⟨y, (project_spec y).unique ?_⟩
  change Acts (reverse (reverse x)) T
  rwa [reverse_reverse]

theorem projection_cont : Continuous projection := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro v
  obtain ⟨g,hg⟩ := (ι Q).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr vector_injective)
  have h (x : Pos) : projection x v = g (star (reverse x.val) * ι Q v * reverse x.val) := by
    rw [project_spec x]
    exact (LinearMap.congr_fun hg (project x v)).symm
  have hr : Continuous (fun x : Pos ↦ reverse x.val) :=
    continuous_reversion.comp continuous_subtype_val
  have hs : Continuous (fun x : Pos ↦ star (reverse x.val)) :=
    continuous_reversion.comp
      ((involute (Q := Q)).toLinearMap.continuous_of_finiteDimensional.comp hr)
  exact (g.continuous_of_finiteDimensional.comp
    ((hs.mul continuous_const).mul hr)).congr fun x ↦ (h x).symm

open scoped Pointwise
open Metric Submodule

theorem short_compact (n : ℕ) : IsCompact (short n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih =>
    exact ih.mul (((isCompact_sphere (0 : E) 1).image
      (ι Q).continuous_of_finiteDimensional).insert 1)

theorem positive_compact : IsCompact (positiveWords : Set (CliffordAlgebra Q)) := by
  let A := short (Module.finrank ℝ E)
  have he : (positiveWords : Set (CliffordAlgebra Q)) = A ∪ (fun x ↦ -x) '' A := by
    ext x
    constructor
    · intro hx
      obtain ⟨T,h,_⟩ := acts_with_orientation hx
      obtain ⟨y,hy,k⟩ := bounded_lift T
      rcases h.sign k hx (short_positive hy) with rfl | rfl
      · exact .inl hy
      · exact .inr ⟨y,hy,rfl⟩
    rintro (h|⟨y,hy,rfl⟩)
    · exact short_positive h
    · exact neg_mem (short_positive hy)
  rw [he]
  exact (short_compact _).union ((short_compact _).image continuous_neg)

theorem projection_sign (x y : Pos) : projection x = projection y ↔
    x.val = y.val ∨ x.val = -y.val := by
  constructor
  · intro h
    have hx : Acts (reverse x.val) (projection y) := h ▸ (show Acts _ (projection x) from project_spec x)
    have he := hx.sign (project_spec y) (reverse_mem x.property) (reverse_mem y.property)
    rcases he with h|h
    · left
      simpa only [reverse_reverse] using congrArg reverse h
    · right
      simpa only [map_neg,reverse_reverse] using congrArg reverse h
  rintro (h|h)
  · exact congrArg projection (Subtype.ext h)
  · apply (project_spec x).unique
    rw [h, map_neg]
    exact (project_spec y).neg

/-- Every fiber of the projection consists of exactly two distinct elements. -/
theorem two_sheets (T : Orth) :
    ∃ x y : Pos, x ≠ y ∧ ∀ z, projection z = T ↔ z = x ∨ z = y := by
  obtain ⟨x, rfl⟩ := onto T
  let y : Pos := ⟨-x.val, neg_mem x.property⟩
  refine ⟨x, y, ?_, fun z ↦ ?_⟩
  · intro he
    have h : x.val = -x.val := congrArg Subtype.val he
    have hn := congrArg (fun w ↦ w * reverse x.val) h
    rw [neg_mul, (reverse_inverse x.property).1] at hn
    have hc := congrArg (fun w ↦ reprCl w 0 0) hn
    norm_num at hc
  · rw [projection_sign, Subtype.ext_iff, Subtype.ext_iff]

/-- The positive unit words cover the full orthogonal group in dimension four. -/
theorem cover : IsCoveringMap projection := by
  letI : CompactSpace Pos := isCompact_iff_compactSpace.mp positive_compact
  have hq : IsQuotientMap projection :=
    projection_cont.isClosedMap.isQuotientMap projection_cont onto
  apply (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom ?_).isCoveringMap
  let m : Pos := ⟨-1,neg_one_mem⟩
  apply Set.Finite.isDiscrete
  apply (Set.finite_singleton (1 : Pos) |>.insert m).subset
  intro x hx
  have he : projection x = projection 1 := by
    rw [map_one]
    exact hx
  rcases (projection_sign x 1).mp he with h|h
  · exact Or.inr (Subtype.ext h)
  · exact Or.inl (Subtype.ext h)

end
end SKEFTHawking.AmbientPin
