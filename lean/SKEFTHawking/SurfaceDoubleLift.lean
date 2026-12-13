import SKEFTHawking.SurfaceStableFrame

/-!
# Surface transitions and their doubled determinant normal action

In the four-dimensional ambient frame, both normal lines transform by the
surface determinant. The ambient lift of a reflection multiplies the
reflecting vector by the ordered normal pair. The same matrix multiplies
the stabilized reflecting vector by the auxiliary direction. The ambient
action is determinant-twisted conjugation and the stabilized action is
ordinary conjugation.

Every linear Euclidean plane isometry has exactly two lift matrices in this
word model. In the right action convention, a word acts by its inverse on
the left and by itself on the right. The calculation concerns individual
transitions in the given frame.
-/
namespace SKEFTHawking.SurfaceDoubleLift

open SurfaceStableFrame SurfacePinReturn SurfaceComparison ADW.FiniteGrassmannCoframe Matrix

noncomputable section

/-- The lift of a surface reflection with unit normal components `a` and `b`. -/
def lift (a b : ℝ) : Mat := (a : ℂ) • detAxis + (b : ℂ) • triple

/-- The ambient lift multiplies the reflecting vector by the two normal axes. -/
theorem ambient (a b : ℝ) :
    lift a b = ((a : ℂ) • gamma 0 + (b : ℂ) • gamma 1) * (gamma 2 * gamma 3) := by
  rw [add_mul, smul_mul_assoc, smul_mul_assoc]
  rfl

/-- The ambient lift also implements the plane reflection stabilized by the determinant. -/
theorem stabilized (a b : ℝ) :
    lift a b = ((a : ℂ) • longitudinal + (b : ℂ) • transverse) * auxiliary := by
  obtain ⟨_, _, _, _, _, h, _, k, _⟩ := model_products
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, h, k]
  rfl

theorem square (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : lift a b * lift a b = -1 := by
  have hc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
  simp only [lift, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    det_sq, triple_sq, det_triple, triple_det, smul_neg]
  calc
    _ = -(((a : ℂ) ^ 2 + (b : ℂ) ^ 2) • (1 : Mat)) := by module
    _ = -1 := by rw [hc, one_smul]

theorem stable_action (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (-lift a b) * longitudinal * lift a b =
      ((b : ℂ) ^ 2 - (a : ℂ) ^ 2) • longitudinal - (2 * (a : ℂ) * b) • transverse ∧
    (-lift a b) * transverse * lift a b =
      -(2 * (a : ℂ) * b) • longitudinal + ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) • transverse ∧
    (-lift a b) * auxiliary * lift a b = -auxiliary := by
  have hc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
  simp only [longitudinal, transverse, auxiliary, lift, neg_mul, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_smul, det_sq, triple_sq, det_triple,
    triple_det, side_det, det_side, triple_side, side_triple, neg_add, smul_neg,
    mul_neg, one_mul, neg_neg]
  refine ⟨by module, by module, ?_⟩
  calc
    _ = -(((a : ℂ) ^ 2 + (b : ℂ) ^ 2) • (Complex.I • side)) := by module
    _ = _ := by rw [hc, one_smul]

theorem normal_commutes (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    detAxis * gamma i = gamma i * detAxis := by
  let N := gamma 2 * gamma 3
  have hj : gamma 1 * triple = N := by rw [triple, ← mul_assoc, axis_sq, one_mul]
  have he : triple * gamma 1 = gamma 1 * triple := (triple_commutes_succ 0).eq
  have hn : N * N = -1 := by
    rw [← hj, mul_assoc, ← mul_assoc triple, he, mul_assoc _ triple, triple_sq,
      mul_neg, mul_one, mul_neg, axis_sq]
  have hN : N * gamma i = -(gamma i * N) := by
    rcases hi with rfl | rfl
    · have h₂ : gamma 2 * N = gamma 3 := by
        unfold N; rw [← mul_assoc, axis_sq, one_mul]
      have h₃ : N * gamma 3 = gamma 2 := by unfold N; rw [mul_assoc, axis_sq, mul_one]
      rw [h₂, ← h₃, ← mul_assoc, hn, neg_mul, one_mul]
    · have h₂ : gamma 2 * N = gamma 3 := by
        unfold N; rw [← mul_assoc, axis_sq, one_mul]
      have h₃ : N * gamma 3 = gamma 2 := by unfold N; rw [mul_assoc, axis_sq, mul_one]
      rw [h₃, ← h₂, mul_assoc, hn, mul_neg, mul_one, neg_neg]
  have hc : gamma 0 * gamma i = -(gamma i * gamma 0) := by
    rcases hi with rfl | rfl
    · exact axisZero_anticommutes 1
    · exact axisZero_anticommutes 2
  change gamma 0 * N * gamma i = gamma i * (gamma 0 * N)
  rw [mul_assoc, hN, mul_neg, ← mul_assoc, hc, neg_mul, neg_neg, mul_assoc]

/-- The ambient odd lift acts by twisted conjugation. Both normal
directions reverse, while its surface block is the given reflection. -/
theorem ambient_action (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    lift a b * gamma 0 * lift a b =
      ((b : ℂ) ^ 2 - (a : ℂ) ^ 2) • gamma 0 - (2 * (a : ℂ) * b) • gamma 1 ∧
    lift a b * gamma 1 * lift a b =
      -(2 * (a : ℂ) * b) • gamma 0 + ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) • gamma 1 ∧
    ∀ i : Fin 4, i = 2 ∨ i = 3 → lift a b * gamma i * lift a b = -gamma i := by
  have e : gamma 0 * gamma 1 = -(gamma 1 * gamma 0) := axisZero_anticommutes 0
  have f : gamma 1 * gamma 0 = -(gamma 0 * gamma 1) := by rw [e, neg_neg]
  have s₀ : gamma 0 * side = gamma 1 := by rw [side, ← mul_assoc, axis_sq, one_mul]
  have s₁ : gamma 1 * side = -gamma 0 := by
    rw [side, ← mul_assoc, f, neg_mul, mul_assoc, axis_sq, mul_one]
  have j₁ : triple * gamma 1 = gamma 1 * triple := (triple_commutes_succ 0).eq
  have k₀ : detAxis * gamma 0 = gamma 0 * detAxis := by
    have d : side * gamma 0 = -gamma 1 := by
      rw [side, mul_assoc, f, mul_neg, ← mul_assoc, axis_sq, one_mul]
    rw [← side_triple, mul_assoc, triple_anticommutes_zero, mul_neg,
      ← mul_assoc, d, neg_mul, neg_neg, ← mul_assoc, s₀]
  have k₁ : detAxis * gamma 1 = -(gamma 1 * detAxis) := by
    have d : side * gamma 1 = gamma 0 := by rw [side, mul_assoc, axis_sq, mul_one]
    rw [← side_triple, mul_assoc, j₁, ← mul_assoc, d, ← mul_assoc, s₁, neg_mul, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · simp only [lift, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, k₀,
      triple_anticommutes_zero, neg_mul, mul_assoc, det_sq, det_triple,
      triple_det, triple_sq, mul_neg, mul_one, s₀]
    module
  · simp only [lift, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, k₁,
      j₁, neg_mul, mul_assoc, det_sq, det_triple, triple_det, triple_sq, mul_neg, mul_one, s₁]
    module
  · intro i hi
    have hj : triple * gamma i = gamma i * triple := by
      rcases hi with rfl | rfl
      · exact (triple_commutes_succ 1).eq
      · exact (triple_commutes_succ 2).eq
    have hl : lift a b * gamma i = gamma i * lift a b := by
      rw [lift, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, hj,
        normal_commutes i hi, mul_smul_comm, mul_smul_comm]
    rw [hl, mul_assoc, square a b h, mul_neg, mul_one]

/-- A plane reflection given by its real unit normal. -/
structure Mirror where
  a : ℝ
  b : ℝ
  unit : a ^ 2 + b ^ 2 = 1

abbrev Plane := Matrix (Fin 2) (Fin 2) ℝ

def mirror (r : Mirror) : Plane :=
  !![r.b ^ 2 - r.a ^ 2, -2 * r.a * r.b; -2 * r.a * r.b, r.a ^ 2 - r.b ^ 2]

theorem mirror_det (r : Mirror) : (mirror r).det = -1 := by
  simp [mirror, det_fin_two]
  linear_combination -(r.a ^ 2 + r.b ^ 2 + 1) * r.unit

/-- The actual surface tangent Clifford vector in this frame. -/
def tangent (v : Fin 2 → ℝ) : Mat := (v 0 : ℂ) • gamma 0 + (v 1 : ℂ) • gamma 1

/-- Its stabilized counterpart. -/
def model (v : Fin 2 → ℝ) : Mat := (v 0 : ℂ) • longitudinal + (v 1 : ℂ) • transverse

theorem mirror_tangent (r : Mirror) (v : Fin 2 → ℝ) :
    lift r.a r.b * tangent v * lift r.a r.b = tangent (mirror r *ᵥ v) := by
  obtain ⟨h₀, h₁, _⟩ := ambient_action r.a r.b r.unit
  rw [tangent, mul_add, mul_smul_comm, mul_smul_comm, add_mul, smul_mul_assoc,
    smul_mul_assoc, h₀, h₁]
  simp [tangent, mirror, mulVec, dotProduct, Fin.sum_univ_two]
  module

theorem mirror_model (r : Mirror) (v : Fin 2 → ℝ) :
    (-lift r.a r.b) * model v * lift r.a r.b = model (mirror r *ᵥ v) := by
  obtain ⟨h₀, h₁, _⟩ := stable_action r.a r.b r.unit
  rw [model, mul_add, mul_smul_comm, mul_smul_comm, add_mul, smul_mul_assoc,
    smul_mul_assoc, h₀, h₁]
  simp [model, mirror, mulVec, dotProduct, Fin.sum_univ_two]
  module

def transition : List Mirror → Plane
  | [] => 1
  | r :: rs => mirror r * transition rs

def stableTransport : List Mirror → Mat → Mat
  | [], X => X
  | r :: rs, X => (-lift r.a r.b) * stableTransport rs X * lift r.a r.b

/-- The odd step changes sign in the ambient Pin representation. -/
def twisted : List Mirror → Mat → Mat
  | [], X => X
  | r :: rs, X => lift r.a r.b * twisted rs X * lift r.a r.b

theorem action (rs : List Mirror) (v : Fin 2 → ℝ) :
    twisted rs (tangent v) = tangent (transition rs *ᵥ v) ∧
    stableTransport rs (model v) = model (transition rs *ᵥ v) := by
  induction rs with
  | nil => simp [twisted, stableTransport, transition]
  | cons r rs ih =>
    rw [twisted, stableTransport, ih.1, ih.2, mirror_model, mirror_tangent, transition, mulVec_mulVec]
    exact ⟨rfl, rfl⟩

/-- Both normal copies and the auxiliary direction transform by the
determinant of the surface transition. -/
theorem action_lines (rs : List Mirror) :
    stableTransport rs auxiliary = ((transition rs).det : ℂ) • auxiliary ∧
    ∀ i : Fin 4, i = 2 ∨ i = 3 → twisted rs (gamma i) = ((transition rs).det : ℂ) • gamma i := by
  induction rs with
  | nil => simp [twisted, stableTransport, transition]
  | cons r rs ih =>
    rw [transition, det_mul, mirror_det]
    constructor
    · rw [stableTransport, ih.1, mul_smul_comm, smul_mul_assoc, (stable_action r.a r.b r.unit).2.2]
      simp
    · intro i hi
      rw [twisted, ih.2 i hi, mul_smul_comm, smul_mul_assoc,
        (ambient_action r.a r.b r.unit).2.2 i hi]
      simp

/-- Reflection normal to the transverse direction in the surface. -/
def seam : Mirror := ⟨0, 1, by norm_num⟩

theorem seam_lift : lift seam.a seam.b = triple := by simp [seam, lift]

theorem seam_return (l : PinPlusSymbol.Deck.Sign) (v : PinPlusSpinorTower.Spinor) :
    PinPlusSymbol.Semicircle.returned l 0 v =
      (l.firstSign : ℂ) • ((-lift seam.a seam.b) *ᵥ v) := by
  rw [seam_lift, returned_zero]

/-- At the meridian endpoint the determinant direction is represented by the
surface area word in the returned frame. -/
theorem seam_area :
    stableTransport [seam] auxiliary = Complex.I • (frameGamma 0 * frameGamma 1) := by
  rw [(action_lines [seam]).1, transition, transition, mul_one, mirror_det, frame_substitution.1]
  simp [auxiliary]

theorem seam_frame (i : Fin 4) :
    twisted [seam] (gamma i) = frameGamma i := by
  rw [twisted, twisted, seam_lift, frameGamma_sign]
  cases i using Fin.cases with
  | zero => rw [triple_anticommutes_zero, neg_mul, mul_assoc, triple_sq]; simp
  | succ j => rw [(triple_commutes_succ j).eq, mul_assoc, triple_sq]; simp

open Submodule
open scoped RealInnerProductSpace
abbrev E := EuclideanSpace ℝ (Fin 2)

private theorem from_normal (u : E) (hu : u ≠ 0) :
    ∃ r : Mirror, ∀ v : E, ((ℝ ∙ u)ᗮ.reflection v).ofLp = mirror r *ᵥ v.ofLp := by
  have hn := norm_ne_zero_iff.mpr hu
  have h : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
    simpa [Fin.sum_univ_two, Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq u
  refine ⟨⟨u 0 / ‖u‖, u 1 / ‖u‖, ?_⟩, ?_⟩
  · rw [div_pow, div_pow, ← add_div, ← h, div_self (pow_ne_zero _ hn)]
  · intro v
    rw [reflection_orthogonal_apply, reflection_singleton_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    funext i
    fin_cases i <;>
      simp [mirror, mulVec, dotProduct, Fin.sum_univ_two, two_smul] <;>
      field_simp <;> rw [h] <;> ring

/-- Cartan–Dieudonné realizes every orthogonal surface transition by at most two
reflections. Zero normals act trivially. -/
theorem covers (g : E ≃ₗᵢ[ℝ] E) :
    ∃ rs : List Mirror, rs.length ≤ 2 ∧
      ∀ v : E, (g v).ofLp = transition rs *ᵥ v.ofLp := by
  obtain ⟨l, hl, rfl⟩ := g.reflections_generate_dim
  have aux (s : List E) : ∃ rs : List Mirror, rs.length ≤ s.length ∧
      ∀ v : E, (((s.map fun u ↦ (ℝ ∙ u)ᗮ.reflection).prod) v).ofLp =
        transition rs *ᵥ v.ofLp := by
    induction s with
    | nil => exact ⟨[], le_rfl, fun v ↦ by simp [transition]⟩
    | cons u s ih =>
      obtain ⟨rs, h, he⟩ := ih
      by_cases hu : u = 0
      · subst u
        refine ⟨rs, by simp; omega, ?_⟩
        have hid : (⊤ : Submodule ℝ E).reflection = 1 := by
          apply LinearIsometryEquiv.ext
          intro v
          exact reflection_mem_subspace_eq_self (mem_top : v ∈ (⊤ : Submodule ℝ E))
        simpa [hid] using he
      obtain ⟨r, hr⟩ := from_normal u hu
      refine ⟨r :: rs, by simpa using h, ?_⟩
      intro v
      rw [List.map_cons, List.prod_cons, transition, ← mulVec_mulVec, ← he]
      exact hr _
  obtain ⟨rs, h, he⟩ := aux l
  exact ⟨rs, h.trans (by simpa [E] using hl), he⟩

/-- Ordered lift in the right action convention. -/
def word : List Mirror → Mat
  | [] => 1
  | r :: rs => word rs * lift r.a r.b

theorem intertwine (rs : List Mirror) (X : Mat) :
    word rs * stableTransport rs X = X * word rs := by
  induction rs with
  | nil => simp [word, stableTransport]
  | cons r rs ih =>
    rw [word, stableTransport, mul_assoc, ← mul_assoc (lift _ _) _ (lift _ _),
      ← mul_assoc (lift _ _) _ (stableTransport _ _), mul_neg, square _ _ r.unit, neg_neg,
      one_mul, ← mul_assoc, ih, mul_assoc]

/-- The inverse lift, in the same right action convention. -/
def undo : List Mirror → Mat
  | [] => 1
  | r :: rs => (-lift r.a r.b) * undo rs

theorem inverse_word (rs : List Mirror) :
    word rs * undo rs = 1 ∧ undo rs * word rs = 1 := by
  induction rs with
  | nil => simp [word, undo]
  | cons r rs ih =>
    rw [word, undo]
    constructor
    · rw [mul_assoc, ← mul_assoc (lift _ _), mul_neg, square _ _ r.unit, neg_neg,
        one_mul, ih.1]
    · rw [← mul_assoc, mul_assoc (-lift _ _) _ (word rs), ih.2, mul_one,
        neg_mul, square _ _ r.unit, neg_neg]

theorem actual_conjugations (rs : List Mirror) (X : Mat) :
    stableTransport rs X = undo rs * X * word rs ∧
    twisted rs X = ((transition rs).det : ℂ) • (undo rs * X * word rs) := by
  have he : stableTransport rs X = undo rs * X * word rs := by
    rw [mul_assoc, ← intertwine, ← mul_assoc, (inverse_word rs).2, one_mul]
  refine ⟨he, ?_⟩
  rw [← he]
  clear he
  induction rs with
  | nil => simp [twisted, stableTransport, transition]
  | cons r rs ih =>
    rw [twisted, stableTransport, ih, transition, det_mul, mirror_det, mul_smul_comm, smul_mul_assoc]
    simp

theorem normal_form (rs : List Mirror) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ((transition rs).det = 1 ∧ word rs = (a : ℂ) • (1 : Mat) + (b : ℂ) • side ∨
       (transition rs).det = -1 ∧ word rs = (a : ℂ) • detAxis + (b : ℂ) • triple) := by
  induction rs with
  | nil => exact ⟨1, 0, by norm_num, Or.inl (by simp [transition, word])⟩
  | cons r rs ih =>
    obtain ⟨a, b, h, ⟨hd, hw⟩|⟨hd, hw⟩⟩ := ih
    · refine ⟨a * r.a + b * r.b, a * r.b - b * r.a, ?_, Or.inr ⟨?_, ?_⟩⟩
      · linear_combination (r.a ^ 2 + r.b ^ 2) * h + r.unit
      · simp [transition, det_mul, mirror_det, hd]
      · simp only [word, hw, lift, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          one_mul, side_det, side_triple, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_sub]
        module
    · refine ⟨-(a * r.a + b * r.b), b * r.a - a * r.b, ?_, Or.inl ⟨?_, ?_⟩⟩
      · linear_combination (r.a ^ 2 + r.b ^ 2) * h + r.unit
      · simp [transition, det_mul, mirror_det, hd]
      · simp only [word, hw, lift, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          det_sq, triple_sq, det_triple, triple_det, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_sub, Complex.ofReal_neg]
        module

/-- No continuous phase ambiguity in the lift of an identity transition. -/
theorem kernel (rs : List Mirror) (h : transition rs = 1) : word rs = 1 ∨ word rs = -1 := by
  obtain ⟨a, b, hu, ⟨_, hw⟩|⟨hd, _⟩⟩ := normal_form rs
  · have hfixed : stableTransport rs longitudinal = longitudinal := by
      simpa [h, model] using (action rs ![1, 0]).2
    have he := intertwine rs longitudinal
    rw [hfixed, hw, longitudinal] at he
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      side_triple, triple_side] at he
    have hb : b = 0 := by
      have hb' : ((2 : ℂ) * b * Complex.I) • detAxis = 0 := by
        linear_combination (norm := module) he
      have hzero := (axes_independent 0 _ (by rw [zero_smul, zero_add]; exact hb')).2
      simpa using hzero
    rw [hb] at hu hw
    have ha : a = 1 ∨ a = -1 := by
      apply eq_or_eq_neg_of_sq_eq_sq
      nlinarith
    rcases ha with rfl | rfl <;> simp [hw]
  · norm_num [h] at hd

theorem append (rs ss : List Mirror) :
    transition (rs ++ ss) = transition rs * transition ss ∧
    word (rs ++ ss) = word ss * word rs := by
  induction rs with
  | nil => simp [transition, word]
  | cons r rs ih => simp [transition, word, ih.1, ih.2, mul_assoc]

theorem involutive (r : Mirror) : mirror r * mirror r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mirror, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination (r.a ^ 2 + r.b ^ 2 + 1) * r.unit

theorem cancellation (rs : List Mirror) :
    transition rs * transition rs.reverse = 1 := by
  induction rs with
  | nil => simp [transition]
  | cons r rs ih =>
    rw [transition, List.reverse_cons, (append _ _).1, ← mul_assoc,
      mul_assoc (mirror r) (transition rs), ih, mul_one, transition, transition, mul_one,
      involutive]

theorem ambiguity (rs ss : List Mirror) (h : transition rs = transition ss) :
    word rs = word ss ∨ word rs = -word ss := by
  have hc := kernel (rs ++ ss.reverse) (by rw [(append _ _).1, h, cancellation])
  have hd := kernel (ss.reverse ++ ss) (by
    rw [(append _ _).1]
    simpa using cancellation ss.reverse)
  rw [(append _ _).2] at hc hd
  have he : (word ss * word ss.reverse) * word rs = word ss * (word ss.reverse * word rs) :=
    mul_assoc _ _ _
  rcases hc with h₁ | h₁ <;> rcases hd with h₂ | h₂ <;>
    simp [h₁, h₂] at he
  · exact Or.inl he
  · exact Or.inr (neg_eq_iff_eq_neg.mp he)
  · exact Or.inr he
  · exact Or.inl he

theorem both (rs : List Mirror) :
    ∃ ss, transition ss = transition rs ∧ word ss = -word rs := by
  refine ⟨seam :: seam :: rs, ?_, ?_⟩
  · rw [transition, transition, ← mul_assoc, involutive, one_mul]
  · rw [word, word, mul_assoc, square _ _ seam.unit, mul_neg, mul_one]

theorem word_ne_neg (rs : List Mirror) : word rs ≠ -word rs := by
  intro h
  have hz : word rs = 0 := by
    have e : (2 : ℂ) • word rs = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  have hk := kernel (rs ++ rs.reverse) (by rw [(append _ _).1, cancellation])
  simp [(append _ _).2, hz] at hk

/-- The set of lift words over the given transition has exactly two values. -/
theorem fiber (rs : List Mirror) :
    {M : Mat | ∃ ss, transition ss = transition rs ∧ word ss = M} = {word rs, -word rs} := by
  ext M
  constructor
  · rintro ⟨ss, h, rfl⟩
    exact ambiguity ss rs h
  · rintro (rfl | h)
    · exact ⟨rs, rfl, rfl⟩
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      exact both rs

/-- Every linear Euclidean plane isometry has two distinct matrix lifts in this
word model. The same lift represents the ambient and stabilized transitions. -/
theorem two_lifts (g : E ≃ₗᵢ[ℝ] E) :
    ∃ rs : List Mirror, rs.length ≤ 2 ∧
      (∀ v : E, (g v).ofLp = transition rs *ᵥ v.ofLp) ∧
      word rs ≠ -word rs ∧
      {M : Mat | ∃ ss, transition ss = transition rs ∧ word ss = M} =
        {word rs, -word rs} ∧
      (∀ v : E, twisted rs (tangent v.ofLp) = tangent (g v).ofLp ∧
        stableTransport rs (model v.ofLp) = model (g v).ofLp) ∧
      stableTransport rs auxiliary = ((transition rs).det : ℂ) • auxiliary ∧
      ∀ i : Fin 4, i = 2 ∨ i = 3 → twisted rs (gamma i) = ((transition rs).det : ℂ) • gamma i := by
  obtain ⟨rs, hl, hg⟩ := covers g
  refine ⟨rs, hl, hg, word_ne_neg rs, fiber rs, ?_, action_lines rs⟩
  intro v
  rw [hg]
  exact action rs _

/-- At the embedded meridian these two choices are precisely the signed
transverse triples. -/
theorem seam_fiber :
    {M : Mat | ∃ rs, transition rs = mirror seam ∧ word rs = M} = {triple, -triple} := by
  simpa [word, transition, seam_lift] using fiber [seam]

end

end SKEFTHawking.SurfaceDoubleLift
