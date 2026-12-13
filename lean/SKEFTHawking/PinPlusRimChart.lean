import SKEFTHawking.SingularFaceLocalHomologyVanish
import SKEFTHawking.SingularSurgeryChartsConcrete

/-!
# A boundary chart for the rim of a partial weld

Glue two half-planes along the nonnegative half of their boundary, carrying
an arbitrary tangential factor along unchanged. The resulting space is a
half-plane. Points strictly inside the attached ray become interior points,
while its endpoint and the two free faces remain boundary points.
This is a local topological model, without an ambient collar or smoothing claim.
-/
namespace SKEFTHawking.PinPlusRimChart
open SurgeryFoundation Set
noncomputable section

abbrev Half (T : Type) := T × ℝ × ↥(Set.Ici (0 : ℝ))

variable {T : Type}

/-- x is the signed distance along the face, t the height. -/
def ray (T : Type) : Set (Half T) := {p | 0 ≤ p.2.1 ∧ p.2.2.val = 0}

def relation (T : Type) : Setoid (Half T ⊕ Half T) :=
  adjSetoid (S := ray T) Subtype.val_injective

abbrev Weld (T : Type) := Quotient (relation T)

def u (p : Half T) : ℝ := max (-p.2.1) 0 + p.2.2.val
def v (p : Half T) : ℝ := max p.2.1 0 + p.2.2.val

theorem u_nonneg (p : Half T) : 0 ≤ u p :=
  add_nonneg (le_max_right _ _) p.2.2.property

theorem v_nonneg (p : Half T) : 0 ≤ v p :=
  add_nonneg (le_max_right _ _) p.2.2.property

theorem u_zero (p : Half T) : u p = 0 ↔ p ∈ ray T := by
  have ht : 0 ≤ p.2.2.val := p.2.2.property
  change max (-p.2.1) 0 + p.2.2.val = 0 ↔ 0 ≤ p.2.1 ∧ p.2.2.val = 0
  rcases le_total 0 p.2.1 with h|h <;> simp [max_def] <;> split_ifs <;>
    constructor <;> intro h' <;> first | constructor <;> linarith | linarith

def left (p : Half T) : Half T := (p.1, -u p, ⟨v p,v_nonneg p⟩)
def right (p : Half T) : Half T := (p.1, u p, ⟨v p,v_nonneg p⟩)

theorem agree {p : Half T} (h : p ∈ ray T) : left p = right p := by
  simp [left, right, (u_zero p).mpr h]

theorem respect (a b : Half T ⊕ Half T) (h : relation T a b) :
    Sum.elim left right a = Sum.elim left right b := by
  cases a <;> cases b
  · exact congrArg left h
  · obtain ⟨h,rfl⟩ := h
    exact agree h
  · obtain ⟨h,rfl⟩ := h
    exact (agree h).symm
  · exact congrArg right h

def fold : Weld T → Half T := Quotient.lift (Sum.elim left right) respect

def recover (p : Half T) : Half T :=
  (p.1, p.2.2.val - |p.2.1|, ⟨min |p.2.1| p.2.2.val, show 0 ≤ min |p.2.1| p.2.2.val from le_min (abs_nonneg p.2.1) p.2.2.property⟩)

def L (p : Half T) : Weld T := Quotient.mk (relation T) (.inl p)
def R (p : Half T) : Weld T := Quotient.mk (relation T) (.inr p)

theorem same {p : Half T} (h : u p = 0) : L p = R p :=
  Quotient.sound (s := relation T) (show adjRel (S := ray T) Subtype.val (.inl p) (.inr p)
    from ⟨(u_zero p).mp h,rfl⟩)

def unfoldPoint (p : Half T) : Weld T :=
  if p.2.1 ≤ 0 then L (recover p) else R (recover p)

theorem recover_both (p : Half T) : recover (left p) = p ∧ recover (right p) = p := by
  have hu := u_nonneg p
  have h₁ : v p - u p = p.2.1 := by
    unfold v u
    simp only [max_def]
    split_ifs <;> linarith
  have h₂ : min (u p) (v p) = p.2.2.val := by
    unfold v u
    simp only [max_def,min_def]
    split_ifs <;> linarith
  constructor <;> ext <;> simp [recover,left,right,abs_of_nonneg hu,h₁,h₂]

theorem recover_uv (p : Half T) : u (recover p) = |p.2.1| ∧ v (recover p) = p.2.2.val := by
  simp only [u,v,recover,max_def,min_def]
  constructor <;> split_ifs <;> linarith [abs_nonneg p.2.1,show 0 ≤ p.2.2.val from p.2.2.property]

theorem unfold_fold (q : Weld T) : unfoldPoint (fold q) = q := by
  induction q using Quotient.inductionOn with
  | _ a =>
    cases a with
    | inl p =>
      change unfoldPoint (left p) = L p
      rw [unfoldPoint, if_pos (show (left p).2.1 ≤ 0 from neg_nonpos.mpr (u_nonneg p)), (recover_both p).1]
    | inr p =>
      change unfoldPoint (right p) = R p
      rw [unfoldPoint, (recover_both p).2]
      split
      · exact same (le_antisymm (by assumption) (u_nonneg p))
      · rfl

theorem fold_unfold (p : Half T) : fold (unfoldPoint p) = p := by
  have hfst : (recover p).1 = p.1 := rfl
  rw [unfoldPoint]
  split
  next h =>
    change left (recover p) = p
    ext <;> simp [left,(recover_uv p).1,(recover_uv p).2,abs_of_nonpos h,hfst]
  next h =>
    change right (recover p) = p
    ext <;> simp [right,(recover_uv p).1,(recover_uv p).2,abs_of_nonneg (le_of_not_ge h),hfst]

variable [TopologicalSpace T]

def rimChart : Weld T ≃ₜ Half T where
  toFun := fold
  invFun := unfoldPoint
  left_inv := unfold_fold
  right_inv := fold_unfold
  continuous_toFun := by
    apply continuous_quot_lift
    apply Continuous.sumElim
    · unfold left u v; fun_prop
    · unfold right u v; fun_prop
  continuous_invFun := by
    have hr : Continuous (recover (T := T)) := by unfold recover; fun_prop
    have hl : Continuous (L (T := T)) := continuous_quotient_mk'.comp continuous_inl
    have hh : Continuous (R (T := T)) := continuous_quotient_mk'.comp continuous_inr
    refine Continuous.if_le (hl.comp hr) (hh.comp hr) (by fun_prop) continuous_const ?_
    intro p hp
    exact same (by rw [(recover_uv p).1,hp,abs_zero])

/-- The two free faces and the rim have height zero. The positive part of
the attached ray has positive height. The same test works on either side. -/
theorem height_zero_iff (p : Half T) :
    ((rimChart (L p)).2.2.val = 0 ↔ p.2.1 ≤ 0 ∧ p.2.2.val = 0) ∧
    ((rimChart (R p)).2.2.val = 0 ↔ p.2.1 ≤ 0 ∧ p.2.2.val = 0) := by
  have h : v p = 0 ↔ p.2.1 ≤ 0 ∧ p.2.2.val = 0 := by
    have ht : 0 ≤ p.2.2.val := p.2.2.property
    simp only [v,max_def]
    split_ifs <;> constructor <;> intro h' <;> first | constructor <;> linarith | linarith
  exact ⟨h,h⟩

/-- Control on the entire glued ray, including the transition at its endpoint. -/
theorem attached (p : Half T) (hp : p ∈ ray T) :
    L p = R p ∧ rimChart (L p) = (p.1, 0, ⟨p.2.1,hp.1⟩) := by
  have hz := (u_zero _).mpr hp
  refine ⟨same hz, ?_⟩
  change left p = _
  simp [left,hz,v,max_eq_left hp.1]
  exact Subtype.ext hp.2

open SingularFaceLocalHomologyVanish

/-- Keep the actual boundary coordinate when changing model spaces. -/
def heightEquiv : ↥(Ici (0 : ℝ)) ≃ₜ EuclideanHalfSpace 1 where
  toFun t := ⟨lineEquiv t.val, t.property⟩
  invFun z := ⟨z.val 0, z.property⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    ext i
    fin_cases i
    rfl
  continuous_toFun := (lineEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    change Continuous (fun z : {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0} =>
      (⟨z.val 0, z.property⟩ : ↥(Ici (0 : ℝ))))
    fun_prop

abbrev Tangent := EuclideanSpace ℝ (Fin 3)

/-- Local five-dimensional quotient in the model used by the surgery trace. -/
def traceChart : Weld Tangent ≃ₜ KTModel :=
  rimChart.trans ((Homeomorph.prodAssoc Tangent ℝ ↥(Ici (0 : ℝ))).symm.trans
    ((cylEuclEquiv 1).toHomeomorph.prodCongr heightEquiv))

theorem trace_boundary (p : Half Tangent) :
    ((traceChart (L p)).2.val 0 = 0 ↔ p.2.1 ≤ 0 ∧ p.2.2.val = 0) ∧
    ((traceChart (R p)).2.val 0 = 0 ↔ p.2.1 ≤ 0 ∧ p.2.2.val = 0) :=
  height_zero_iff p

end
end SKEFTHawking.PinPlusRimChart
