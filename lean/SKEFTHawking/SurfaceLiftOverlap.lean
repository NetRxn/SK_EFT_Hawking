import SKEFTHawking.SurfaceDoubleLift
import SKEFTHawking.ADW.SimplicialCharge

/-!
# Normalized lifts of surface frames and their overlap signs

The bilinear pairing and the action on all four ambient generators determine
a lift up to sign. The normal product gives a counterexample if only the
stabilized action is specified. For plane transitions T, U and TU, the
corresponding lifts A, B and C obey BA = ε C. The sign is locally constant
for continuous lifts and satisfies the four-chart cocycle identity.

These are constraints on supplied transition data. They do not construct
a global lift or a quadratic enhancement on a characteristic surface.
-/

namespace SKEFTHawking.SurfaceDoubleLift
open SurfaceStableFrame SurfacePinReturn SurfaceComparison ADW.FiniteGrassmannCoframe
open ADW.SimplicialSelection Matrix
noncomputable section

theorem lift_norm (r : Mirror) : lift r.a r.b * sharp (lift r.a r.b) = 1 := by
  have e : gamma 0 * gamma 1 = -(gamma 1 * gamma 0) := axisZero_anticommutes 0
  have hc : (r.a:ℂ)^2+(r.b:ℂ)^2=1 := by exact_mod_cast r.unit
  let V := (r.a:ℂ) • gamma 0 + (r.b:ℂ) • gamma 1
  have hV : V * V = 1 := by
    simp only [V, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, axis_sq, e]
    calc
      _ = (((r.a:ℂ)^2+(r.b:ℂ)^2) • (1:Mat)) := by module
      _ = _ := by rw [hc, one_smul]
  rw [ambient, sharp_mul, sharp_mul, sharp_gamma, sharp_gamma, sharp_add,
      sharp_smul, sharp_smul, sharp_gamma, sharp_gamma]
  change V * (gamma 2 * gamma 3) * (gamma 3 * gamma 2 * V) = 1
  rw [mul_assoc, ← mul_assoc (gamma 2 * gamma 3), mul_assoc (gamma 2),
    ← mul_assoc (gamma 3), axis_sq, one_mul, axis_sq, one_mul, hV]

theorem word_norm (rs : List Mirror) : word rs * sharp (word rs) = 1 := by
  induction rs with
  | nil => simp [word, sharp_one]
  | cons r rs ih =>
    rw [word, sharp_mul, mul_assoc, ← mul_assoc (lift _ _), lift_norm, one_mul, ih]

theorem sharp_word (rs : List Mirror) : sharp (word rs) = undo rs := by
  calc
    _ = undo rs * (word rs * sharp (word rs)) := by rw [← mul_assoc, (inverse_word rs).2, one_mul]
    _ = _ := by rw [word_norm, mul_one]

/-- The determinant-twisted ambient intertwiner is unique up to the two
signs even among arbitrary matrices preserving the symplectic pairing.
Membership in the word construction is not a premise. -/
theorem ambient_rigidity (rs : List Mirror) (A : Mat) (hn : A * sharp A = 1)
    (h : ∀ i, ((transition rs).det : ℂ) • (sharp A * gamma i * A) = twisted rs (gamma i)) :
    A = word rs ∨ A = -word rs := by
  have hd : (transition rs).det ≠ 0 := by
    intro hz
    have hf := congrArg Matrix.det (cancellation rs)
    simp [det_mul, hz] at hf
  have hc (i : Fin 4) : Commute (A * undo rs) (gamma i) := by
    have he : sharp A * gamma i * A = undo rs * gamma i * word rs :=
      smul_right_injective Mat (Complex.ofReal_ne_zero.mpr hd)
        ((h i).trans (actual_conjugations rs (gamma i)).2)
    have hh := congrArg (fun m ↦ A * m * undo rs) he
    simp only [← mul_assoc, hn, one_mul] at hh
    rw [mul_assoc (A * undo rs * gamma i), (inverse_word rs).1, mul_one, mul_assoc (gamma i)] at hh
    exact hh.symm
  obtain ⟨c,he⟩ := gamma_central _ hc
  have ha : A = c • word rs := by
    have hq := congrArg (fun m ↦ m * word rs) he
    simpa only [mul_assoc, (inverse_word rs).2, mul_one, smul_mul_assoc, one_mul] using hq
  have hsq : c^2 = 1 := by
    rw [ha, sharp_smul, smul_mul_assoc, mul_smul_comm, word_norm, smul_smul] at hn
    have hh := congrArg (fun m : Mat ↦ m 0 0) hn
    simpa [pow_two] using hh
  have hc' : c = 1 ∨ c = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    simpa using hsq
  rcases hc' with h|h
  · left; simpa [h] using ha
  · right; simpa [h] using ha

/-- Every normalized ambient lift of the actual endpoint frame is a signed
triple. Its ordinary conjugation induces the stabilized surface action. -/
theorem seam_rigidity (A : Mat) (hn : A * sharp A = 1)
    (h : ∀ i, -(sharp A * gamma i * A) = frameGamma i) :
    (A = triple ∨ A = -triple) ∧
    sharp A * longitudinal * A = longitudinal ∧
    sharp A * transverse * A = -transverse ∧
    sharp A * auxiliary * A = -auxiliary := by
  have hu : A = word [seam] ∨ A = -word [seam] := by
    apply ambient_rigidity _ _ hn
    intro i
    rw [transition, transition, mul_one, mirror_det, Complex.ofReal_neg,
      Complex.ofReal_one, neg_smul, one_smul, h, seam_frame]
  have he (X : Mat) : sharp A * X * A = stableTransport [seam] X := by
    rw [(actual_conjugations [seam] X).1, ← sharp_word]
    rcases hu with rfl|rfl
    · rfl
    · rw [show -word [seam] = (-1:ℂ) • word [seam] by simp, sharp_smul]
      simp
  refine ⟨by simpa [word,seam_lift] using hu, ?_⟩
  rw [he, he, he, stableTransport, stableTransport, stableTransport, stableTransport, stableTransport, stableTransport]
  simpa [seam] using stable_action seam.a seam.b seam.unit

/-- Stable action alone would permit an extra normal rotation. -/
theorem normal_control :
    let N := gamma 2 * gamma 3
    N * sharp N = 1 ∧ N ≠ 1 ∧ N ≠ -1 ∧
    sharp N * longitudinal * N = longitudinal ∧
    sharp N * transverse * N = transverse ∧
    sharp N * auxiliary * N = auxiliary ∧
    ∀ i : Fin 4, i = 2 ∨ i = 3 → sharp N * gamma i * N = -gamma i := by
  let N := gamma 2 * gamma 3
  have hj : gamma 1 * triple = N := by rw [triple, ← mul_assoc, axis_sq, one_mul]
  have he : triple * gamma 1 = gamma 1 * triple := (triple_commutes_succ 0).eq
  have hn : N * N = -1 := by
    rw [← hj, mul_assoc, ← mul_assoc triple, he, mul_assoc _ triple, triple_sq,
      mul_neg, mul_one, mul_neg, axis_sq]
  have hnorm : N * sharp N = 1 := by
    rw [show N = gamma 2 * gamma 3 from rfl, sharp_mul, sharp_gamma, sharp_gamma,
      mul_assoc, ← mul_assoc (gamma 3), axis_sq, one_mul, axis_sq]
  have hs : sharp N = -N := by
    calc
      _ = (-N * N) * sharp N := by rw [neg_mul, hn, neg_neg, one_mul]
      _ = _ := by rw [mul_assoc, hnorm, mul_one]
  have hne : (1 : Mat) ≠ -1 := by
    intro h
    have hh := congrArg (fun X : Mat ↦ X 0 0) h
    norm_num at hh
  have ht : Commute triple N := (triple_commutes_succ 1).mul_right (triple_commutes_succ 2)
  have hd : Commute detAxis N :=
    (show Commute detAxis (gamma 2) from normal_commutes _ (Or.inl rfl)).mul_right
      (show Commute detAxis (gamma 3) from normal_commutes _ (Or.inr rfl))
  have hc : Commute side N := by rw [← triple_det]; exact ht.mul_left hd
  have fix (X : Mat) (c : ℂ) (h : Commute X N) : sharp N * (c • X) * N = c • X := by
    rw [hs, mul_smul_comm, smul_mul_assoc, mul_assoc, h.eq, ← mul_assoc,
      neg_mul, hn, neg_neg, one_mul]
  refine ⟨hnorm, fun (h : N = 1) ↦ hne (by simpa [h] using hn), fun (h : N = -1) ↦ hne (by simpa [h] using hn),
    fix _ _ ht, fix _ _ hd, fix _ _ hc, ?_⟩
  intro i hi
  have h₂ : gamma 2 * N = gamma 3 := by unfold N; rw [← mul_assoc, axis_sq, one_mul]
  have h₃ : N * gamma 3 = gamma 2 := by unfold N; rw [mul_assoc, axis_sq, mul_one]
  rcases hi with rfl | rfl
  · change sharp N * gamma 2 * N = _
    rw [hs, mul_assoc, h₂, neg_mul, h₃]
  · change sharp N * gamma 3 * N = _
    rw [hs, neg_mul, h₃, neg_mul, h₂]

/-- A normalized ambient lift with a witness for the plane action. The matrix
itself need not be presented as a word. See `from_ambient` for word-free inputs. -/
def Over (T : Plane) (A : Mat) : Prop :=
  ∃ rs, transition rs = T ∧ A * sharp A = 1 ∧
    ∀ i, (T.det : ℂ) • (sharp A * gamma i * A) = twisted rs (gamma i)

theorem Over.word_rep {T : Plane} {A : Mat} (h : Over T A) :
    ∃ rs, transition rs = T ∧ word rs = A := by
  obtain ⟨rs,rfl,hn,ha⟩ := h
  rcases ambient_rigidity rs A hn ha with e|e
  · exact ⟨rs,rfl,e.symm⟩
  · obtain ⟨ss,hs,hw⟩ := both rs
    exact ⟨ss,hs,hw.trans e.symm⟩

theorem Over.stable {T : Plane} {A : Mat} (h : Over T A) :
    (∀ v, sharp A * model v * A = model (T *ᵥ v)) ∧
    sharp A * auxiliary * A = (T.det : ℂ) • auxiliary := by
  obtain ⟨rs,rfl,rfl⟩ := h.word_rep
  rw [sharp_word]
  exact ⟨fun v ↦ (actual_conjugations rs _).1.symm.trans (action rs v).2,
    (actual_conjugations rs _).1.symm.trans (action_lines rs).1⟩

/-- Scalar comparing composition through the middle chart with the direct lift. -/
def defect (A B C : Mat) : ℂ := (B * A * sharp C) 0 0

theorem triangle {T U : Plane} {A B C : Mat}
    (ha : Over T A) (hb : Over U B) (hc : Over (T * U) C) :
    (defect A B C = 1 ∨ defect A B C = -1) ∧ B * A = defect A B C • C := by
  obtain ⟨rs,rfl,rfl⟩ := ha.word_rep
  obtain ⟨ss,rfl,rfl⟩ := hb.word_rep
  obtain ⟨ts,ht,rfl⟩ := hc.word_rep
  have h := ambiguity (rs ++ ss) ts ((append rs ss).1.trans ht.symm)
  rw [(append _ _).2] at h
  unfold defect
  rcases h with e|e <;> simp [e, neg_mul, word_norm]

theorem Over.cancel {T : Plane} {A : Mat} (h : Over T A) {c d : ℂ}
    (he : c • A = d • A) : c = d := by
  obtain ⟨_,_,hn,_⟩ := h
  have eq := congrArg (fun M : Mat ↦ (M * sharp A) 0 0) he
  simpa [smul_mul_assoc,hn] using eq

/-- On four charts the two compositions have identical total sign. -/
theorem quadruple {T U V : Plane} {A B C D E F : Mat}
    (ha : Over T A) (hb : Over U B) (hc : Over V C)
    (hd : Over (T * U) D) (he : Over (U * V) E) (hf : Over ((T * U) * V) F) :
    defect A B D * defect D C F = defect B C E * defect A E F := by
  apply hf.cancel
  have eq := mul_assoc C B A
  rw [(triangle hb hc he).2, (triangle ha hb hd).2, smul_mul_assoc, mul_smul_comm,
    (triangle ha he (by rw [← mul_assoc]; exact hf)).2, (triangle hd hc hf).2,
    smul_smul, smul_smul] at eq
  exact eq.symm

theorem adjusted {T U : Plane} {A B C : Mat}
    (ha : Over T A) (hb : Over U B) (hc : Over (T * U) C) (a b c : ℂ) :
    (b • B) * (a • A) = c • C ↔ b * a * defect A B C = c := by
  rw [smul_mul_assoc, mul_smul_comm, (triangle ha hb hc).2, smul_smul, smul_smul]
  exact ⟨hc.cancel, fun h ↦ by rw [h]⟩

/-- Continuity of lifts on a triple overlap suffices. The witnesses by
reflection words may vary discontinuously. -/
theorem locally_constant {X : Type*} [TopologicalSpace X] {T U : X → Plane} {A B C : X → Mat}
    (ca : Continuous A) (cb : Continuous B) (cc : Continuous C)
    (ha : ∀ x, Over (T x) (A x)) (hb : ∀ x, Over (U x) (B x))
    (hc : ∀ x, Over (T x * U x) (C x)) :
    IsLocallyConstant (fun x ↦ defect (A x) (B x) (C x)) := by
  let f := fun x ↦ defect (A x) (B x) (C x)
  have cf : Continuous f := by
    have cs : Continuous (fun x ↦ sharp (C x)) :=
      (continuous_const.mul cc.matrix_transpose).mul continuous_const
    exact ((cb.mul ca).mul cs).matrix_elem 0 0
  have hs (x : X) : f x = 1 ∨ f x = -1 := (triangle (ha x) (hb x) (hc x)).1
  apply (IsLocallyConstant.iff_eventually_eq f).2
  intro x
  have hx : x ∈ {y | f y = -f x}ᶜ := by
    change f x ≠ -f x
    rcases hs x with h|h <;> rw [h] <;> norm_num
  filter_upwards [(isClosed_eq cf continuous_const).isOpen_compl.eventually_mem hx] with y hy
  change f y ≠ -f x at hy
  rcases hs x with h|h <;> rcases hs y with k|k <;> rw [h,k] <;>
    first | rfl | exact (hy (by rw [h,k] <;> simp)).elim

theorem over_word (rs : List Mirror) : Over (transition rs) (word rs) := by
  refine ⟨rs,rfl,word_norm rs,fun i ↦ ?_⟩
  rw [sharp_word, (actual_conjugations rs _).2]

/-- A choice of lift that preserves the identity fails to preserve the square
of any plane reflection. This does not rule out lifts on a given cover. -/
theorem nonsplit (r : Mirror) (s : Plane → Mat) (hid : s 1 = 1)
    (ha : Over (mirror r) (s (mirror r))) :
    s (mirror r) * s (mirror r) ≠ s (mirror r * mirror r) := by
  obtain ⟨rs,ht,h⟩ := ha.word_rep
  have e := ambiguity rs [r] (by simpa [transition] using ht)
  have hs : s (mirror r) * s (mirror r) = -1 := by
    rw [← h]
    rcases e with e|e <;> simp [e,word,square _ _ r.unit]
  rw [involutive, hid, hs]
  intro he
  have hh := congrArg (fun X : Mat ↦ X 0 0) he
  norm_num at hh

/-- The input uses only the actual linear isometry, its matrix, and the
four-dimensional ambient action. No reflection factorization is supplied. -/
theorem from_ambient (g : E ≃ₗᵢ[ℝ] E) (T : Plane) (A : Mat)
    (hg : ∀ v : E, (g v).ofLp = T *ᵥ v.ofLp) (hn : A * sharp A = 1)
    (ht : ∀ v, (T.det : ℂ) • (sharp A * tangent v * A) = tangent (T *ᵥ v))
    (hl : ∀ i : Fin 4, i = 2 ∨ i = 3 →
      (T.det : ℂ) • (sharp A * gamma i * A) = (T.det : ℂ) • gamma i) :
    Over T A := by
  obtain ⟨rs,_,hr⟩ := covers g
  have he : transition rs = T := by
    apply Matrix.mulVec_injective
    funext v
    exact (hr (WithLp.toLp 2 v)).symm.trans (hg _)
  refine ⟨rs,he,hn,fun i ↦ ?_⟩
  have h (v : Fin 2 → ℝ) :
      (T.det : ℂ) • (sharp A * tangent v * A) = twisted rs (tangent v) := by
    rw [ht, (action rs v).1, he]
  have hh (j : Fin 4) (hj : j = 2 ∨ j = 3) :
      (T.det : ℂ) • (sharp A * gamma j * A) = twisted rs (gamma j) := by
    rw [hl j hj, (action_lines rs).2 j hj, he]
  fin_cases i
  · simpa [tangent] using h ![1,0]
  · simpa [tangent] using h ![0,1]
  · exact hh _ (Or.inl rfl)
  · exact hh _ (Or.inr rfl)


theorem Over.signed {T : Plane} {A : Mat} (ha : Over T A)
    {s : ℂ} (hs : s = 1 ∨ s = -1) : Over T (s • A) := by
  rcases hs with rfl|rfl
  · simpa using ha
  · obtain ⟨rs,ht,rfl⟩ := ha.word_rep
    obtain ⟨ss,he,hw⟩ := both rs
    simpa [he,ht,hw] using over_word ss

section Cover
variable {X ι : Type*} [TopologicalSpace X]

/-- Continuous lifts on the pairwise intersections of the given sets. -/
def Family (U : ι → Set X) (T : ι → ι → X → Plane) (A : ι → ι → X → Mat) : Prop :=
  ∀ i j, Continuous (fun x : ↥(U i ∩ U j) ↦ A i j x) ∧
    ∀ x ∈ U i, x ∈ U j → Over (T i j x) (A i j x)

/-- Exact composition in the right action convention. -/
def Composes (U : ι → Set X) (A : ι → ι → X → Mat) : Prop :=
  ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → A j k x * A i j x = A i k x

/-- One locally constant sign function on each pairwise overlap must serve every incident triple. -/
def Corrections (U : ι → Set X) (A : ι → ι → X → Mat) (s : ι → ι → X → ℂ) : Prop :=
  (∀ i j, IsLocallyConstant (fun x : ↥(U i ∩ U j) ↦ s i j x) ∧
    ∀ x ∈ U i, x ∈ U j → s i j x = 1 ∨ s i j x = -1) ∧
  ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    s j k x * s i j x * defect (A i j x) (A j k x) (A i k x) = s i k x

/-- For a given continuous family of normalized ambient lifts on the
overlaps, a coherent family exists exactly when one system of locally
constant sign corrections solves all the triple equations at once.
No assumption on connectedness of intersections is needed. -/
theorem gluing_iff {U : ι → Set X} {T : ι → ι → X → Plane} {A : ι → ι → X → Mat}
    (ht : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → T i j x * T j k x = T i k x)
    (ha : Family U T A) :
    (∃ B, Family U T B ∧ Composes U B) ↔ ∃ s, Corrections U A s := by
  have htri (i j k : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :=
    adjusted ((ha i j).2 x hi hj) ((ha j k).2 x hj hk)
      (C := A i k x) (by rw [ht i j k x hi hj hk]; exact (ha i k).2 x hi hk)
  constructor
  · rintro ⟨B,hb,hcomp⟩
    let s := fun i j x ↦ defect (B i j x) 1 (A i j x)
    have ho : Over 1 1 := over_word []
    have he (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
        (s i j x = 1 ∨ s i j x = -1) ∧ B i j x = s i j x • A i j x := by
      simpa only [s, one_mul] using triangle ((hb i j).2 x hi hj) ho
        (C := A i j x) (by rw [mul_one]; exact (ha i j).2 x hi hj)
    refine ⟨s, ?_, ?_⟩
    · intro i j
      refine ⟨?_,fun x hi hj ↦ (he i j x hi hj).1⟩
      exact locally_constant (T := fun x : ↥(U i ∩ U j) ↦ T i j x)
        (U := fun _ ↦ 1) (hb i j).1 (continuous_const (y := (1 : Mat))) (ha i j).1
        (fun x ↦ (hb i j).2 x x.property.1 x.property.2) (fun _ ↦ ho)
        (fun x ↦ by rw [mul_one]; exact (ha i j).2 x x.property.1 x.property.2)
    · intro i j k x hi hj hk
      apply (htri i j k x hi hj hk _ _ _).mp
      rw [← (he j k x hj hk).2, ← (he i j x hi hj).2, ← (he i k x hi hk).2]
      exact hcomp i j k x hi hj hk
  · rintro ⟨s,hs,he⟩
    refine ⟨fun i j x ↦ s i j x • A i j x, ?_, ?_⟩
    · intro i j
      exact ⟨(hs i j).1.continuous.smul (ha i j).1,
        fun x hi hj ↦ ((ha i j).2 x hi hj).signed ((hs i j).2 x hi hj)⟩
    · intro i j k x hi hj hk
      exact (htri i j k x hi hj hk _ _ _).mpr (he i j k x hi hj hk)
end Cover

end
end SKEFTHawking.SurfaceDoubleLift
