import SKEFTHawking.ADW.FiniteDiracExecutableAssembly
import Mathlib.LinearAlgebra.Matrix.Rank

namespace SKEFTHawking.ADW.FiniteDeterminantRankScreen

open FiniteDeterminantRawJet
open scoped BigOperators

noncomputable section

/-- The scalar-value projection from an ordinary dual number. -/
def dualValue (R : Type*) [CommRing R] : DualNumber R →+* R :=
  (TrivSqZeroExt.fstHom R R R).toRingHom

/-- The constant inclusion into an ordinary dual number. -/
def dualConstant (R : Type*) [CommRing R] : R →+* DualNumber R :=
  TrivSqZeroExt.inlHom R R

/-- The scalar-value projection from two independent derivative positions. -/
def jetValue (R : Type*) [CommRing R] : PositionalJet R →+* R :=
  (dualValue R).comp (dualValue (DualNumber R))

/-- The constant inclusion into two independent derivative positions. -/
def jetConstant (R : Type*) [CommRing R] : R →+* PositionalJet R :=
  (dualConstant (DualNumber R)).comp (dualConstant R)

/-- Forget the inner derivative position. -/
def keepOuter (R : Type*) [CommRing R] : PositionalJet R →+* DualNumber R where
  toFun x := ⟨x.fst.fst, x.snd.fst⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Forget the outer derivative position. -/
def keepInner (R : Type*) [CommRing R] : PositionalJet R →+* DualNumber R :=
  dualValue (DualNumber R)

variable {R : Type*} [CommRing R]

@[simp] theorem dualValue_constant (r : R) : dualValue R (dualConstant R r) = r := rfl
@[simp] theorem jetValue_constant (r : R) : jetValue R (jetConstant R r) = r := rfl

private theorem dual_mul_zero_of_values (x y : DualNumber R)
    (hx : dualValue R x = 0) (hy : dualValue R y = 0) : x * y = 0 := by
  change x.fst = 0 at hx
  change y.fst = 0 at hy
  apply TrivSqZeroExt.ext
  · change x.fst * y.fst = 0
    simp [hx, hy]
  · change x.fst * y.snd + x.snd * y.fst = 0
    simp [hx, hy]

omit [CommRing R] in
private theorem slots_eta (x : PositionalJet R) :
    ofSlots (value x) (firstOuter x) (firstInner x) (second x) = x := rfl

/-- Three scalar-zero positional jets have zero product, even with nonzero
first and mixed entries. -/
theorem three_jet_product_zero (x y z : PositionalJet R)
    (hx : jetValue R x = 0) (hy : jetValue R y = 0)
    (hz : jetValue R z = 0) : x * y * z = 0 := by
  change value x = 0 at hx
  change value y = 0 at hy
  change value z = 0 at hz
  rw [← slots_eta x, ← slots_eta y, ← slots_eta z, hx, hy, hz, ofSlots_mul, ofSlots_mul]
  simp

/-- Products of two scalar-zero dual numbers vanish. -/
theorem dual_two_product_zero (x : Fin 2 → DualNumber R)
    (h : ∀ i, dualValue R (x i) = 0) : ∏ i, x i = 0 := by
  rw [Fin.prod_univ_two]
  exact dual_mul_zero_of_values _ _ (h 0) (h 1)

/-- Products of three scalar-zero two-position jets vanish. -/
theorem jet_three_product_zero (x : Fin 3 → PositionalJet R)
    (h : ∀ i, jetValue R (x i) = 0) : ∏ i, x i = 0 := by
  rw [Fin.prod_univ_three]
  exact three_jet_product_zero _ _ _ (h 0) (h 1) (h 2)

variable {S K : Type*} [CommRing S] [Field K]

/-- A determinant vanishes when a full product of selected scalar-zero row
entries vanishes for every permutation. The selected rows must be distinct. -/
theorem det_zero_of_selected_rows {n k : ℕ} (f : S →+* K)
    (M : Matrix (Fin n) (Fin n) S) (rows : Fin k ↪ Fin n)
    (hrows : ∀ i j, f (M (rows i) j) = 0)
    (hkill : ∀ x : Fin k → S, (∀ i, f (x i) = 0) → ∏ i, x i = 0) :
    M.det = 0 := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hsel : (∏ i : Fin k, M (rows i) (σ (rows i))) = 0 :=
    hkill _ (fun i ↦ hrows i _)
  let s : Finset (Fin n) := Finset.univ.map rows
  have hs : (∏ i ∈ s, M i (σ i)) = 0 := by
    simpa only [s, Finset.prod_map, Function.comp_apply] using hsel
  have hp := Finset.prod_mul_prod_compl s (fun i ↦ M i (σ i))
  rw [hs, zero_mul] at hp
  simp only [Matrix.transpose_apply, ← hp, mul_zero]

/-- Rank-normal form reduces a split scalar projection to selected zero rows.
This is a certificate of vanishing, not a converse. -/
theorem det_zero_of_rank_defect {n k : ℕ} (f : S →+* K) (g : K →+* S)
    (hfg : ∀ r, f (g r) = r) (M : Matrix (Fin n) (Fin n) S)
    (hcorank : (f.mapMatrix M).rank + k ≤ n)
    (hkill : ∀ x : Fin k → S, (∀ i, f (x i) = 0) → ∏ i, x i = 0) :
    M.det = 0 := by
  classical
  let A := f.mapMatrix M
  obtain ⟨V, U, e, hV, hU, hnormal⟩ := Matrix.exists_rank_normal_form A
  let N := g.mapMatrix V * M * g.mapMatrix U
  have hleft : f.mapMatrix (g.mapMatrix V) = V := by
    ext i j
    exact hfg (V i j)
  have hright : f.mapMatrix (g.mapMatrix U) = U := by
    ext i j
    exact hfg (U i j)
  have hN : f.mapMatrix N = (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
    simp only [N, map_mul, hleft, hright]
    exact hnormal
  have hk : k ≤ Fintype.card (Fin n) - A.rank := by
    simp only [Fintype.card_fin]
    change A.rank + k ≤ n at hcorank
    omega
  let rows : Fin k ↪ Fin n :=
    ⟨fun i ↦ e.symm (Sum.inr (Fin.castLE hk i)), by
      intro a b hab
      have he := e.symm.injective hab
      have hm := Sum.inr.inj he
      have hv := congrArg Fin.val hm
      exact Fin.ext hv⟩
  have hz (i : Fin k) (j : Fin n) : f (N (rows i) j) = 0 := by
    change (f.mapMatrix N) (rows i) j = 0
    rw [hN]
    change Matrix.fromBlocks 1 0 0 0 (e (rows i)) (e j) = 0
    have hi : e (rows i) = Sum.inr (Fin.castLE hk i) := e.apply_symm_apply _
    rw [hi]
    cases e j <;> rfl
  have hdet := det_zero_of_selected_rows f N rows hz hkill
  have hVdet : IsUnit (g.mapMatrix V).det := by
    rw [← g.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det V).mp hV).map g
  have hUdet : IsUnit (g.mapMatrix U).det := by
    rw [← g.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det U).mp hU).map g
  change (g.mapMatrix V * M * g.mapMatrix U).det = 0 at hdet
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  exact hVdet.mul_right_eq_zero.mp (hUdet.mul_left_eq_zero.mp hdet)

/-- Scalar rank defect at least three annihilates every raw slot. This includes
repeated coordinate labels because the two positions remain independent. -/
theorem determinantJet_zero_of_corank_three {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (PositionalJet K))
    (h : ((jetValue K).mapMatrix M).rank + 3 ≤ n) :
    determinantJet M = 0 := by
  rw [determinantJet_eq_det]
  refine det_zero_of_rank_defect (S := PositionalJet K) (K := K) (n := n) (k := 3)
    (jetValue K) (jetConstant K) (fun _ ↦ rfl) M ?_ ?_
  · exact h
  · exact jet_three_product_zero (R := K)

/-- A rank-defect-one base already annihilates the scalar output. -/
theorem determinantJet_value_zero_of_corank_one {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (PositionalJet K))
    (h : ((jetValue K).mapMatrix M).rank < n) :
    value (determinantJet M) = 0 := by
  rw [determinantJet_eq_det]
  change jetValue K M.det = 0
  rw [RingHom.map_det (R := PositionalJet K) (S := K) (jetValue K) M]
  by_contra hn
  have hh := Matrix.rank_of_det_ne_zero hn
  simp only [Fintype.card_fin] at hh
  omega

/-- Rank-defect two kills the scalar and both first derivative slots without
asserting the second slot vanishes. -/
theorem determinantJet_first_zero_of_corank_two {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (PositionalJet K))
    (h : ((jetValue K).mapMatrix M).rank + 2 ≤ n) :
    value (determinantJet M) = 0 ∧ firstOuter (determinantJet M) = 0 ∧
      firstInner (determinantJet M) = 0 := by
  have houter : (dualValue K).mapMatrix ((keepOuter K).mapMatrix M) =
      (jetValue K).mapMatrix M := by ext i j; rfl
  have hinner : (dualValue K).mapMatrix ((keepInner K).mapMatrix M) =
      (jetValue K).mapMatrix M := by ext i j; rfl
  have ho := det_zero_of_rank_defect (S := DualNumber K) (K := K) (k := 2)
    (dualValue K) (dualConstant K) dualValue_constant ((keepOuter K).mapMatrix M) (by rw [houter]; exact h)
    dual_two_product_zero
  have hi := det_zero_of_rank_defect (S := DualNumber K) (K := K) (k := 2)
    (dualValue K) (dualConstant K) dualValue_constant ((keepInner K).mapMatrix M) (by rw [hinner]; exact h)
    dual_two_product_zero
  rw [← RingHom.map_det (R := PositionalJet K) (S := DualNumber K) (keepOuter K) M] at ho
  rw [← RingHom.map_det (R := PositionalJet K) (S := DualNumber K) (keepInner K) M] at hi
  refine ⟨determinantJet_value_zero_of_corank_one M (by omega), ?_, ?_⟩
  · rw [determinantJet_eq_det]
    exact congrArg TrivSqZeroExt.snd ho
  · rw [determinantJet_eq_det]
    exact congrArg TrivSqZeroExt.snd hi

/-- A checked Boolean certificate may bypass the existing raw subset DP only
when its rank defect is sufficient. No rank routine or performance claim is
part of this specification. -/
def screenedDeterminantJet {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (PositionalJet K)) (skip : Bool) : PositionalJet K :=
  if skip then 0 else determinantJet M

theorem screenedDeterminantJet_eq {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (PositionalJet K)) (skip : Bool)
    (h : skip = true → ((jetValue K).mapMatrix M).rank + 3 ≤ n) :
    screenedDeterminantJet M skip = determinantJet M := by
  cases skip with
  | false => rfl
  | true =>
    simp only [screenedDeterminantJet, ite_true]
    exact (determinantJet_zero_of_corank_three M (h rfl)).symm

open FiniteDiracExecutableAssembly FiniteGrassmannCoframe FiniteGrassmannDiracBerezin

/-- The source-facing screen checks the rank of the actual scalar-valued
shifted Dirac assembly. It remains pointwise at fixed links and background. -/
theorem shiftedAssembly_rawJet_zero_of_corank_three
    (L : Torus) (anti : Fin 4 → Bool) (U : Links L)
    (axis : Fin 4 ≃ Fin 4) (J h : Auxiliary L → ℂ) (a b : Auxiliary L)
    (hr : ((MvPolynomial.eval h).mapMatrix (shiftedAssembly L anti U axis J)).rank + 3
      ≤ 4 * volume L) :
    determinantJet ((polynomialJet h a b).mapMatrix (shiftedAssembly L anti U axis J)) = 0 := by
  apply determinantJet_zero_of_corank_three
  have he : (jetValue ℂ).mapMatrix
      ((polynomialJet h a b).mapMatrix (shiftedAssembly L anti U axis J)) =
      (MvPolynomial.eval h).mapMatrix (shiftedAssembly L anti U axis J) := by
    ext i j
    change value (polynomialJet h a b (shiftedAssembly L anti U axis J i j)) = _
    rw [polynomialJet_eq_select]
    rfl
  rwa [he]

/-- Corank two does not justify suppressing mixed response: the repeated unit
directions at a two-dimensional zero base produce the raw second value two. -/
theorem repeated_label_corank_two_control :
    second (determinantJet (Matrix.diagonal (fun _ : Fin 2 ↦
      ofSlots (0 : ℚ) 1 1 0))) = 2 := by
  rw [determinantJet_eq_det, Matrix.det_diagonal, Fin.prod_univ_two, ofSlots_mul]
  norm_num [second, ofSlots]
  rfl

/-- The same coordinate occurs twice on the diagonal of a rank-zero 2 × 2 base. -/
theorem repeated_polynomial_control :
    let M := Matrix.diagonal (fun _ : Fin 2 ↦
      polynomialJet (fun _ : Unit ↦ (0 : ℚ)) () () (MvPolynomial.X ()))
    ((jetValue ℚ).mapMatrix M).rank = 0 ∧ second (determinantJet M) = 2 := by
  have hx : polynomialJet (fun _ : Unit ↦ (0 : ℚ)) () () (MvPolynomial.X ()) =
      ofSlots 0 1 1 0 := by
    rw [polynomialJet_eq_select]
    simp [select]
  dsimp only
  rw [hx]
  refine ⟨?_, repeated_label_corank_two_control⟩
  have hz : (jetValue ℚ).mapMatrix (Matrix.diagonal (fun _ : Fin 2 ↦
      ofSlots (0 : ℚ) 1 1 0)) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq]
      rfl
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hz, Matrix.rank_zero]


end
end SKEFTHawking.ADW.FiniteDeterminantRankScreen
