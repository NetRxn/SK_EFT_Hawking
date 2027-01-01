import SKEFTHawking.ADWPositiveFamily

/-!
# The chiral determinant of the tetrad lattice action is real and not negative

`ADWDeterminantSquare` writes the fermion determinant of the regulated tetrad action of Diakonov,
arXiv:1109.0091v1, as `|det B|²` with the chiral block `B = chiralBlock L U h`. `ADWPositiveFamily`
treats actions that are quadratic in the coframes. This module adds four facts.

* The determinant of `B` is real and not negative for every real auxiliary field
  (`chiralBlock_det_nonneg`), so the fermion determinant is the square `(det B)²` of a real number
  (`globalMatrix_det_eq_sq`). The reason is `chiralBlock_isQuaternionic`: the `2 × 2` blocks of `B`
  are real quaternions. A matrix of quaternions, written as a complex matrix of twice the size, has
  a determinant that is real and not negative (`det_nonneg_of_isQuaternionic`). The proof is by
  block elimination.
* The bound 12 on the norm of the curvature matrix `Q` is attained. For the plaquette words
  `extremalWord` the matrix `Q` has the eigenvalue `12` with the eigenvector `T (m, C) = δ (m, C)`
  (`curvatureMatrix_extremal_mulVec`), and for the reversed words the eigenvalue `-12`. So
  `g₀ + g₂ Q` is positive definite for all words if and only if `g₀ > 12 |g₂|`
  (`siteCovariance_posDef_iff`). The words come from links on every torus with all extents at least
  two (`exists_links_words`, `latticeCovariance_closed_posDef_iff`).
* The partition function of the family is the integral over the links and over the auxiliary field
  of `|det B|²` (`family_partition_eq`, `closed_family_partition_eq`).
* In the auxiliary representation of a general source the determinant is `(det B)²`, so every sign
  and every phase is in the factor `fullWeight` (`original_fixed_link_det_sq`).

Scope. The term `½ g₀ ∑ T²` of the family is an addition to the original action, and the
cosmological term of the original action is absent from the family. If `g₀ ≤ 12 |g₂|` and
all extents are at least two, the covariance is not positive definite for some links. This does not
decide the sign of the partition function, which is an integral over all links. There is no statement on a phase or on a continuum limit. The
facts on quaternionic matrices are standard, and no novelty is claimed.
-/

open scoped BigOperators ComplexOrder NNReal Kronecker
open Matrix MeasureTheory ProbabilityTheory
open SKEFTHawking.ADW SKEFTHawking.ADW.FiniteGrassmannCoframe
open SKEFTHawking.ADW.FiniteGrassmannEvaluation SKEFTHawking.ADW.GaussianGrassmannAuxiliary
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin
open scoped SKEFTHawking.ADW.FiniteGrassmannEvaluation IsMulCommutative

namespace SKEFTHawking.ADWDeterminantReal
open ADWDeterminantSquare ADWPositiveFamily

/-! ## Matrices of quaternions -/

section Quaternionic

/-- A complex matrix with two-dimensional blocks is quaternionic if it is fixed by the reality
operation `X ↦ σ_y X̄ σ_y`, applied to each block. Each block is then `[[a, b], [-b̄, ā]]`. -/
def IsQuaternionic {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (α × Fin 2) (α × Fin 2) ℂ) : Prop :=
  ((1 : Matrix α α ℂ) ⊗ₖ σ_y) * X.map (starRingEnd ℂ) * ((1 : Matrix α α ℂ) ⊗ₖ σ_y) = X

/-- The same condition for the entries. -/
private def Ent {α : Type*} (X : Matrix (α × Fin 2) (α × Fin 2) ℂ) : Prop :=
  ∀ a b, X (a, 1) (b, 1) = (starRingEnd ℂ) (X (a, 0) (b, 0)) ∧
    X (a, 1) (b, 0) = -(starRingEnd ℂ) (X (a, 0) (b, 1))

private theorem conj_entry {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (α × Fin 2) (α × Fin 2) ℂ) (a b : α) (i j : Fin 2) :
    (((1 : Matrix α α ℂ) ⊗ₖ σ_y) * X.map (starRingEnd ℂ) * ((1 : Matrix α α ℂ) ⊗ₖ σ_y))
      (a, i) (b, j) =
        ∑ l, (∑ k, σ_y i k * (starRingEnd ℂ) (X (a, k) (b, l))) * σ_y l j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq]

private theorem isQuaternionic_iff {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (α × Fin 2) (α × Fin 2) ℂ) : IsQuaternionic X ↔ Ent X := by
  constructor
  · intro h a b
    have h1 := (conj_entry X a b 1 1).symm.trans (congrFun (congrFun h (a, 1)) (b, 1))
    have h2 := (conj_entry X a b 1 0).symm.trans (congrFun (congrFun h (a, 1)) (b, 0))
    simp only [σ_y, Fin.sum_univ_two, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, zero_mul, mul_zero, add_zero, zero_add] at h1 h2
    constructor
    · rw [← h1]
      linear_combination (-(starRingEnd ℂ) (X (a, 0) (b, 0))) * Complex.I_mul_I
    · rw [← h2]
      linear_combination ((starRingEnd ℂ) (X (a, 0) (b, 1))) * Complex.I_mul_I
  · intro h
    ext ⟨a, i⟩ ⟨b, j⟩
    obtain ⟨h1, h2⟩ := h a b
    have h3 := congrArg (starRingEnd ℂ) h1
    have h4 := congrArg (starRingEnd ℂ) h2
    simp only [map_neg, Complex.conj_conj] at h3 h4
    rw [conj_entry]
    fin_cases i <;> fin_cases j <;>
      simp only [σ_y, Fin.sum_univ_two, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, zero_mul, mul_zero, add_zero, zero_add, Fin.zero_eta, Fin.mk_one,
        Fin.isValue]
    · rw [h3]; linear_combination (-X (a, 0) (b, 0)) * Complex.I_mul_I
    · rw [h4]; linear_combination (-X (a, 0) (b, 1)) * Complex.I_mul_I
    · rw [h2]; linear_combination ((starRingEnd ℂ) (X (a, 0) (b, 1))) * Complex.I_mul_I
    · rw [h1]; linear_combination (-(starRingEnd ℂ) (X (a, 0) (b, 0))) * Complex.I_mul_I

private def optionIndex (α : Type*) : Fin 2 ⊕ (α × Fin 2) ≃ Option α × Fin 2 where
  toFun := Sum.elim (fun i ↦ (none, i)) fun a ↦ (some a.1, a.2)
  invFun a := match a with
    | (none, i) => Sum.inl i
    | (some a, i) => Sum.inr (a, i)
  left_inv a := by rcases a with a | a <;> rfl
  right_inv a := by rcases a with ⟨_ | a, i⟩ <;> rfl

private theorem schur_ent {α : Type*} {A : Matrix (Fin 2) (Fin 2) ℂ}
    {B : Matrix (Fin 2) (α × Fin 2) ℂ} {C : Matrix (α × Fin 2) (Fin 2) ℂ}
    {D : Matrix (α × Fin 2) (α × Fin 2) ℂ}
    (hA : A 1 1 = (starRingEnd ℂ) (A 0 0) ∧ A 1 0 = -(starRingEnd ℂ) (A 0 1))
    (hB : ∀ b, B 1 (b, 1) = (starRingEnd ℂ) (B 0 (b, 0)) ∧
      B 1 (b, 0) = -(starRingEnd ℂ) (B 0 (b, 1)))
    (hC : ∀ a, C (a, 1) 1 = (starRingEnd ℂ) (C (a, 0) 0) ∧
      C (a, 1) 0 = -(starRingEnd ℂ) (C (a, 0) 1))
    (hD : Ent D) : Ent (D - C * A⁻¹ * B) := by
  have hd : (starRingEnd ℂ) (A.det)⁻¹ = (A.det)⁻¹ := by
    rw [map_inv₀, det_fin_two, hA.1, hA.2]
    congr 1
    simp only [map_sub, map_mul, map_neg, Complex.conj_conj]
    ring
  intro a b
  have he (x y : α × Fin 2) : (D - C * A⁻¹ * B) x y = D x y - (A.det)⁻¹ *
      ((C x 0 * A 1 1 - C x 1 * A 1 0) * B 0 y + (C x 1 * A 0 0 - C x 0 * A 0 1) * B 1 y) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two,
      Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, Matrix.of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  constructor <;>
  · simp only [he, map_sub, map_add, map_mul, map_neg, hd, hA.1, hA.2, (hB b).1, (hB b).2, (hC a).1,
      (hC a).2, (hD a b).1, (hD a b).2, Complex.conj_conj]
    ring

private theorem det_A {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A 1 1 = (starRingEnd ℂ) (A 0 0) ∧ A 1 0 = -(starRingEnd ℂ) (A 0 1)) :
    A.det = ((Complex.normSq (A 0 0) + Complex.normSq (A 0 1) : ℝ) : ℂ) := by
  rw [det_fin_two, hA.1, hA.2, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self]
  ring

private theorem option_det_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (ih : ∀ Y : Matrix (α × Fin 2) (α × Fin 2) ℂ, Ent Y → 0 ≤ Y.det)
    {X : Matrix (Option α × Fin 2) (Option α × Fin 2) ℂ} (hX : Ent X)
    (h0 : X (none, 0) (none, 0) ≠ 0) : 0 ≤ X.det := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ X (none, i) (none, j)
  set B : Matrix (Fin 2) (α × Fin 2) ℂ := fun i b ↦ X (none, i) (some b.1, b.2)
  set C : Matrix (α × Fin 2) (Fin 2) ℂ := fun a j ↦ X (some a.1, a.2) (none, j)
  set D : Matrix (α × Fin 2) (α × Fin 2) ℂ := fun a b ↦ X (some a.1, a.2) (some b.1, b.2)
  have hX' : X.submatrix (optionIndex α) (optionIndex α) = fromBlocks A B C D := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> rfl
  have hA := det_A (A := A) (hX none none)
  have hpos : 0 < Complex.normSq (A 0 0) + Complex.normSq (A 0 1) :=
    add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
  have hA0 : A.det ≠ 0 := by
    rw [hA]
    exact_mod_cast hpos.ne'
  have hu := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hA0)
  rw [← det_submatrix_equiv_self (optionIndex α) X, hX', det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  refine mul_nonneg ?_ (ih _ (schur_ent (hX none none) (fun b ↦ hX none (some b))
    (fun a ↦ hX (some a) none) fun a b ↦ hX (some a) (some b)))
  rw [hA]
  exact_mod_cast hpos.le

private theorem ent_shift {β : Type*} [DecidableEq β] {X : Matrix (β × Fin 2) (β × Fin 2) ℂ}
    (hX : Ent X) (t : ℝ) : Ent (X + (t : ℂ) • (1 : Matrix (β × Fin 2) (β × Fin 2) ℂ)) := by
  intro a b
  obtain ⟨h1, h2⟩ := hX a b
  have hd (i : Fin 2) : (1 : Matrix (β × Fin 2) (β × Fin 2) ℂ) (a, i) (b, i) =
      if a = b then 1 else 0 := by simp [Matrix.one_apply]
  have h01 : (1 : Matrix (β × Fin 2) (β × Fin 2) ℂ) (a, 0) (b, 1) = 0 := by simp
  have h10 : (1 : Matrix (β × Fin 2) (β × Fin 2) ℂ) (a, 1) (b, 0) = 0 := by simp
  have hi : (starRingEnd ℂ) (if a = b then 1 else 0) = if a = b then 1 else 0 := by
    split_ifs <;> simp
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hd, h01, h10, h1, h2, map_add,
    map_mul, Complex.conj_ofReal, hi, mul_zero, add_zero, and_self]

/-- A closed condition on a real parameter that holds away from one point holds everywhere. -/
private theorem nonneg_of_punctured {f : ℝ → ℂ} (hf : Continuous f) (c : ℝ)
    (h : ∀ t, t ≠ c → 0 ≤ f t) (t : ℝ) : 0 ≤ f t := by
  have hcl : IsClosed {t : ℝ | 0 ≤ f t} := isClosed_le continuous_const hf
  exact hcl.closure_subset_iff.mpr (fun s hs ↦ h s hs) (dense_compl_singleton c t)

private theorem continuous_shift_det {β : Type*} [Fintype β] [DecidableEq β] (X : Matrix β β ℂ) :
    Continuous fun t : ℝ ↦ (X + (t : ℂ) • (1 : Matrix β β ℂ)).det :=
  (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).matrix_det

private theorem option_det_nonneg_all {α : Type*} [Fintype α] [DecidableEq α]
    (ih : ∀ Y : Matrix (α × Fin 2) (α × Fin 2) ℂ, Ent Y → 0 ≤ Y.det)
    {X : Matrix (Option α × Fin 2) (Option α × Fin 2) ℂ} (hX : Ent X) : 0 ≤ X.det := by
  have h := nonneg_of_punctured (continuous_shift_det X) (-(X (none, 0) (none, 0)).re)
    (fun t ht ↦ option_det_nonneg ih (ent_shift hX t) fun h0 ↦ ht (by
      have h1 := congrArg Complex.re h0
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h1
      exact eq_neg_of_add_eq_zero_right h1)) 0
  rwa [Complex.ofReal_zero, zero_smul, add_zero] at h

private theorem ent_det_nonneg (α : Type*) [Fintype α] :
    ∀ [DecidableEq α] (X : Matrix (α × Fin 2) (α × Fin 2) ℂ), Ent X → 0 ≤ X.det := by
  classical
  refine Fintype.induction_empty_option (P := fun α _ ↦ ∀ [DecidableEq α]
    (X : Matrix (α × Fin 2) (α × Fin 2) ℂ), Ent X → 0 ≤ X.det) ?_ ?_ ?_ α
  · intro α β _ e ih _ X hX
    let _ := Fintype.ofEquiv β e.symm
    have h := ih (X.submatrix (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)))
      fun a b ↦ hX (e a) (e b)
    rwa [det_submatrix_equiv_self] at h
  · intro _ X _
    rw [det_isEmpty]
    exact zero_le_one
  · intro α _ ih _ X hX
    have h := option_det_nonneg_all (fun Y hY ↦ ih Y hY) hX
    convert h

/-- **The determinant of a matrix of quaternions is real and not negative.** The matrix is given as
a complex matrix of twice the size, and the order on `ℂ` contains both statements. -/
theorem det_nonneg_of_isQuaternionic {α : Type*} [Fintype α] [DecidableEq α]
    {X : Matrix (α × Fin 2) (α × Fin 2) ℂ} (hX : IsQuaternionic X) : 0 ≤ X.det :=
  ent_det_nonneg α X ((isQuaternionic_iff X).mp hX)

end Quaternionic

/-! ## The chiral block -/

section Chiral

open QuaternionSU2Sphere FiniteDiracQuaternionSpecialization

private def QBlock (N : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  N 1 1 = (starRingEnd ℂ) (N 0 0) ∧ N 1 0 = -(starRingEnd ℂ) (N 0 1)

private theorem QBlock.mul {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : QBlock M) (hN : QBlock N) :
    QBlock (M * N) := by
  obtain ⟨h1, h2⟩ := hM
  obtain ⟨h3, h4⟩ := hN
  constructor <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4, map_add, map_mul,
    map_neg, Complex.conj_conj] <;> ring

private theorem qBlock_real (v : Fin 4 → ℝ) : QBlock (realBlock v) := by
  constructor <;> simp [quaternionBlock, sub_eq_add_neg, add_comm]

private theorem qBlock_link (g : SU2) : QBlock g.val := by
  rw [← block_coordinates g]
  exact qBlock_real _

private theorem qBlock_axis (C : Fin 4) : QBlock (q C) := by
  rw [Spin4VectorCarrier.q_eq_realBlock]
  exact qBlock_real _

/-- The upper right block of a Dirac matrix. -/
private def upper (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ M (diracIndex (Sum.inl i)) (diracIndex (Sum.inr j))

private theorem qBlock_hopping (L : Torus) (U : Links L) (x : Site L) (μ C : Fin 4)
    (y z : Site L) : QBlock (upper (hopping L U x μ C y z)) := by
  have h1 (W : Spin4) : QBlock (upper (gamma C * dirac W)) := by
    have h : upper (gamma C * dirac W) = q C * W.2.val := by
      ext i j
      exact gamma_mul_dirac_upper C W i j
    rw [h]
    exact (qBlock_axis C).mul (qBlock_link _)
  have h2 (W : Spin4) : QBlock (upper (dirac W * gamma C)) := by
    have h : upper (dirac W * gamma C) = W.1.val * q C := by
      ext i j
      exact dirac_mul_gamma_upper C W i j
    rw [h]
    exact (qBlock_link _).mul (qBlock_axis C)
  have hi (c : Prop) [Decidable c] {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : QBlock (upper M)) :
      QBlock (upper (if c then M else 0)) := by
    split_ifs
    · exact hM
    · simp [QBlock, upper]
  have ha {M N : Matrix (Fin 4) (Fin 4) ℂ} (hM : QBlock (upper M)) (hN : QBlock (upper N)) :
      QBlock (upper (M + N)) := by
    simp only [QBlock, upper, Matrix.add_apply, map_add] at *
    exact ⟨by rw [hM.1, hN.1], by rw [hM.2, hN.2]; ring⟩
  have hs {M N : Matrix (Fin 4) (Fin 4) ℂ} (hM : QBlock (upper M)) (hN : QBlock (upper N)) :
      QBlock (upper (M - N)) := by
    simp only [QBlock, upper, Matrix.sub_apply, map_sub] at *
    exact ⟨by rw [hM.1, hN.1], by rw [hM.2, hN.2]; ring⟩
  have hq {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : QBlock (upper M)) :
      QBlock (upper ((1 / 4 : ℂ) • M)) := by
    simp only [QBlock, upper, Matrix.smul_apply, smul_eq_mul, map_mul] at *
    have h4 : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by
      rw [map_div₀, map_one, map_ofNat]
    exact ⟨by rw [hM.1, h4], by rw [hM.2, h4]; ring⟩
  unfold hopping
  simp only [← FiniteGrassmannLinkSymmetry.dirac_inv]
  exact hq (ha (hs (hs (hi _ (h1 _)) (hi _ (h2 _))) (hi _ (h1 _))) (hi _ (h2 _)))

/-- **The chiral block is a matrix of quaternions** for every link field and every real auxiliary
field: the blocks of the gamma matrices and of the links are fixed by `X ↦ σ_y X̄ σ_y`. -/
theorem chiralBlock_isQuaternionic (L : Torus) (U : Links L) (h : Auxiliary L → ℝ) :
    IsQuaternionic (chiralBlock L U h) := by
  refine (isQuaternionic_iff _).mpr fun y z ↦ ?_
  constructor
  · change ∑ a, (h a : ℂ) * upper (hopping L U a.1 a.2.1 a.2.2 y z) 1 1 =
      (starRingEnd ℂ) (∑ a, (h a : ℂ) * upper (hopping L U a.1 a.2.1 a.2.2 y z) 0 0)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, (qBlock_hopping L U a.1 a.2.1 a.2.2 y z).1]
  · change ∑ a, (h a : ℂ) * upper (hopping L U a.1 a.2.1 a.2.2 y z) 1 0 =
      -(starRingEnd ℂ) (∑ a, (h a : ℂ) * upper (hopping L U a.1 a.2.1 a.2.2 y z) 0 1)
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, (qBlock_hopping L U a.1 a.2.1 a.2.2 y z).2, mul_neg]

/-- **The chiral determinant is real and not negative**, on every periodic lattice, for every
`Spin(4)` link field and every real auxiliary field. -/
theorem chiralBlock_det_nonneg (L : Torus) (U : Links L) (h : Auxiliary L → ℝ) :
    0 ≤ (chiralBlock L U h).det :=
  det_nonneg_of_isQuaternionic (chiralBlock_isQuaternionic L U h)

private theorem ofReal_normSq_eq {z : ℂ} (hz : 0 ≤ z) : ((Complex.normSq z : ℝ) : ℂ) = z ^ 2 := by
  have h : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp hz).2.symm
  rw [Complex.normSq_eq_conj_mul_self, h, pow_two]

/-- **The fermion determinant is the square of `det B`.** Together with `chiralBlock_det_nonneg` it
is the square of a real number that is not negative. -/
theorem globalMatrix_det_eq_sq (L : Torus) (U : Links L) (h : Auxiliary L → ℝ) :
    (globalMatrix L U fun a ↦ (h a : ℂ)).det = (chiralBlock L U h).det ^ 2 := by
  rw [globalMatrix_det, ofReal_normSq_eq (chiralBlock_det_nonneg L U h)]

/-- For the links `phaseLinks L` and the field `axisField L` the chiral determinant is positive, so
the two theorems above are not about the value zero only. -/
theorem chiralBlock_det_pos_witness (L : Torus) :
    0 < (chiralBlock L (phaseLinks L) (axisField L)).det := by
  refine lt_of_le_of_ne (chiralBlock_det_nonneg L _ _) fun h ↦ globalMatrix_det_ne_zero L ?_
  rw [globalMatrix_det_eq_sq, ← h, zero_pow two_ne_zero]

end Chiral

/-! ## Representation of the partition function -/

section Partition

open FiniteGrassmannSourceAuxiliary FiniteGrassmannLinkSymmetry

variable (L : Torus)

/-- **The partition function of the family as an integral of `|det B|²`.** If the covariance
`g₀ + g₂ Q` is positive semidefinite for all links, the integral over the fermions and the links is
the integral over the links and over the Gaussian auxiliary field of `|det B|²`. -/
theorem family_partition_eq (P : Links L → Site L → Fin 4 → Fin 4 → Spin4) {g0 g2 : ℝ}
    (hA : ∀ U, (latticeCovariance L (fun x k l ↦ dirac (P U x k l)) g0 g2).PosSemidef) :
    ∫ U, berezin L (familyWeight L U (P U) g0 g2) ∂linkHaar L =
      ((∫ U, ∫ h, Complex.normSq (chiralBlock L U h.ofLp).det ∂multivariateGaussian 0
        (latticeCovariance L (fun x k l ↦ dirac (P U x k l)) g0 g2) ∂linkHaar L : ℝ) : ℂ) := by
  have h (U : Links L) : berezin L (familyWeight L U (P U) g0 g2) =
      ((∫ h, Complex.normSq (chiralBlock L U h.ofLp).det ∂multivariateGaussian 0
        (latticeCovariance L (fun x k l ↦ dirac (P U x k l)) g0 g2) : ℝ) : ℂ) := by
    rw [familyWeight, ← quadraticAction_eq_source]
    exact berezin_quadraticAction L U (hA U)
  simp only [h]
  exact integral_ofReal

/-- The integrand over the links in `family_partition_eq` is integrable for words that depend
continuously on the links, so the equality is not between two integrals that are zero by
convention. -/
theorem family_partition_integrable (P : Links L → Site L → Fin 4 → Fin 4 → Spin4) {g0 g2 : ℝ}
    (hc : ∀ x k l, Continuous fun U ↦ dirac (P U x k l)) :
    Integrable (fun U ↦ berezin L (familyWeight L U (P U) g0 g2)) (linkHaar L) :=
  (berezin_familyWeight_continuous L P hc g0 g2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **The closed word.** For `g₀ > 12 |g₂|` the partition function with the exponent
`∑_x (½ g₀ ∑ T² + S_EC)` is the integral of `|det B|²` over the links and the auxiliary field. It is
positive by `closed_family_partition_pos`. -/
theorem closed_family_partition_eq {g0 g2 : ℝ} (hg : 12 * |g2| < g0) :
    ∫ U, berezin L (nilExp (4 * volume L) (∑ x, ((MvPolynomial.aeval (localCoframe L U x)
      (positiveSource (plaquetteClosed L U x) g0 g2) : bilinearAlgebra L) : Grassmann L)))
        ∂linkHaar L =
      ((∫ U, ∫ h, Complex.normSq (chiralBlock L U h.ofLp).det ∂multivariateGaussian 0
        (latticeCovariance L (plaquetteClosed L U) g0 g2) ∂linkHaar L : ℝ) : ℂ) := by
  have h := family_partition_eq L (closedWord L) (g0 := g0) (g2 := g2)
    fun U ↦ (latticeCovariance_posDef L _ (closedWord_inv L U) hg).posSemidef
  simpa only [familyWeight, dirac_closedWord] using h

/-- **The fixed-link integral of a general source.** In the representation with an auxiliary field
of variance `σ²` the fermion determinant is `(det B)²`, the square of a real number that is not
negative (`chiralBlock_det_nonneg`). So every sign and every phase of the integrand is in the
polynomial factor `fullWeight`. The source is arbitrary without constant term, which includes the
original action with the cosmological term. -/
theorem original_fixed_link_det_sq (U : Links L) (σ : ℝ) (hσ : 0 < σ) (v : ℝ≥0)
    (hv : (v : ℝ) = σ ^ 2) (S : Site L → FiniteGrassmannSourceAuxiliary.Polynomial)
    (hS : ∀ x, (S x).constantCoeff = 0) :
    berezin L (nilExp (4 * volume L) (∑ x, ((MvPolynomial.aeval (localCoframe L U x) (S x) :
      bilinearAlgebra L) : Grassmann L))) =
      ∫ h : Auxiliary L → ℝ, fullWeight L σ S h * (chiralBlock L U h).det ^ 2
        ∂gaussianMeasure (Auxiliary L) v := by
  simp only [original_fixed_link_determinant L U σ hσ v hv S hS, globalMatrix_det_eq_sq]

end Partition

/-! ## The bound 12 is attained -/

section Sharp

open FiniteGrassmannSourceAuxiliary

/-- The matrices `q 0, q 1, q 2, q 3`, which are the quaternion units `i, j, k, 1`, as elements of
`SU(2)`. -/
noncomputable def unitQ (C : Fin 4) : SU2 :=
  ⟨q C, by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases C <;> fin_cases i <;> fin_cases j <;>
        simp [q, σ_x, σ_y, σ_z, Matrix.mul_apply, Fin.sum_univ_two, star_apply]
    · fin_cases C <;> simp [q, σ_x, σ_y, σ_z, det_fin_two]⟩

/-- Plaquette words for which the curvature matrix has the eigenvalue `12`. For indices with
`ε (k, l, m, n) = 1` the two factors are `q_n q_m⁻¹` and `-q_n⁻¹ q_m`. -/
noncomputable def extremalWord : Fin 4 → Fin 4 → Spin4 :=
  ![![1, ((unitQ 2)⁻¹, (unitQ 2)⁻¹), (unitQ 1, unitQ 1), (unitQ 0, (unitQ 0)⁻¹)],
    ![(unitQ 2, unitQ 2), 1, ((unitQ 0)⁻¹, (unitQ 0)⁻¹), (unitQ 1, (unitQ 1)⁻¹)],
    ![((unitQ 1)⁻¹, (unitQ 1)⁻¹), (unitQ 0, unitQ 0), 1, (unitQ 2, (unitQ 2)⁻¹)],
    ![((unitQ 0)⁻¹, unitQ 0), ((unitQ 1)⁻¹, unitQ 1), ((unitQ 2)⁻¹, unitQ 2), 1]]

/-- Exchange of the two axes inverts the extremal words. -/
theorem extremalWord_inv (k l : Fin 4) : extremalWord l k = (extremalWord k l)⁻¹ := by
  fin_cases k <;> fin_cases l <;> simp [extremalWord]

/-- The diagonal words are trivial, as for plaquettes. -/
theorem extremalWord_self (k : Fin 4) : extremalWord k k = 1 := by
  fin_cases k <;> rfl

private theorem trace_word (W : Spin4) (C D : Fin 4) :
    (dirac W * gamma C * gamma D * gamma5).trace =
      (W.1.val * q C * (q D)ᴴ).trace - (W.2.val * (q C)ᴴ * q D).trace := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  have h : dirac W * gamma C * gamma D * gamma5 =
      E (fromBlocks (W.1.val * q C * (q D)ᴴ) 0 0 (-(W.2.val * (q C)ᴴ * q D))) := by
    change E (fromBlocks W.1.val 0 0 W.2.val) * E (fromBlocks 0 (q C) (q C)ᴴ 0) *
      E (fromBlocks 0 (q D) (q D)ᴴ 0) * E (fromBlocks 1 0 0 (-1)) = _
    rw [← map_mul, ← map_mul, ← map_mul]
    simp [fromBlocks_multiply]
  have h2 (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : (E M).trace = M.trace :=
    diracIndex.symm.sum_comp fun i ↦ M i i
  rw [h, h2, trace_fromBlocks, trace_neg, sub_eq_add_neg]

private theorem word_trace (k l m n : Fin 4) (h : epsilon4 k l m n ≠ 0) :
    epsilon4 k l m n * (dirac (extremalWord k l) * gamma m * gamma n * gamma5).trace = 4 := by
  rw [trace_word]
  have hi (g : SU2) (i j : Fin 2) : (g⁻¹).val i j = (starRingEnd ℂ) (g.val j i) := rfl
  have hs (z : ℂ) : star z = (starRingEnd ℂ) z := rfl
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hs]
  fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    first
    | (refine absurd ?_ h
       norm_num [epsilon4]
       done)
    | (simp [extremalWord, unitQ, hi, q, σ_x, σ_y, σ_z, epsilon4]
       norm_num)

/-- The coframe `T (m, C) = δ (m, C)` as a vector with `16` components. -/
def unitFrame : D → ℝ := fun a ↦ if a.1 = a.2 then 1 else 0

/-- The vector is not zero, so it is an eigenvector in the theorems below. -/
theorem unitFrame_ne_zero : unitFrame ≠ 0 := fun h ↦ by
  have h4 := congrFun h (0, 0)
  simp [unitFrame] at h4

private theorem unitFrame_sq : unitFrame ⬝ᵥ unitFrame = 4 := by
  simp [unitFrame, dotProduct, Fintype.sum_prod_type]

private theorem frame_form (F : Curvature) :
    unitFrame ⬝ᵥ curvatureMatrix F *ᵥ unitFrame = ∑ m, ∑ n, curvatureMatrix F (m, m) (n, n) := by
  simp [unitFrame, dotProduct, mulVec, Fintype.sum_prod_type]

private theorem extremal_entry (m n : Fin 4) :
    curvatureCoefficient (fun k l ↦ dirac (extremalWord k l)) m n m n = if m = n then 0 else 8 := by
  have h (k l : Fin 4) : epsilon4 k l m n *
      (dirac (extremalWord k l) * gamma m * gamma n * gamma5).trace =
        if epsilon4 k l m n = 0 then 0 else 4 := by
    split_ifs with h0
    · rw [h0, zero_mul]
    · exact word_trace k l m n h0
  simp only [curvatureCoefficient, h]
  fin_cases m <;> fin_cases n <;> norm_num [epsilon4, Fin.sum_univ_four]

private theorem extremal_form :
    unitFrame ⬝ᵥ curvatureMatrix (fun k l ↦ dirac (extremalWord k l)) *ᵥ unitFrame = 48 := by
  rw [frame_form]
  simp only [curvatureMatrix, extremal_entry]
  norm_num [Fin.sum_univ_four]

/-- Reversal of all words changes the sign of the curvature matrix. -/
theorem curvatureMatrix_reverse (F : Curvature) :
    curvatureMatrix (fun k l ↦ F l k) = -curvatureMatrix F := by
  ext a b
  have h : curvatureCoefficient (fun k l ↦ F l k) a.1 b.1 a.2 b.2 =
      -curvatureCoefficient F a.1 b.1 a.2 b.2 := by
    unfold curvatureCoefficient
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [epsilon4_swap k l, neg_mul]
  rw [Matrix.neg_apply, curvatureMatrix, curvatureMatrix, h, Complex.neg_re, neg_div]

/-- **The eigenvalue 12.** For the words `extremalWord` the coframe `T (m, C) = δ (m, C)` is an
eigenvector of the curvature matrix with the eigenvalue `12`. -/
theorem curvatureMatrix_extremal_mulVec :
    curvatureMatrix (fun k l ↦ dirac (extremalWord k l)) *ᵥ unitFrame = (12 : ℝ) • unitFrame := by
  set Q := curvatureMatrix fun k l ↦ dirac (extremalWord k l) with hQ
  have h1 := (le_abs_self _).trans
    (curvatureMatrix_bilinear_bound extremalWord ((1 / 12 : ℝ) • (Q *ᵥ unitFrame)) unitFrame)
  have h2 : unitFrame ⬝ᵥ Q *ᵥ unitFrame = 48 := extremal_form
  have h3 : Q *ᵥ unitFrame ⬝ᵥ unitFrame = 48 := by rw [dotProduct_comm, h2]
  rw [← hQ] at h1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, unitFrame_sq] at h1
  have h4 : (Q *ᵥ unitFrame - (12 : ℝ) • unitFrame) ⬝ᵥ
      (Q *ᵥ unitFrame - (12 : ℝ) • unitFrame) ≤ 0 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      unitFrame_sq, h2, h3]
    linarith
  have h5 : 0 ≤ (Q *ᵥ unitFrame - (12 : ℝ) • unitFrame) ⬝ᵥ
      (Q *ᵥ unitFrame - (12 : ℝ) • unitFrame) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm h4 h5))

/-- **The eigenvalue -12.** The reversed words have the eigenvalue `-12` with the same
eigenvector. -/
theorem curvatureMatrix_reversed_mulVec :
    curvatureMatrix (fun k l ↦ dirac (extremalWord l k)) *ᵥ unitFrame =
      (-12 : ℝ) • unitFrame := by
  rw [curvatureMatrix_reverse fun k l ↦ dirac (extremalWord k l), neg_mulVec,
    curvatureMatrix_extremal_mulVec, neg_smul]

/-- **The bound 12 is sharp.** The norm of the curvature matrix of the words `extremalWord` is equal
to the bound of `curvatureMatrix_norm_le`. -/
theorem curvatureMatrix_extremal_norm :
    ‖toEuclideanCLM (𝕜 := ℝ) (curvatureMatrix fun k l ↦ dirac (extremalWord k l))‖ = 12 := by
  refine le_antisymm (curvatureMatrix_norm_le extremalWord) ?_
  have h1 := (toEuclideanCLM (𝕜 := ℝ)
    (curvatureMatrix fun k l ↦ dirac (extremalWord k l))).le_opNorm (WithLp.toLp 2 unitFrame)
  have h2 : toEuclideanCLM (𝕜 := ℝ) (curvatureMatrix fun k l ↦ dirac (extremalWord k l))
      (WithLp.toLp 2 unitFrame) = (12 : ℝ) • WithLp.toLp 2 unitFrame := by
    rw [toEuclideanCLM_toLp, curvatureMatrix_extremal_mulVec]
    rfl
  have h3 : 0 < ‖(WithLp.toLp 2 unitFrame : EuclideanSpace ℝ D)‖ := by
    refine norm_pos_iff.mpr fun h ↦ ?_
    have h4 := congrArg (fun v : EuclideanSpace ℝ D ↦ v (0, 0)) h
    simp [unitFrame] at h4
  rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
  exact le_of_mul_le_mul_right h1 h3

private theorem form_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ} {g0 g2 : ℝ}
    (h : (g0 • (1 : Matrix ι ι ℝ) + g2 • Q).PosDef) {v : ι → ℝ} (hv : v ≠ 0) {c : ℝ}
    (h4 : v ⬝ᵥ v = 4) (hc : v ⬝ᵥ Q *ᵥ v = c) : 0 < 4 * g0 + g2 * c := by
  have h1 := h.dotProduct_mulVec_pos hv
  rw [star_trivial, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, h4, hc] at h1
  linarith

private theorem gap_of_forms {P : Fin 4 → Fin 4 → Spin4} {g0 g2 c : ℝ}
    (hP : unitFrame ⬝ᵥ curvatureMatrix (fun k l ↦ dirac (P k l)) *ᵥ unitFrame = c)
    (h : (siteCovariance (fun k l ↦ dirac (P k l)) g0 g2).PosDef) : 0 < 4 * g0 + g2 * c := by
  unfold siteCovariance at h
  exact form_pos h unitFrame_ne_zero unitFrame_sq hP

private theorem reverse_form :
    unitFrame ⬝ᵥ curvatureMatrix (fun k l ↦ dirac (extremalWord l k)) *ᵥ unitFrame = -48 := by
  rw [curvatureMatrix_reverse fun k l ↦ dirac (extremalWord k l), neg_mulVec, dotProduct_neg,
    extremal_form]

private theorem gap_of_extremal {g0 g2 : ℝ}
    (h1 : (siteCovariance (fun k l ↦ dirac (extremalWord k l)) g0 g2).PosDef)
    (h2 : (siteCovariance (fun k l ↦ dirac (extremalWord l k)) g0 g2).PosDef) :
    12 * |g2| < g0 := by
  have h3 := gap_of_forms extremal_form h1
  have h4 := gap_of_forms (P := fun k l ↦ extremalWord l k) reverse_form h2
  rcases abs_cases g2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **The condition `g₀ > 12 |g₂|` is necessary and sufficient** for `g₀ + g₂ Q` to be positive
definite for all plaquette words that are inverted by the exchange of the two axes. This is a
statement on the covariance. It does not decide whether the partition function, an integral over
all links, is positive for smaller `g₀`. -/
theorem siteCovariance_posDef_iff {g0 g2 : ℝ} :
    (∀ P : Fin 4 → Fin 4 → Spin4, (∀ k l, P l k = (P k l)⁻¹) →
      (siteCovariance (fun k l ↦ dirac (P k l)) g0 g2).PosDef) ↔ 12 * |g2| < g0 :=
  ⟨fun h ↦ gap_of_extremal (h _ extremalWord_inv) (h _ fun k l ↦ extremalWord_inv l k),
    fun hg P hP ↦ siteCovariance_posDef P hP hg⟩

section Torus

variable (L : Torus)

private theorem forward_ne (hL : ∀ μ, 2 ≤ L.extent μ) (x : Site L) (k : Fin 4) :
    forward L x k ≠ x := fun h ↦ by
  have : Fact (1 < L.extent k) := ⟨hL k⟩
  have h1 := congrFun (add_eq_left.mp h) k
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

private theorem forward_inj (hL : ∀ μ, 2 ≤ L.extent μ) (x : Site L) {k l : Fin 4}
    (h : forward L x k = forward L x l) : k = l := by
  by_contra hkl
  have : Fact (1 < L.extent k) := ⟨hL k⟩
  have h1 := congrFun (add_left_cancel h) k
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hkl] at h1
  exact one_ne_zero h1

open Classical in
/-- Links that produce given words at the site `x`: the link from `x + k` in the direction `l` is
`P k l` for `k < l`, and all other links are trivial. -/
private noncomputable def wordLinks (P : Fin 4 → Fin 4 → Spin4) (x : Site L) : Links L :=
  fun y l ↦ if h : ∃ k, y = forward L x k ∧ k < l then P h.choose l else 1

private theorem wordLinks_self (hL : ∀ μ, 2 ≤ L.extent μ) (P : Fin 4 → Fin 4 → Spin4) (x : Site L)
    (l : Fin 4) : wordLinks L P x x l = 1 :=
  dite_eq_right fun ⟨k, hk, _⟩ ↦ forward_ne L hL x k hk.symm

private theorem wordLinks_forward (hL : ∀ μ, 2 ≤ L.extent μ) (P : Fin 4 → Fin 4 → Spin4)
    (x : Site L) (k l : Fin 4) :
    wordLinks L P x (forward L x k) l = if k < l then P k l else 1 := by
  unfold wordLinks
  by_cases hkl : k < l
  · have h : ∃ j, forward L x k = forward L x j ∧ j < l := ⟨k, rfl, hkl⟩
    rw [dite_eq_left h, ite_eq_left hkl, ← forward_inj L hL x h.choose_spec.1]
  · rw [ite_eq_right hkl]
    exact dite_eq_right fun ⟨j, hj, hjl⟩ ↦ hkl (forward_inj L hL x hj ▸ hjl)

/-- **Every set of words occurs at a site.** On a torus with all extents at least two, for words
that are inverted by the exchange of the two axes and trivial on the diagonal, there are links with
these words at the site `x`. The closed and the printed plaquette agree for these links. -/
theorem exists_links_words (hL : ∀ μ, 2 ≤ L.extent μ) {P : Fin 4 → Fin 4 → Spin4}
    (hP : ∀ k l, P l k = (P k l)⁻¹) (h1 : ∀ k, P k k = 1) (x : Site L) :
    ∃ U : Links L, (∀ k l, closedWord L U x k l = P k l) ∧
      ∀ k l, printedWord L U x k l = P k l := by
  have h (k l : Fin 4) : (if l < k then P l k else 1)⁻¹ * (if k < l then P k l else 1) = P k l := by
    rcases lt_trichotomy k l with h | h | h
    · simp [h, h.not_gt]
    · simp [h, h1]
    · simp [h, h.not_gt, hP k l]
  have h' (k l : Fin 4) :
      (if k < l then P k l else 1) * (if l < k then P l k else 1)⁻¹ = P k l := by
    rcases lt_trichotomy k l with h | h | h
    · simp [h, h.not_gt]
    · simp [h, h1]
    · simp [h, h.not_gt, hP k l]
  refine ⟨wordLinks L P x, fun k l ↦ ?_, fun k l ↦ ?_⟩
  · rw [closedWord, wordLinks_self L hL, wordLinks_self L hL, wordLinks_forward L hL,
      wordLinks_forward L hL, inv_one, one_mul, mul_one, h]
  · rw [printedWord, wordLinks_self L hL, wordLinks_self L hL, wordLinks_forward L hL,
      wordLinks_forward L hL, inv_one, one_mul, mul_one, h']

private theorem site_posDef {F : Site L → Curvature} {g0 g2 : ℝ}
    (h : (latticeCovariance L F g0 g2).PosDef) (x : Site L) :
    (siteCovariance (F x) g0 g2).PosDef := by
  have h1 := h.submatrix (e := fun a : D ↦ (x, a)) fun a b hab ↦ (Prod.mk.inj hab).2
  have h2 : (latticeCovariance L F g0 g2).submatrix (fun a : D ↦ (x, a)) (fun a : D ↦ (x, a)) =
      siteCovariance (F x) g0 g2 := by
    ext a b
    simp [latticeCovariance]
  rwa [h2] at h1

/-- **The condition is sharp for the links of a torus.** On a torus with all extents at least two,
the covariance of the family with the closed plaquette is positive definite for all links if and
only if `g₀ > 12 |g₂|`. This does not decide the sign of the partition function outside this
region. -/
theorem latticeCovariance_closed_posDef_iff (hL : ∀ μ, 2 ≤ L.extent μ) {g0 g2 : ℝ} :
    (∀ U : Links L, (latticeCovariance L (plaquetteClosed L U) g0 g2).PosDef) ↔
      12 * |g2| < g0 := by
  constructor
  · intro h
    have key {P : Fin 4 → Fin 4 → Spin4} (hP : ∀ k l, P l k = (P k l)⁻¹) (h1 : ∀ k, P k k = 1) :
        (siteCovariance (fun k l ↦ dirac (P k l)) g0 g2).PosDef := by
      obtain ⟨U, hU, -⟩ := exists_links_words L hL hP h1 0
      have h2 := site_posDef L (h U) 0
      have h3 : plaquetteClosed L U 0 = fun k l ↦ dirac (P k l) := by
        funext k l
        rw [← dirac_closedWord, hU]
      rwa [h3] at h2
    exact gap_of_extremal (key extremalWord_inv extremalWord_self)
      (key (fun k l ↦ extremalWord_inv l k) extremalWord_self)
  · intro hg U
    have h := latticeCovariance_posDef L (closedWord L U) (closedWord_inv L U) hg
    simpa only [dirac_closedWord] using h

end Torus

end Sharp

end SKEFTHawking.ADWDeterminantReal
