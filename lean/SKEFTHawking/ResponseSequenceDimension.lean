import Mathlib.Algebra.LinearRecurrence
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The dimension of a linear model from its response sequence. A model is a linear map `U`
on a vector space, a vector `x` and a functional `ℓ`, and its response after `m` steps is
`ℓ (U ^ m x)`. The Hankel matrix of a sequence `g` has the entry `g (i + j)` at `(i, j)`.
Its rank is at most the dimension of every model whose responses agree with `g` on the
indices that the matrix reads, so a nonzero `N × N` Hankel determinant excludes every model
of dimension less than `N` from `2 N - 1` responses, and some model of dimension `N` gives
those responses. For a map on the `d × d` matrices the dimension is `d ^ 2`.

A sequence that solves a linear recurrence of order `r` has Hankel matrices of rank at most
`r`, and those of positive size of a nonzero geometric sequence have rank one. The
determinant is stable: when the entries of two `N × N` matrices are bounded by `C` and
differ by at most `δ`, their determinants differ by at most `N! N C ^ (N - 1) δ`. Hence,
when the measured responses are bounded by `M` and known up to `δ`, a measured determinant
above `N! N (M + δ) ^ (N - 1) δ` in norm excludes dimensions below `N`.

An approximate inverse allows a larger `δ`. Let `H` be the measured Hankel matrix. If some
`N × N` matrix `W` satisfies `∑ j, ‖(W H - 1) i j‖ + N δ ∑ j, ‖W i j‖ < 1` in every row `i`,
dimensions below `N` are excluded as well. With the exact inverse the condition reads
`N δ ∑ j, ‖W i j‖ < 1`. For the sequence that is `1` at multiples of `N` and `0` elsewhere it
is `N δ < 1`. -/

noncomputable section
open Matrix
open scoped Nat

namespace SKEFTHawking.ResponseSequenceDimension

/-- The `p × q` Hankel matrix of a sequence, with the entry `g (i + j)` at `(i, j)`. -/
def hankel {R : Type*} (g : ℕ → R) (p q : ℕ) : Matrix (Fin p) (Fin q) R :=
  Matrix.of fun i j => g (i + j)

/-- The entry of a Hankel matrix depends on the sum of the two indices. -/
theorem hankel_apply {R : Type*} (g : ℕ → R) {p q : ℕ} (i : Fin p) (j : Fin q) :
    hankel g p q i j = g (i + j) := rfl

/-- The transpose of a Hankel matrix is the Hankel matrix with the two sizes exchanged. -/
theorem hankel_transpose {R : Type*} (g : ℕ → R) (p q : ℕ) :
    (hankel g p q)ᵀ = hankel g q p := by
  ext i j
  exact congrArg g (Nat.add_comm _ _)

section Model
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The rank of a Hankel matrix is at most the dimension of every model with those
responses. The matrix reads the responses at `0, …, p + q - 2` only. -/
theorem rank_hankel_le_finrank [FiniteDimensional K V] (U : Module.End K V) (x : V)
    (l : V →ₗ[K] K) (g : ℕ → K) {p q : ℕ}
    (h : ∀ m, m + 1 < p + q → l ((U ^ m) x) = g m) :
    (hankel g p q).rank ≤ Module.finrank K V := by
  let obs : V →ₗ[K] (Fin p → K) := LinearMap.pi fun i => l ∘ₗ U ^ (i : ℕ)
  let reach : (Fin q → K) →ₗ[K] V := Fintype.linearCombination K fun j => (U ^ (j : ℕ)) x
  have e : (hankel g p q).mulVecLin = obs ∘ₗ reach := by
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun i => ?_)
    have hij : l ((U ^ (i : ℕ)) ((U ^ (j : ℕ)) x)) = g (i + j) := by
      rw [← mul_apply_eq_comp, ← pow_add]
      exact h _ (by omega)
    simpa [obs, reach, hankel_apply] using hij.symm
  rw [← Matrix.finrank_range_mulVecLin, e]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range reach obs)).trans
    (LinearMap.finrank_range_le obs)

/-- A nonzero `N × N` Hankel determinant excludes every model of dimension less than `N`
with the responses at `0, …, 2 N - 2`. -/
theorem le_finrank_of_det_hankel_ne_zero [FiniteDimensional K V] (U : Module.End K V) (x : V)
    (l : V →ₗ[K] K) (g : ℕ → K) {N : ℕ} (hdet : (hankel g N N).det ≠ 0)
    (h : ∀ m, m + 1 < 2 * N → l ((U ^ m) x) = g m) : N ≤ Module.finrank K V := by
  have hr := rank_hankel_le_finrank U x l g (p := N) (q := N) fun m hm => h m (by omega)
  rwa [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit),
    Fintype.card_fin] at hr

/-- A nonzero `N × N` Hankel determinant excludes every linear map on the `d × d` matrices
with `d ^ 2 < N` that gives the responses at `0, …, 2 N - 2`. -/
theorem le_card_sq_of_det_hankel_ne_zero {ι : Type*} [Fintype ι]
    (U : Module.End K (Matrix ι ι K)) (X : Matrix ι ι K) (l : Matrix ι ι K →ₗ[K] K) (g : ℕ → K)
    {N : ℕ} (hdet : (hankel g N N).det ≠ 0)
    (h : ∀ m, m + 1 < 2 * N → l ((U ^ m) X) = g m) : N ≤ Fintype.card ι ^ 2 := by
  have hr := le_finrank_of_det_hankel_ne_zero U X l g hdet h
  rwa [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at hr

/-- When the `N × N` Hankel determinant is not zero, a model on `N` coordinates gives the
responses at `0, …, 2 N - 2`. -/
theorem exists_model_of_det_hankel_ne_zero (g : ℕ → K) {N : ℕ}
    (hdet : (hankel g N N).det ≠ 0) :
    ∃ (U : Module.End K (Fin N → K)) (x : Fin N → K) (l : (Fin N → K) →ₗ[K] K),
      ∀ m, m + 1 < 2 * N → l ((U ^ m) x) = g m := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, 0, 0, fun m hm => absurd hm (by omega)⟩
  let v : ℕ → Fin N → K := fun j i => g (i + j)
  have hv : LinearIndependent K fun j : Fin N => v j :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdet
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hv (by simp)
  have hb (j : Fin N) : b j = v j := by simp [b]
  let U : Module.End K (Fin N → K) := b.constr K fun j => v (j + 1)
  have hU (j : ℕ) (hj : j < N) : U (v j) = v (j + 1) := by
    have := b.constr_basis K (fun j : Fin N => v (j + 1)) ⟨j, hj⟩
    rwa [hb] at this
  have hpow : ∀ j, j < N → (U ^ j) (v 0) = v j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [pow_succ', mul_apply_eq_comp, ih (by omega), hU j (by omega)]
  have hcoord (i : ℕ) (hi : i + 1 < N) (y : Fin N → K) :
      U y ⟨i, by omega⟩ = y ⟨i + 1, hi⟩ := by
    have : (LinearMap.proj ⟨i, by omega⟩ : (Fin N → K) →ₗ[K] K) ∘ₗ U =
        LinearMap.proj ⟨i + 1, hi⟩ := b.ext fun j => by
      rw [hb]
      change U (v j) _ = _
      rw [hU j j.isLt]
      exact congrArg g (by simp; omega)
    exact LinearMap.congr_fun this y
  have hrow : ∀ i (hi : i < N) (y : Fin N → K), (U ^ i) y ⟨0, hN⟩ = y ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _ _; rfl
    | succ i ih =>
      intro hi y
      rw [pow_succ, mul_apply_eq_comp, ih (by omega), hcoord i hi]
  refine ⟨U, v 0, LinearMap.proj ⟨0, hN⟩, fun m hm => ?_⟩
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < N ∧ j < N ∧ m = i + j :=
    ⟨m - min m (N - 1), min m (N - 1), by omega, by omega, by omega⟩
  change (U ^ (i + j)) (v 0) ⟨0, hN⟩ = _
  rw [pow_add, mul_apply_eq_comp, hpow j hj, hrow i hi]

/-- A nonzero `N × N` Hankel determinant makes `N` the least number of coordinates of a
model with the responses at `0, …, 2 N - 2`. -/
theorem isLeast_dimension_of_det_hankel_ne_zero (g : ℕ → K) {N : ℕ}
    (hdet : (hankel g N N).det ≠ 0) :
    IsLeast {d : ℕ | ∃ (U : Module.End K (Fin d → K)) (x : Fin d → K) (l : (Fin d → K) →ₗ[K] K),
      ∀ m, m + 1 < 2 * N → l ((U ^ m) x) = g m} N := by
  refine ⟨exists_model_of_det_hankel_ne_zero g hdet, ?_⟩
  rintro d ⟨U, x, l, h⟩
  simpa using le_finrank_of_det_hankel_ne_zero U x l g hdet h

end Model

section Recurrence
variable {K : Type*} [Field K]

/-- The shift on the solutions of a linear recurrence. -/
def shift (E : LinearRecurrence K) : Module.End K E.solSpace where
  toFun u := ⟨fun m => u.1 (m + 1), fun m => by
    have h := u.2 (m + 1)
    simpa only [Nat.add_right_comm] using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `m`-th power of the shift moves a solution by `m` steps. -/
theorem shift_pow_apply (E : LinearRecurrence K) (m : ℕ) (u : E.solSpace) (a : ℕ) :
    ((shift E ^ m) u).1 a = u.1 (a + m) := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    exact congrArg u.1 (by omega)

/-- A sequence that solves a linear recurrence has Hankel matrices of rank at most the
order of the recurrence. -/
theorem rank_hankel_le_order (E : LinearRecurrence K) {g : ℕ → K} (hg : E.IsSolution g)
    (p q : ℕ) : (hankel g p q).rank ≤ E.order := by
  have : FiniteDimensional K E.solSpace := Module.Finite.of_basis E.basis
  have h := rank_hankel_le_finrank (shift E) ⟨g, hg⟩
    ((LinearMap.proj 0 : (ℕ → K) →ₗ[K] K) ∘ₗ E.solSpace.subtype) g (p := p) (q := q)
    fun m _ => by
      change ((shift E ^ m) ⟨g, hg⟩).1 0 = g m
      rw [shift_pow_apply, Nat.zero_add]
  rwa [Module.finrank_eq_card_basis E.basis, Fintype.card_fin] at h

/-- The `N × N` Hankel determinant of a sequence that solves a linear recurrence of order
less than `N` is zero. -/
theorem det_hankel_eq_zero_of_isSolution (E : LinearRecurrence K) {g : ℕ → K}
    (hg : E.IsSolution g) {N : ℕ} (hN : E.order < N) : (hankel g N N).det = 0 := by
  by_contra hdet
  have h := rank_hankel_le_order E hg N N
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)),
    Fintype.card_fin] at h
  omega

/-- The Hankel matrix of a geometric sequence is the product of a column and a row. -/
theorem hankel_geometric (M a : K) (p q : ℕ) :
    hankel (fun m => M * a ^ m) p q =
      Matrix.vecMulVec (fun i : Fin p => M * a ^ (i : ℕ)) fun j : Fin q => a ^ (j : ℕ) := by
  ext i j
  rw [hankel_apply, Matrix.vecMulVec_apply, pow_add, mul_assoc]

/-- A geometric sequence has Hankel matrices of rank at most one. -/
theorem rank_hankel_geometric_le (M a : K) (p q : ℕ) :
    (hankel (fun m => M * a ^ m) p q).rank ≤ 1 := by
  rw [hankel_geometric]
  exact Matrix.rank_vecMulVec_le _ _

/-- The Hankel matrices of positive size of a geometric sequence with a nonzero first term
have rank one. -/
theorem rank_hankel_geometric {M : K} (hM : M ≠ 0) (a : K) {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q) : (hankel (fun m => M * a ^ m) p q).rank = 1 := by
  refine le_antisymm (rank_hankel_geometric_le M a p q) (Nat.one_le_iff_ne_zero.mpr fun h => ?_)
  have h' : Module.finrank K (hankel (fun m => M * a ^ m) p q).mulVecLin.range = 0 := by
    rw [Matrix.finrank_range_mulVecLin, h]
  have h0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h')
  have h1 := congrFun (LinearMap.congr_fun h0 (Pi.single ⟨0, hq⟩ 1)) ⟨0, hp⟩
  simp [hankel_apply, hM] at h1

end Recurrence

section Margin
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {N : ℕ}

/-- The norm of the determinant is at most `N!` times the product of the largest entry norms
of the rows. -/
theorem norm_det_le_factorial_mul_prod (A : Fin N → Fin N → 𝕜) :
    ‖(Matrix.of A).det‖ ≤ (N ! : ℝ) * ∏ i, ‖A i‖ := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have h (σ : Equiv.Perm (Fin N)) :
      ‖((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, Matrix.of A (σ i) i‖ ≤ ∏ i, ‖A i‖ := by
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hs, one_mul, norm_prod, ← Equiv.prod_comp σ fun i => ‖A i‖]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (A (σ i)) i
  refine (Finset.sum_le_sum fun σ _ => h σ).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- When the entries of two `N × N` matrices are bounded by `C` and differ by at most `δ`,
their determinants differ by at most `N! N C ^ (N - 1) δ`. -/
theorem norm_det_sub_det_le {A B : Matrix (Fin N) (Fin N) 𝕜} {C δ : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ C) (hB : ∀ i j, ‖B i j‖ ≤ C) (h : ∀ i j, ‖A i j - B i j‖ ≤ δ) :
    ‖A.det - B.det‖ ≤ (N ! : ℝ) * N * C ^ (N - 1) * δ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA ⟨0, hN⟩ ⟨0, hN⟩)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h ⟨0, hN⟩ ⟨0, hN⟩)
  have hb := (Matrix.detRowAlternating (n := Fin N) (R := 𝕜)).toMultilinearMap
    |>.norm_image_sub_le_of_bound (Nat.cast_nonneg (N !)) norm_det_le_factorial_mul_prod A B
  rw [Fintype.card_fin] at hb
  have bound {M : Fin N → Fin N → 𝕜} {c : ℝ} (hc : 0 ≤ c) (hM : ∀ i j, ‖M i j‖ ≤ c) :
      ‖M‖ ≤ c := (pi_norm_le_iff_of_nonneg hc).mpr fun i => (pi_norm_le_iff_of_nonneg hc).mpr (hM i)
  refine hb.trans ?_
  gcongr
  · exact le_max_of_le_left (norm_nonneg _)
  · exact max_le (bound hC hA) (bound hC hB)
  · exact bound hδ h

/-- When the responses at `0, …, 2 N - 2` are bounded by `M` and a second sequence differs
from them by at most `δ` there, the two `N × N` Hankel determinants differ by at most
`N! N (M + δ) ^ (N - 1) δ`. For `N = 3` and `δ ≤ M` this is at most `72 M ^ 2 δ`. -/
theorem norm_det_hankel_sub_le {f g : ℕ → 𝕜} {M δ : ℝ}
    (hg : ∀ m, m + 1 < 2 * N → ‖g m‖ ≤ M) (h : ∀ m, m + 1 < 2 * N → ‖f m - g m‖ ≤ δ) :
    ‖(hankel f N N).det - (hankel g N N).det‖ ≤ (N ! : ℝ) * N * (M + δ) ^ (N - 1) * δ := by
  have hs (i j : Fin N) : (i : ℕ) + j + 1 < 2 * N := by omega
  refine norm_det_sub_det_le (fun i j => ?_) (fun i j => ?_) fun i j => h _ (hs i j)
  · have := norm_add_le (f (i + j) - g (i + j)) (g (i + j))
    rw [sub_add_cancel] at this
    exact this.trans (by linarith [hg _ (hs i j), h _ (hs i j)])
  · exact (hg _ (hs i j)).trans (by linarith [(norm_nonneg _).trans (h _ (hs i j))])

/-- Dimension from responses known up to an error. When the measured responses `g` at
`0, …, 2 N - 2` are bounded by `M` and the norm of their Hankel determinant exceeds
`N! N (M + δ) ^ (N - 1) δ`, every model whose responses are within `δ` of `g` there has
dimension at least `N`. -/
theorem le_finrank_of_det_hankel_gt {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (U : Module.End 𝕜 V) (x : V) (l : V →ₗ[𝕜] 𝕜) (g : ℕ → 𝕜) {M δ : ℝ}
    (hg : ∀ m, m + 1 < 2 * N → ‖g m‖ ≤ M)
    (h : ∀ m, m + 1 < 2 * N → ‖l ((U ^ m) x) - g m‖ ≤ δ)
    (hdet : (N ! : ℝ) * N * (M + δ) ^ (N - 1) * δ < ‖(hankel g N N).det‖) :
    N ≤ Module.finrank 𝕜 V := by
  refine le_finrank_of_det_hankel_ne_zero U x l (fun m => l ((U ^ m) x)) (fun h0 => ?_)
    fun _ _ => rfl
  have hb := norm_det_hankel_sub_le hg h
  rw [h0, zero_sub, norm_neg] at hb
  exact absurd hdet (not_lt.mpr hb)

/-- A matrix within `1` of the identity in every absolute row sum has a nonzero determinant. -/
theorem det_ne_zero_of_sum_sub_one_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (h : ∀ i, ∑ j, ‖(A - 1) i j‖ < 1) : A.det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun i => ?_
  have hi := h i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Matrix.sub_apply, Matrix.one_apply_eq] at hi
  have hd := norm_sub_norm_le (1 : 𝕜) (1 - A i i)
  rw [norm_one, sub_sub_cancel, norm_sub_rev] at hd
  have hs : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ = ∑ j ∈ Finset.univ.erase i, ‖(A - 1) i j‖ :=
    Finset.sum_congr rfl fun j hj => by
      rw [Matrix.sub_apply, Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, sub_zero]
  rw [hs]
  linarith

/-- Let the entries of `B` lie within `δ` of those of `A`. If some `W` satisfies
`∑ j, ‖(W A - 1) i j‖ + N δ ∑ j, ‖W i j‖ < 1` in every row `i`, then `B` has a nonzero
determinant. -/
theorem det_ne_zero_of_approx_inverse {A B W : Matrix (Fin N) (Fin N) 𝕜} {δ : ℝ}
    (h : ∀ i j, ‖B i j - A i j‖ ≤ δ)
    (hW : ∀ i, ∑ j, ‖(W * A - 1) i j‖ + N * δ * ∑ j, ‖W i j‖ < 1) : B.det ≠ 0 := by
  have hWB : (W * B).det ≠ 0 := by
    refine det_ne_zero_of_sum_sub_one_lt fun i => lt_of_le_of_lt ?_ (hW i)
    have he (j : Fin N) : ‖(W * B - 1) i j‖ ≤ ‖(W * A - 1) i j‖ + δ * ∑ k, ‖W i k‖ := by
      have hsplit : W * B - 1 = (W * A - 1) + W * (B - A) := by rw [Matrix.mul_sub]; abel
      rw [hsplit, Matrix.add_apply]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, mul_comm, Matrix.sub_apply]
      exact mul_le_mul_of_nonneg_right (h k j) (norm_nonneg _)
    refine (Finset.sum_le_sum fun j _ => he j).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
  rw [Matrix.det_mul] at hWB
  exact right_ne_zero_of_mul hWB

/-- Dimension from responses known up to an error, by an approximate inverse. Let the measured
responses `g` at `0, …, 2 N - 2` lie within `δ` of those of a model, and let `W` satisfy
`∑ j, ‖(W H - 1) i j‖ + N δ ∑ j, ‖W i j‖ < 1` in every row, where `H` is the `N × N` Hankel
matrix of `g`. Then the model has dimension at least `N`. The matrix `W` need not be the exact
inverse. -/
theorem le_finrank_of_approx_inverse {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (U : Module.End 𝕜 V) (x : V) (l : V →ₗ[𝕜] 𝕜) (g : ℕ → 𝕜) {δ : ℝ}
    (h : ∀ m, m + 1 < 2 * N → ‖l ((U ^ m) x) - g m‖ ≤ δ) (W : Matrix (Fin N) (Fin N) 𝕜)
    (hW : ∀ i, ∑ j, ‖(W * hankel g N N - 1) i j‖ + N * δ * ∑ j, ‖W i j‖ < 1) :
    N ≤ Module.finrank 𝕜 V :=
  le_finrank_of_det_hankel_ne_zero U x l (fun m => l ((U ^ m) x))
    (det_ne_zero_of_approx_inverse (fun i j => h (i + j) (by omega)) hW) fun _ _ => rfl

/-- The sequence that is `1` at multiples of `N` and `0` elsewhere. -/
def comb (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (N : ℕ) : ℕ → 𝕜 := fun m => if N ∣ m then 1 else 0

/-- In each row of the Hankel matrix of `comb` exactly one entry is not zero. -/
theorem exists_forall_dvd_add_iff (a : Fin N) :
    ∃ k : Fin N, ∀ m : Fin N, N ∣ (a : ℕ) + m ↔ m = k := by
  have hN : 0 < N := a.pos
  refine ⟨⟨(N - a) % N, Nat.mod_lt _ hN⟩, fun m => ?_⟩
  rw [Fin.ext_iff]
  change _ ↔ (m : ℕ) = (N - a) % N
  rcases Nat.eq_zero_or_pos (a : ℕ) with ha | ha
  · rw [ha, Nat.zero_add, Nat.sub_zero, Nat.mod_self]
    exact ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd m.isLt, fun hm => hm ▸ dvd_zero _⟩
  · have hm := m.isLt
    have ha' := a.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro hd
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
      omega
    · intro h
      rw [h, Nat.add_sub_cancel' ha'.le]

/-- The Hankel matrix of `comb` is its own inverse. -/
theorem hankel_comb_mul_self : hankel (comb 𝕜 N) N N * hankel (comb 𝕜 N) N N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  obtain ⟨k, hk⟩ := exists_forall_dvd_add_iff i
  obtain ⟨k', hk'⟩ := exists_forall_dvd_add_iff k
  have hij : N ∣ (k : ℕ) + j ↔ i = j := by
    have hi := (hk' i).1 (by rw [Nat.add_comm]; exact (hk k).2 rfl)
    rw [hk' j, ← hi, eq_comm]
  rw [Finset.sum_eq_single k]
  · simp [hankel_apply, comb, hk k, hij]
  · intro m _ hm
    simp [hankel_apply, comb, hk m, hm]
  · simp

/-- Every model whose responses at `0, …, 2 N - 2` lie within `δ < 1 / N` of `comb` has
dimension at least `N`. The determinant condition of `le_finrank_of_det_hankel_gt` asks for
`N! N (1 + δ) ^ (N - 1) δ < 1` here. -/
theorem le_finrank_of_near_comb {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (U : Module.End 𝕜 V) (x : V) (l : V →ₗ[𝕜] 𝕜) {δ : ℝ}
    (hδ : N * δ < 1) (h : ∀ m, m + 1 < 2 * N → ‖l ((U ^ m) x) - comb 𝕜 N m‖ ≤ δ) :
    N ≤ Module.finrank 𝕜 V := by
  refine le_finrank_of_approx_inverse U x l _ h (hankel (comb 𝕜 N) N N) fun i => ?_
  have hrow : ∑ j, ‖hankel (comb 𝕜 N) N N i j‖ = 1 := by
    obtain ⟨k, hk⟩ := exists_forall_dvd_add_iff i
    rw [Finset.sum_eq_single k]
    · simp [hankel_apply, comb, hk k]
    · intro m _ hm
      simp [hankel_apply, comb, hk m, hm]
    · simp
  rw [hankel_comb_mul_self, sub_self, hrow, mul_one]
  simpa using hδ

end Margin

end SKEFTHawking.ResponseSequenceDimension
