import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.Matrix.Kronecker
import SKEFTHawking.QuantumNetwork.NamedChannels

/-!
# A bond-dimension bound from two-point correlations

`ρ` is a matrix on `A ⊗ B`, with `A` and `B` finite dimensional, and `Aᵢ`, `Bⱼ` are finitely many
observables on the two sides. The connected correlation matrix is
`Cᵢⱼ = tr(ρ Aᵢ⊗Bⱼ) - tr(ρ Aᵢ⊗1) tr(ρ 1⊗Bⱼ)`.

* `rank_corr_add_one_le`, `rank_corr_le`: if `ρ` has trace one and is a sum of `r` product terms
  `X_k ⊗ Y_k`, then `rank C ≤ r - 1`. So `rank C + 1` is a lower bound on the number of product
  terms.
* `rank_corr_pureState_le`: a normalized pure state of Schmidt rank at most `χ` across the cut has
  `rank C ≤ χ² - 1`. So `rank C ≥ χ²` implies Schmidt rank larger than `χ`
  (`lt_rank_of_sq_le_rank_corr`). For a product state `C = 0` (`corr_kronecker`,
  `corr_pureState_eq_zero`).
* `rank_corr_pureState_mul_le`: the same bound for amplitudes given as a matrix product `L * R` with
  any finite inner index, for example the product of several bonds.
* `le_norm_corr_sub_corr`: if `C` is bounded below by `σ` on a subspace of dimension `χ²`, its
  distance in operator norm to the correlation matrix of any normalized pure state of Schmidt rank
  at most `χ` is at least `σ`.
* `singularValues_corr_le_norm_sub`: the same distance is at least the `χ²`-th largest singular
  value of `C`. This value is zero when `χ²` exceeds the number of columns of `C`, and the bound
  then says nothing.
* `corr_bell`, `rank_corr_bell`: for the maximally entangled qubit pair with the three Pauli
  matrices on each side, `rank C = 3 = 2² - 1`, so the rank bound is attained. The correlation
  matrix of every normalized pure state of Schmidt rank at most one is at distance exactly one from
  it, in operator norm (`norm_corr_bell_sub`).
* `corr_classical`, `rank_corr_classical`: a separable mixed state of two qubits with `C ≠ 0`.

For normalized pure states this is a lower bound on the bond dimension across the one given cut. It
is not a bound on the run time of any algorithm. For mixed states a nonzero correlation rank does
not certify entanglement, as the last example shows. The observables need not be Hermitian, and
positivity of `ρ` is not used.

This is standard linear algebra, related to the bond dimension witnesses of M. Navascués and
T. Vértesi, Quantum 2, 50 (2018). No novelty is claimed.
-/

namespace SKEFTHawking.QuantumNetwork.CorrelationRankWitness

open Matrix
open scoped Kronecker

variable {a b ι κ γ : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-! ## The correlation matrix and its rank -/

/-- The connected correlation matrix `Cᵢⱼ = tr(ρ Aᵢ⊗Bⱼ) - tr(ρ Aᵢ⊗1) tr(ρ 1⊗Bⱼ)`. -/
def corr (ρ : Matrix (a × b) (a × b) ℂ) (A : ι → Matrix a a ℂ) (B : κ → Matrix b b ℂ) :
    Matrix ι κ ℂ :=
  Matrix.of fun i j => (ρ * (A i ⊗ₖ B j)).trace - (ρ * (A i ⊗ₖ 1)).trace * (ρ * (1 ⊗ₖ B j)).trace

/-- If `t · s = 1`, the matrix `1 - s tᵀ` is singular: it kills `s`. -/
theorem rank_one_sub_vecMulVec_lt [Fintype γ] [DecidableEq γ] {s t : γ → ℂ} (h : t ⬝ᵥ s = 1) :
    (1 - vecMulVec s t).rank < Fintype.card γ := by
  have hs : s ≠ 0 := by rintro rfl; simp at h
  have h0 : (1 - vecMulVec s t) *ᵥ s = 0 := by
    rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, h]
    simp
  refine lt_of_le_of_ne (rank_le_card_width _) fun hr => ?_
  have hsurj := mulVec_surjective_iff_rank_eq_card.2 hr
  have hinj : Function.Injective (1 - vecMulVec s t).mulVecLin :=
    LinearMap.injective_iff_surjective.2 hsurj
  exact hs (hinj (h0.trans (mulVec_zero _).symm))

/-- The correlation matrix of a sum of product terms, as a product of three matrices. -/
theorem corr_eq_mul [Fintype γ] [DecidableEq γ] {ρ : Matrix (a × b) (a × b) ℂ}
    (X : γ → Matrix a a ℂ) (Y : γ → Matrix b b ℂ) (hρ : ρ = ∑ k, X k ⊗ₖ Y k)
    (A : ι → Matrix a a ℂ) (B : κ → Matrix b b ℂ) :
    corr ρ A B = (Matrix.of fun i k => (X k * A i).trace) *
      (1 - vecMulVec (fun k => (Y k).trace) fun k => (X k).trace) *
        (Matrix.of fun k j => (Y k * B j).trace) := by
  have key : ∀ (M : Matrix a a ℂ) (N : Matrix b b ℂ),
      (ρ * (M ⊗ₖ N)).trace = ∑ k, (X k * M).trace * (Y k * N).trace := fun M N => by
    rw [hρ, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [← mul_kronecker_mul, trace_kronecker]
  ext i j
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul]
  simp only [corr, of_apply, key, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
    vecMulVec_apply, mulVec, vecMul, dotProduct]

/-- **Correlation rank bound.** If `ρ` has trace one and is a sum of product terms `X_k ⊗ Y_k` over
a finite index type `γ`, then `rank C + 1 ≤ |γ|`: `rank C + 1` is a lower bound on the number of
product terms. -/
theorem rank_corr_add_one_le [Fintype γ] [Fintype κ] {ρ : Matrix (a × b) (a × b) ℂ}
    (X : γ → Matrix a a ℂ) (Y : γ → Matrix b b ℂ) (hρ : ρ = ∑ k, X k ⊗ₖ Y k) (ht : ρ.trace = 1)
    (A : ι → Matrix a a ℂ) (B : κ → Matrix b b ℂ) :
    (corr ρ A B).rank + 1 ≤ Fintype.card γ := by
  classical
  have h1 : (fun k => (X k).trace) ⬝ᵥ (fun k => (Y k).trace) = 1 := by
    rw [← ht, hρ, trace_sum]
    exact Finset.sum_congr rfl fun k _ => (trace_kronecker _ _).symm
  rw [corr_eq_mul X Y hρ]
  exact ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans_lt
    (rank_one_sub_vecMulVec_lt h1)

/-- **Correlation rank bound**, with `r` product terms: `rank C ≤ r - 1`. -/
theorem rank_corr_le [Fintype κ] {r : ℕ} {ρ : Matrix (a × b) (a × b) ℂ}
    (X : Fin r → Matrix a a ℂ) (Y : Fin r → Matrix b b ℂ) (hρ : ρ = ∑ k, X k ⊗ₖ Y k)
    (ht : ρ.trace = 1) (A : ι → Matrix a a ℂ) (B : κ → Matrix b b ℂ) :
    (corr ρ A B).rank ≤ r - 1 := by
  have h := rank_corr_add_one_le X Y hρ ht A B
  rw [Fintype.card_fin] at h
  omega

/-- A product state has no connected correlations. -/
theorem corr_kronecker {X : Matrix a a ℂ} {Y : Matrix b b ℂ} (ht : (X ⊗ₖ Y).trace = 1)
    (A : ι → Matrix a a ℂ) (B : κ → Matrix b b ℂ) : corr (X ⊗ₖ Y) A B = 0 := by
  rw [trace_kronecker] at ht
  ext i j
  simp only [corr, of_apply, ← mul_kronecker_mul, trace_kronecker, Matrix.mul_one,
    Matrix.zero_apply]
  linear_combination -((X * A i).trace * (Y * B j).trace) * ht

/-! ## Pure states -/

/-- The matrix `|ψ⟩⟨ψ|` of a vector `ψ` in `A ⊗ B`, written as an `a × b` matrix of amplitudes. The
Schmidt rank of `ψ` across the cut is the rank of this matrix. No normalization is assumed. -/
def pureState (ψ : Matrix a b ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun p q => ψ p.1 p.2 * star (ψ q.1 q.2)

omit [Fintype a] [DecidableEq a] [DecidableEq b] in
/-- Rank factorization: a matrix of rank `r` is a product through `Fin r`. -/
theorem exists_eq_mul_rank (ψ : Matrix a b ℂ) :
    ∃ (L : Matrix a (Fin ψ.rank) ℂ) (R : Matrix (Fin ψ.rank) b ℂ), ψ = L * R := by
  classical
  let W := LinearMap.range ψ.mulVecLin
  let e : Module.Basis (Fin ψ.rank) ℂ W :=
    Module.finBasisOfFinrankEq ℂ W (finrank_range_mulVecLin ψ)
  let c : b → W := fun j => ⟨ψ.col j, ⟨Pi.single j 1, mulVec_single_one ψ j⟩⟩
  refine ⟨Matrix.of fun i k => (e k : a → ℂ) i, Matrix.of fun k j => e.repr (c j) k, ?_⟩
  ext i j
  have h := congrArg (fun w : W => (w : a → ℂ) i) (e.sum_repr (c j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    c, col_apply] at h
  rw [Matrix.mul_apply, ← h]
  exact Finset.sum_congr rfl fun k _ =>
    show _ = (e k : a → ℂ) i * e.repr (c j) k from mul_comm _ _

omit [Fintype a] [DecidableEq a] [DecidableEq b] in
/-- `|ψ⟩⟨ψ|` is a sum of `r²` product terms if `ψ` has Schmidt rank `r`. No normalization is
assumed. -/
theorem pureState_eq_sum (ψ : Matrix a b ℂ) :
    ∃ (X : Fin ψ.rank × Fin ψ.rank → Matrix a a ℂ) (Y : Fin ψ.rank × Fin ψ.rank → Matrix b b ℂ),
      pureState ψ = ∑ k, X k ⊗ₖ Y k := by
  obtain ⟨L, R, h⟩ := exists_eq_mul_rank ψ
  refine ⟨fun k => vecMulVec (fun i => L i k.1) fun i => star (L i k.2),
    fun k => vecMulVec (R k.1) fun j => star (R k.2 j), ?_⟩
  ext p q
  have h' : ∀ i j, ψ i j = ∑ k, L i k * R k j := fun i j =>
    (congrFun (congrFun h i) j).trans Matrix.mul_apply
  simp only [pureState, of_apply, Matrix.sum_apply, kroneckerMap_apply, vecMulVec_apply, h',
    star_sum, Finset.sum_mul_sum, Fintype.sum_prod_type, star_mul']
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **Schmidt rank bound.** For a normalized pure state, `rank C + 1` is at most the square of the
Schmidt rank. -/
theorem rank_corr_pureState_add_one_le [Fintype κ] {ψ : Matrix a b ℂ}
    (ht : (pureState ψ).trace = 1) (A : ι → Matrix a a ℂ) (B : κ → Matrix b b ℂ) :
    (corr (pureState ψ) A B).rank + 1 ≤ ψ.rank ^ 2 := by
  obtain ⟨X, Y, h⟩ := pureState_eq_sum ψ
  simpa [sq] using rank_corr_add_one_le X Y h ht A B

/-- **Schmidt rank bound.** A normalized pure state of Schmidt rank at most `χ` across the cut has
`rank C ≤ χ² - 1`. -/
theorem rank_corr_pureState_le [Fintype κ] {ψ : Matrix a b ℂ} (ht : (pureState ψ).trace = 1) {χ : ℕ}
    (hχ : ψ.rank ≤ χ) (A : ι → Matrix a a ℂ) (B : κ → Matrix b b ℂ) :
    (corr (pureState ψ) A B).rank ≤ χ ^ 2 - 1 := by
  have h := rank_corr_pureState_add_one_le ht A B
  have := Nat.pow_le_pow_left hχ 2
  omega

/-- **Bond dimension bound for a matrix product.** If the amplitudes of a normalized pure state are
a matrix product `L * R` with inner index `γ`, then `rank C ≤ |γ|² - 1`. If the cut runs through
several bonds, `γ` is the product of their index types and `|γ|` the product of their dimensions. -/
theorem rank_corr_pureState_mul_le [Fintype κ] [Fintype γ] {L : Matrix a γ ℂ} {R : Matrix γ b ℂ}
    (ht : (pureState (L * R)).trace = 1) (A : ι → Matrix a a ℂ) (B : κ → Matrix b b ℂ) :
    (corr (pureState (L * R)) A B).rank ≤ Fintype.card γ ^ 2 - 1 :=
  rank_corr_pureState_le ht ((rank_mul_le_left L R).trans (rank_le_card_width L)) A B

/-- **Bond dimension witness.** If the correlation matrix of a normalized pure state has rank at
least `χ²`, its Schmidt rank across the cut is larger than `χ`. This is a lower bound on the bond
dimension across this one cut, not on run time. -/
theorem lt_rank_of_sq_le_rank_corr [Fintype κ] {ψ : Matrix a b ℂ} (ht : (pureState ψ).trace = 1)
    {χ : ℕ} {A : ι → Matrix a a ℂ} {B : κ → Matrix b b ℂ}
    (h : χ ^ 2 ≤ (corr (pureState ψ) A B).rank) : χ < ψ.rank :=
  lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (h.trans_lt (rank_corr_pureState_add_one_le ht A B))

/-- A normalized pure state of Schmidt rank at most one has `C = 0`. -/
theorem corr_pureState_eq_zero {ψ : Matrix a b ℂ} (ht : (pureState ψ).trace = 1) (hχ : ψ.rank ≤ 1)
    (A : ι → Matrix a a ℂ) (B : κ → Matrix b b ℂ) : corr (pureState ψ) A B = 0 := by
  ext i j
  have h := rank_corr_pureState_le ht hχ (fun _ : Unit => A i) (fun _ : Unit => B j)
  by_contra hne
  have hdet : (corr (pureState ψ) (fun _ : Unit => A i) fun _ : Unit => B j).det ≠ 0 := by
    rw [det_unique]
    exact hne
  rw [rank_of_det_ne_zero hdet] at h
  simp at h

/-! ## Operator norm versions -/

section Norm

open scoped Matrix.Norms.L2Operator

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- If `C` is bounded below by `σ` on a subspace of dimension larger than `rank C'`, then
`σ ≤ ‖C - C'‖` in operator norm. -/
theorem le_norm_sub_of_rank_lt {C C' : Matrix ι κ ℂ} {V : Submodule ℂ (EuclideanSpace ℂ κ)} {σ : ℝ}
    (hV : C'.rank < Module.finrank ℂ V) (hσ : ∀ v ∈ V, σ * ‖v‖ ≤ ‖toEuclideanLin C v‖) :
    σ ≤ ‖C - C'‖ := by
  by_contra! hlt
  let g : V →ₗ[ℂ] ι → ℂ :=
    C'.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℂ (κ → ℂ)).toLinearMap ∘ₗ V.subtype
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun v hv => ?_
    by_contra hne
    have hv0 : 0 < ‖(v : EuclideanSpace ℂ κ)‖ := by simpa using hne
    have hv' : C' *ᵥ (v : EuclideanSpace ℂ κ).ofLp = 0 := hv
    have h1 := l2_opNorm_mulVec (C - C') (v : EuclideanSpace ℂ κ).ofLp
    rw [sub_mulVec, hv', sub_zero] at h1
    have h2 := (hσ v v.2).trans h1
    exact absurd h2 (not_le.2 (mul_lt_mul_of_pos_right hlt hv0))
  have h1 := LinearMap.finrank_range_of_inj hinj
  have h2 := Submodule.finrank_mono (LinearMap.range_comp_le_range
    ((WithLp.linearEquiv 2 ℂ (κ → ℂ)).toLinearMap ∘ₗ V.subtype) C'.mulVecLin)
  rw [finrank_range_mulVecLin] at h2
  exact absurd (h1.symm.le.trans h2) (not_le.2 hV)

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- `C` is bounded below by its singular value number `n`, counted from zero, on a subspace of
dimension `n + 1`. -/
theorem exists_subspace_singularValues (C : Matrix ι κ ℂ) {n : ℕ} (hn : n < Fintype.card κ) :
    ∃ V : Submodule ℂ (EuclideanSpace ℂ κ), Module.finrank ℂ V = n + 1 ∧
      ∀ v ∈ V, (toEuclideanLin C).singularValues n * ‖v‖ ≤ ‖toEuclideanLin C v‖ := by
  set T := toEuclideanLin C
  have hd : Module.finrank ℂ (EuclideanSpace ℂ κ) = Fintype.card κ := finrank_euclideanSpace
  have hT := T.isSymmetric_adjoint_comp_self
  let e := hT.eigenvectorBasis hd
  let f : Fin (n + 1) → Fin (Fintype.card κ) := Fin.castLE hn
  have hf : Function.Injective f := Fin.castLE_injective hn
  refine ⟨Submodule.span ℂ (Set.range (e ∘ f)), ?_, fun v hv => ?_⟩
  · rw [finrank_span_eq_card (e.orthonormal.linearIndependent.comp f hf), Fintype.card_fin]
  have hz : ∀ i : Fin (Fintype.card κ), n < i → inner ℂ (e i) v = 0 := fun i hi => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      refine e.orthonormal.2 fun h => ?_
      have h1 : (i : ℕ) = k := congrArg Fin.val h
      omega
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hsq : ‖T v‖ ^ 2 =
      ∑ i : Fin (Fintype.card κ), T.singularValues i ^ 2 * ‖inner ℂ (e i) v‖ ^ 2 := by
    have h1 : ((‖T v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v ((LinearMap.adjoint T ∘ₗ T) v) := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp
    have h2 : inner ℂ v ((LinearMap.adjoint T ∘ₗ T) v) =
        ((∑ i : Fin (Fintype.card κ), T.singularValues i ^ 2 * ‖inner ℂ (e i) v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← e.sum_inner_mul_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hT, hT.apply_eigenvectorBasis, inner_smul_left, ← T.sq_singularValues_fin hd,
        ← inner_conj_symm v (e i)]
      have h3 := Complex.conj_mul' (inner ℂ (e i) v)
      simp only [e, Complex.coe_algebraMap, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofReal_pow, map_pow] at h3 ⊢
      linear_combination ((T.singularValues i : ℂ)) ^ 2 * h3
    exact_mod_cast h1.trans h2
  have hs0 := T.singularValues_nonneg n
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, hsq, ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_or_gt (i : ℕ) n with hi | hi
  · gcongr
    exact T.singularValues_antitone hi
  · rw [hz i hi]; simp

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- The lower bound half of the Eckart-Young theorem in operator norm: the distance from `C` to a
matrix of rank at most `n` is at least the singular value number `n` of `C`, counted from zero. The
singular value is zero when `n` is at least the number of columns, and the bound then says
nothing. -/
theorem singularValues_le_norm_sub {C C' : Matrix ι κ ℂ} {n : ℕ} (h : C'.rank ≤ n) :
    (toEuclideanLin C).singularValues n ≤ ‖C - C'‖ := by
  rcases lt_or_ge n (Fintype.card κ) with hn | hn
  · obtain ⟨V, hV, hσ⟩ := exists_subspace_singularValues C hn
    exact le_norm_sub_of_rank_lt (by omega) hσ
  · rw [LinearMap.singularValues_of_finrank_le _ (by simpa using hn)]
    exact norm_nonneg _

/-- **Robust bond dimension bound.** Let `φ` be a normalized pure state of Schmidt rank at most `χ`.
If the correlation matrix of `ρ` is bounded below by `σ` on a subspace of dimension `χ²`, then it
differs from that of `φ` by at least `σ` in operator norm. Here `ρ` is any matrix, for example
`pureState ψ`. -/
theorem le_norm_corr_sub_corr {ρ : Matrix (a × b) (a × b) ℂ} {φ : Matrix a b ℂ}
    (ht : (pureState φ).trace = 1) {χ : ℕ} (hχ : φ.rank ≤ χ) (A : ι → Matrix a a ℂ)
    (B : κ → Matrix b b ℂ) {V : Submodule ℂ (EuclideanSpace ℂ κ)} (hV : Module.finrank ℂ V = χ ^ 2)
    {σ : ℝ} (hσ : ∀ v ∈ V, σ * ‖v‖ ≤ ‖toEuclideanLin (corr ρ A B) v‖) :
    σ ≤ ‖corr ρ A B - corr (pureState φ) A B‖ := by
  refine le_norm_sub_of_rank_lt ?_ hσ
  rw [hV]
  exact (rank_corr_pureState_add_one_le ht A B).trans (Nat.pow_le_pow_left hχ 2)

/-- **Robust bond dimension bound, singular value form.** The correlation matrix of `ρ` differs from
that of any normalized pure state of Schmidt rank at most `χ` by at least its `χ²`-th largest
singular value (number `χ² - 1`, counted from zero). This value is zero when `χ²` exceeds the number
of columns, and the bound then says nothing. -/
theorem singularValues_corr_le_norm_sub (ρ : Matrix (a × b) (a × b) ℂ) {φ : Matrix a b ℂ}
    (ht : (pureState φ).trace = 1) {χ : ℕ} (hχ : φ.rank ≤ χ) (A : ι → Matrix a a ℂ)
    (B : κ → Matrix b b ℂ) :
    (toEuclideanLin (corr ρ A B)).singularValues (χ ^ 2 - 1) ≤
      ‖corr ρ A B - corr (pureState φ) A B‖ :=
  singularValues_le_norm_sub (rank_corr_pureState_le ht hχ A B)

end Norm

/-! ## Controls -/

/-- The three Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliY, pauliZ]

/-- The maximally entangled qubit pair `(|00⟩ + |11⟩)/√2`, as a matrix of amplitudes. -/
noncomputable def bell : Matrix (Fin 2) (Fin 2) ℂ := ((√2 : ℝ) : ℂ)⁻¹ • 1

/-- The entries of the maximally entangled pair. -/
theorem pureState_bell_apply (p q : Fin 2 × Fin 2) :
    pureState bell p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 / 2 else 0 := by
  have h : (((√2 : ℝ) : ℂ))⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;>
    simp [pureState, bell, Matrix.one_apply, h1, h2, h]

/-- The maximally entangled pair is normalized. -/
theorem trace_pureState_bell : (pureState bell).trace = 1 := by
  simp [trace, pureState_bell_apply, Fintype.sum_prod_type]

/-- The maximally entangled pair has Schmidt rank two. -/
theorem rank_bell : bell.rank = 2 := by
  rw [rank_of_det_ne_zero, Fintype.card_fin]
  simp [bell]

/-- The Pauli correlation matrix of the maximally entangled pair is `diag(1, -1, 1)`. -/
theorem corr_bell : corr (pureState bell) pauli pauli = diagonal ![1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corr, pauli, pauliX, pauliY, pauliZ, trace, Matrix.mul_apply, pureState_bell_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

/-- `pureState bell` is the maximally entangled state `maxEntangled 2` of the Choi modules. -/
theorem pureState_bell_eq_maxEntangled : pureState bell = maxEntangled 2 := by
  ext p q
  rw [pureState_bell_apply]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;>
    simp [maxEntangled, omegaVec, Matrix.mul_apply, h1, h2]

/-- **The bound is attained.** The maximally entangled pair has Schmidt rank `2` and Pauli
correlation rank `3 = 2² - 1`. -/
theorem rank_corr_bell : (corr (pureState bell) pauli pauli).rank = bell.rank ^ 2 - 1 := by
  rw [rank_bell, corr_bell, rank_of_det_ne_zero]
  · simp
  · simp [det_diagonal, Fin.prod_univ_three]

open scoped Matrix.Norms.L2Operator in
/-- **Control for the norm bound.** The Pauli correlation matrix of the maximally entangled pair is
at distance exactly one, in operator norm, from that of every normalized pure state of Schmidt rank
at most one. So the lower bound `le_norm_corr_sub_corr` is attained here, with `σ = 1`. The
matrix of `φ` is zero, so the distance is the norm of the matrix of the maximally entangled pair. -/
theorem norm_corr_bell_sub {φ : Matrix (Fin 2) (Fin 2) ℂ} (ht : (pureState φ).trace = 1)
    (hφ : φ.rank ≤ 1) :
    ‖corr (pureState bell) pauli pauli - corr (pureState φ) pauli pauli‖ = 1 := by
  refine le_antisymm ?_ (le_norm_corr_sub_corr ht hφ pauli pauli
    (V := Submodule.span ℂ {EuclideanSpace.single (0 : Fin 3) (1 : ℂ)}) ?_ fun v hv => ?_)
  · rw [corr_pureState_eq_zero ht hφ, sub_zero, corr_bell, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i <;> simp
  · rw [finrank_span_singleton (by simp), one_pow]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have h : toEuclideanLin (corr (pureState bell) pauli pauli)
        (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) = EuclideanSpace.single 0 1 := by
      ext i
      rw [corr_bell]
      fin_cases i <;> simp
    rw [map_smul, h, one_mul]

/-- The state `(|00⟩⟨00| + |11⟩⟨11|)/2`, an equal mixture of two product states. -/
noncomputable def classicalPair : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ k : Fin 2, ((1 / 2 : ℂ) • single k k 1) ⊗ₖ single k k 1

/-- The mixture has trace one. -/
theorem trace_classicalPair : classicalPair.trace = 1 := by
  simp [classicalPair, trace_kronecker]
  norm_num

/-- The Pauli correlation matrix of the mixture is `diag(0, 0, 1)`. -/
theorem corr_classical : corr classicalPair pauli pauli = diagonal ![0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corr, classicalPair, pauli, pauliX, pauliY, pauliZ, trace, Matrix.mul_apply, single_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- **Mixed states.** The separable state `classicalPair` has two product terms and correlation rank
`1 = 2 - 1`. A normalized pure state with this correlation rank would have Schmidt rank at least two
(`lt_rank_of_sq_le_rank_corr` with `χ = 1`). For mixed states a nonzero correlation rank does not
certify entanglement. -/
theorem rank_corr_classical : (corr classicalPair pauli pauli).rank = 1 := by
  refine le_antisymm (rank_corr_le _ _ rfl trace_classicalPair pauli pauli) ?_
  rw [Nat.one_le_iff_ne_zero, corr_classical, rank_diagonal]
  exact (Fintype.card_pos_iff.2 ⟨⟨2, by simp⟩⟩).ne'

end SKEFTHawking.QuantumNetwork.CorrelationRankWitness
