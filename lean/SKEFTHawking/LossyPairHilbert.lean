import SKEFTHawking.LossyPairFock
import SKEFTHawking.QuantumNetwork.TraceNormCongruence

/-!
# The Hawking pair after loss, in Fock space

A two-mode squeezed vacuum with `t = tanh r` loses the fraction `δ` of the quanta of mode 1 to an
environment in its vacuum, after the pair is made. In Fock space the loss acts by the Kraus
operators `A_k |n⟩ = √(C(n,k) (1 - δ)^(n-k) δ^k) |n - k⟩`. For the state
truncated to `n < N` and normalised, this file bounds the trace norm of the partial transpose from
both sides for every `N` and shows that it converges to `1 / ν₋` as `N → ∞`, with `ν₋` the smaller
symplectic eigenvalue `LossyPairEntanglement.nuMinus r δ 0` of the partially transposed covariance
matrix. So the covariance matrix formula for the logarithmic negativity is the limit of the values
of `QuantumNetwork.logNegB`. The operator on the infinite dimensional Fock space is not defined
here.

The route is the standard one. The partial transpose conserves the sum `s` of the two occupation
numbers, and its block at `s` is the `s`-th symmetric power, in the normalised occupation basis, of
the matrix `!![0, q; q, p]` with `q = t √(1 - δ)` and `p = t² δ`.

* `symPow_mul`, `symPow_transpose`, `symPow_diagonal`: symmetric powers of `2 × 2` matrices.
* `traceNorm_symPow`: their trace norm for symmetric matrices, from trace and determinant.
* `lossyBlock_eq_symPow`, `traceNorm_lossyBlock`: every block of the partial transpose, exactly.
* `hasSum_traceNorm_lossyBlock`: the complete blocks, with the normalisation `1 - t²`, sum to
  `1 / ν₋`.
* `ptB_lossyPair_apply`: the matrix elements of these blocks, derived from the loss channel.
* `le_traceNorm_ptB_lossyPair`, `traceNorm_ptB_lossyPair_le`: bounds for every Fock cutoff `N`.
* `tendsto_logNegB_lossyPair`: the logarithmic negativity converges to `lossyLogNeg r δ 0`.

This is standard Gaussian quantum information (Vidal and Werner 2002; Weedbrook et al. 2012) and no
novelty is claimed. Loss acts on one mode only. An environment of nonzero occupation is not treated.
-/

namespace SKEFTHawking.LossyPairHilbert

open Matrix Filter Topology
open SKEFTHawking.QuantumNetwork SKEFTHawking.LossyPairEntanglement SKEFTHawking.LossyPairFock
open scoped ComplexOrder Kronecker

noncomputable section

/-! ## Symmetric powers of `2 × 2` matrices -/

/-- Coefficient of `x^b y^(s-b)` in `(M₀₀ x + M₀₁ y)^a (M₁₀ x + M₁₁ y)^(s-a)`, read off at
`y = 1`. -/
def symPowCoeff (s : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℕ) : ℝ :=
  ((Polynomial.C (M 0 0) * Polynomial.X + Polynomial.C (M 0 1)) ^ a *
    (Polynomial.C (M 1 0) * Polynomial.X + Polynomial.C (M 1 1)) ^ (s - a)).coeff b

/-- The `s`-th symmetric power of `M` in the normalised occupation basis
`√C(s,a) x^a y^(s-a)`, `a = 0, …, s`. -/
def symPow (s : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  Matrix.of fun a b => √(s.choose a) * symPowCoeff s M a b / √(s.choose b)

private theorem coeff_linear_pow (a b : ℝ) (n k : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n).coeff k =
      n.choose k * a ^ k * b ^ (n - k) := by
  have h : ∀ m, (Polynomial.C a * Polynomial.X) ^ m * Polynomial.C b ^ (n - m) *
      ((n.choose m : ℕ) : Polynomial ℝ) =
      Polynomial.C (n.choose m * a ^ m * b ^ (n - m)) * Polynomial.X ^ m := fun m => by
    simp only [map_mul, map_pow, map_natCast, mul_pow]; ring
  rw [add_pow, Finset.sum_congr rfl fun m _ => h m, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp

private theorem sum_symPowCoeff_one (s : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) {a : ℕ} (ha : a ≤ s)
    (x : ℝ) : ∑ i : Fin (s + 1), symPowCoeff s M a i * x ^ (i : ℕ) =
      (M 0 0 * x + M 0 1) ^ a * (M 1 0 * x + M 1 1) ^ (s - a) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => symPowCoeff s M a i * x ^ i)]
  unfold symPowCoeff
  rw [← Polynomial.eval_eq_sum_range']
  · simp
  · refine Nat.lt_succ_of_le (Polynomial.natDegree_mul_le.trans ?_)
    have h1 := Polynomial.natDegree_pow_le_of_le a
      (Polynomial.natDegree_linear_le (a := M 0 0) (b := M 0 1))
    have h2 := Polynomial.natDegree_pow_le_of_le (s - a)
      (Polynomial.natDegree_linear_le (a := M 1 0) (b := M 1 1))
    omega

private theorem sum_symPowCoeff (s : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) {a : ℕ} (ha : a ≤ s)
    (x y : ℝ) : ∑ i : Fin (s + 1), symPowCoeff s M a i * (x ^ (i : ℕ) * y ^ (s - (i : ℕ))) =
      (M 0 0 * x + M 0 1 * y) ^ a * (M 1 0 * x + M 1 1 * y) ^ (s - a) := by
  have hcl : Continuous fun y : ℝ =>
      ∑ i : Fin (s + 1), symPowCoeff s M a i * (x ^ (i : ℕ) * y ^ (s - (i : ℕ))) := by fun_prop
  have hcr : Continuous fun y : ℝ =>
      (M 0 0 * x + M 0 1 * y) ^ a * (M 1 0 * x + M 1 1 * y) ^ (s - a) := by fun_prop
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hcl hcr
    fun y hy => ?_) y
  have hy0 : y ≠ 0 := hy
  have h := sum_symPowCoeff_one s M ha (x / y)
  have h1 : M 0 0 * x + M 0 1 * y = y * (M 0 0 * (x / y) + M 0 1) := by field_simp
  have h2 : M 1 0 * x + M 1 1 * y = y * (M 1 0 * (x / y) + M 1 1) := by field_simp
  have h3 : y ^ s = y ^ a * y ^ (s - a) := by rw [← pow_add]; congr 1; omega
  rw [h1, h2, mul_pow, mul_pow, mul_mul_mul_comm, ← h3, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : y ^ s = y ^ (i : ℕ) * y ^ (s - (i : ℕ)) := by
    rw [← pow_add]; congr 1; have := i.2; omega
  rw [h4, div_pow]
  field_simp

private theorem coeff_unique {s : ℕ} {c d : Fin (s + 1) → ℝ}
    (h : ∀ x : ℝ, ∑ i, c i * x ^ (i : ℕ) = ∑ i, d i * x ^ (i : ℕ)) : c = d := by
  have hp : ∑ i, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) =
      ∑ i, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ) :=
    Polynomial.funext fun x => by simpa [Polynomial.eval_finsetSum] using h x
  funext j
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj] using
    congrArg (fun p : Polynomial ℝ => p.coeff j) hp

private theorem symPowCoeff_mul (s : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℝ) (a c : Fin (s + 1)) :
    symPowCoeff s (M * N) a c =
      ∑ b : Fin (s + 1), symPowCoeff s M a b * symPowCoeff s N b c := by
  refine congrFun (coeff_unique (c := fun c : Fin (s + 1) => symPowCoeff s (M * N) a c)
    (d := fun c : Fin (s + 1) => ∑ b : Fin (s + 1), symPowCoeff s M a b * symPowCoeff s N b c)
    fun x => ?_) c
  have ha : (a : ℕ) ≤ s := Nat.lt_succ_iff.mp a.2
  rw [sum_symPowCoeff_one s _ ha]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ b : Fin (s + 1), ∑ c : Fin (s + 1),
      symPowCoeff s M a b * symPowCoeff s N b c * x ^ (c : ℕ) =
      symPowCoeff s M a b *
        ((N 0 0 * x + N 0 1) ^ (b : ℕ) * (N 1 0 * x + N 1 1) ^ (s - (b : ℕ))) := fun b => by
    rw [← sum_symPowCoeff_one s N (Nat.lt_succ_iff.mp b.2), Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [Finset.sum_congr rfl fun b _ => h b, sum_symPowCoeff s M ha]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  congr 2 <;> ring

private theorem sum_choose_fin (s : ℕ) (x y : ℝ) :
    ∑ a : Fin (s + 1), (s.choose a : ℝ) * (x ^ (a : ℕ) * y ^ (s - (a : ℕ))) = (x + y) ^ s := by
  rw [Fin.sum_univ_eq_sum_range (fun a => (s.choose a : ℝ) * (x ^ a * y ^ (s - a))), add_pow]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem choose_mul_symPowCoeff (s : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (a b : Fin (s + 1)) :
    (s.choose a : ℝ) * symPowCoeff s M a b = s.choose b * symPowCoeff s Mᵀ b a := by
  refine congrFun (coeff_unique
    (c := fun b : Fin (s + 1) => (s.choose a : ℝ) * symPowCoeff s M a b)
    (d := fun b : Fin (s + 1) => (s.choose b : ℝ) * symPowCoeff s Mᵀ b a) fun x => ?_) b
  refine congrFun (coeff_unique
    (c := fun a : Fin (s + 1) =>
      ∑ b : Fin (s + 1), (s.choose a : ℝ) * symPowCoeff s M a b * x ^ (b : ℕ))
    (d := fun a : Fin (s + 1) =>
      ∑ b : Fin (s + 1), (s.choose b : ℝ) * symPowCoeff s Mᵀ b a * x ^ (b : ℕ)) fun u => ?_) a
  have hl : ∀ a : Fin (s + 1),
      (∑ b : Fin (s + 1), (s.choose a : ℝ) * symPowCoeff s M a b * x ^ (b : ℕ)) * u ^ (a : ℕ) =
      (s.choose a : ℝ) * ((u * (M 0 0 * x + M 0 1)) ^ (a : ℕ) *
        (M 1 0 * x + M 1 1) ^ (s - (a : ℕ))) := fun a => by
    rw [mul_pow, mul_assoc (u ^ (a : ℕ)), ← sum_symPowCoeff_one s M (Nat.lt_succ_iff.mp a.2),
      Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hr : ∀ b : Fin (s + 1),
      ∑ a : Fin (s + 1), (s.choose b : ℝ) * symPowCoeff s Mᵀ b a * x ^ (b : ℕ) * u ^ (a : ℕ) =
      (s.choose b : ℝ) * ((x * (M 0 0 * u + M 1 0)) ^ (b : ℕ) *
        (M 0 1 * u + M 1 1) ^ (s - (b : ℕ))) := fun b => by
    have h := sum_symPowCoeff_one s Mᵀ (Nat.lt_succ_iff.mp b.2) u
    simp only [Matrix.transpose_apply] at h
    rw [mul_pow, mul_assoc (x ^ (b : ℕ)), ← h, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun a _ => hl a, sum_choose_fin]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => hr b, sum_choose_fin]
  congr 1
  ring

private theorem sqrt_choose_pos {s : ℕ} (a : Fin (s + 1)) : 0 < √(s.choose a : ℝ) :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp a.2))

/-- **Symmetric powers are multiplicative.** -/
theorem symPow_mul (s : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    symPow s (M * N) = symPow s M * symPow s N := by
  ext a c
  simp only [symPow, Matrix.of_apply, Matrix.mul_apply, symPowCoeff_mul]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := (sqrt_choose_pos b).ne'
  have hc := (sqrt_choose_pos c).ne'
  field_simp

/-- **Symmetric powers commute with the transpose**, because the occupation basis is
normalised. -/
theorem symPow_transpose (s : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symPow s Mᵀ = (symPow s M)ᵀ := by
  ext a b
  have h := choose_mul_symPowCoeff s M b a
  have ha := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (s.choose a))
  have hb := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (s.choose b))
  simp only [symPow, Matrix.of_apply, Matrix.transpose_apply]
  rw [div_eq_div_iff (sqrt_choose_pos b).ne' (sqrt_choose_pos a).ne']
  linear_combination symPowCoeff s Mᵀ a b * ha - symPowCoeff s M b a * hb - h

/-- Symmetric powers of a diagonal matrix are diagonal. -/
theorem symPow_diagonal (s : ℕ) (d : Fin 2 → ℝ) :
    symPow s (Matrix.diagonal d) =
      Matrix.diagonal fun a : Fin (s + 1) => d 0 ^ (a : ℕ) * d 1 ^ (s - (a : ℕ)) := by
  ext a b
  have h : symPowCoeff s (Matrix.diagonal d) a b =
      if a = b then d 0 ^ (a : ℕ) * d 1 ^ (s - (a : ℕ)) else 0 := by
    have hp : (Polynomial.C (d 0) * Polynomial.X + Polynomial.C 0) ^ (a : ℕ) *
        (Polynomial.C 0 * Polynomial.X + Polynomial.C (d 1)) ^ (s - (a : ℕ)) =
        Polynomial.C (d 0 ^ (a : ℕ) * d 1 ^ (s - (a : ℕ))) * Polynomial.X ^ (a : ℕ) := by
      simp only [map_mul, map_pow, map_zero, mul_pow, add_zero, zero_mul, zero_add]; ring
    simp only [symPowCoeff, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne d zero_ne_one,
      Matrix.diagonal_apply_ne d one_ne_zero]
    rw [hp, Polynomial.coeff_C_mul_X_pow]
    simp only [Fin.val_inj, eq_comm]
  rw [symPow, Matrix.of_apply, h, Matrix.diagonal_apply]
  split_ifs with hab
  · subst hab
    have ha := (sqrt_choose_pos a).ne'
    field_simp
  · simp

private theorem symPow_one (s : ℕ) : symPow s 1 = 1 := by
  rw [← Matrix.diagonal_one, symPow_diagonal]
  simp

/-! ## Trace norms of diagonal, block diagonal and compressed matrices -/

private theorem traceNorm_eq_of_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {A P : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (h : Aᴴ * A = P * P) : traceNorm A = P.trace.re := by
  rw [traceNorm_eq_trace_absOp,
    posSemidef_eq_of_mul_self_eq (absOp_posSemidef A) hP ((absOp_mul_self A).trans h)]

private theorem traceNorm_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    traceNorm (Matrix.diagonal fun i => (d i : ℂ)) = ∑ i, |d i| := by
  have hP : (Matrix.diagonal fun i => ((|d i| : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (abs_nonneg _)
  rw [traceNorm_eq_of_sq hP, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]

private theorem exists_eq_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) : ∃ B : Matrix ι ι ℂ, P = Bᴴ * B := by
  refine ⟨hP.isHermitian.cfc Real.sqrt, ?_⟩
  rw [(cfc_isHermitian hP.isHermitian Real.sqrt).eq, cfc_mul hP.isHermitian Real.sqrt Real.sqrt,
    cfc_congr_eig hP.isHermitian (g := fun x => x)
      (fun i => Real.mul_self_sqrt (hP.eigenvalues_nonneg i)), cfc_id hP.isHermitian]

/-- **Trace norm of a block diagonal matrix**: the sum over the blocks. -/
theorem traceNorm_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {m : o → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (X : ∀ i, Matrix (m i) (m i) ℂ) :
    traceNorm (Matrix.blockDiagonal' X) = ∑ i, traceNorm (X i) := by
  have hP : (Matrix.blockDiagonal' fun i => absOp (X i)).PosSemidef := by
    choose B hB using fun i => exists_eq_conjTranspose_mul_self (absOp_posSemidef (X i))
    rw [funext hB, Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  rw [traceNorm_eq_of_sq hP, Matrix.trace_blockDiagonal', Complex.re_sum]
  · exact Finset.sum_congr rfl fun i _ => (traceNorm_eq_trace_absOp _).symm
  · rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_mul]
    exact congrArg _ (funext fun i => (absOp_mul_self (X i)).symm)

private theorem re_trace_submatrix_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {f : κ → ι} (hf : Function.Injective f) {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    (P.submatrix f f).trace.re ≤ P.trace.re := by
  have h0 : ∀ i, 0 ≤ (P i i).re := fun i => (Complex.le_def.mp hP.diag_nonneg).1
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.submatrix_apply]
  calc ∑ k, (P (f k) (f k)).re
      = ∑ i ∈ Finset.univ.map ⟨f, hf⟩, (P i i).re := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ i, (P i i).re := Finset.sum_le_univ_sum_of_nonneg h0

/-- **Compression to a subset of the basis does not increase the trace norm** of a Hermitian
matrix. -/
theorem traceNorm_submatrix_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {f : κ → ι} (hf : Function.Injective f) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : traceNorm (A.submatrix f f) ≤ traceNorm A := by
  have hs : A.submatrix f f = (posPart hA).submatrix f f + -((negPart hA).submatrix f f) := by
    conv_lhs => rw [self_eq_posPart_sub_negPart hA, sub_eq_add_neg]
    rfl
  have h := traceNorm_triangle ((posPart hA).submatrix f f) (-((negPart hA).submatrix f f))
  rw [← hs, traceNorm_neg, traceNorm_posSemidef ((posPart_posSemidef hA).submatrix f),
    traceNorm_posSemidef ((negPart_posSemidef hA).submatrix f)] at h
  rw [traceNorm_hermitian_eq_pos_add_neg hA]
  linarith [re_trace_submatrix_le hf (posPart_posSemidef hA),
    re_trace_submatrix_le hf (negPart_posSemidef hA)]

/-! ## Trace norm of a symmetric power -/

private theorem sum_pow_swap (x y : ℝ) (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), x ^ j * y ^ (s - j) =
      ∑ j ∈ Finset.range (s + 1), y ^ j * x ^ (s - j) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show s + 1 - 1 - j = s - j by omega, show s - (s - j) = j by omega, mul_comm]

/-- **Trace norm of a symmetric power.** If `M` is a symmetric `2 × 2` matrix with eigenvalues
`μ`, `ν` (the numbers with sum `tr M` and product `det M`), then `Sym^s M` has trace norm
`∑ⱼ |μ|^j |ν|^(s-j)`. -/
theorem traceNorm_symPow (s : ℕ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) {μ ν : ℝ}
    (ht : μ + ν = M.trace) (hd : μ * ν = M.det) :
    traceNorm ((symPow s M).map Complex.ofReal) =
      ∑ j ∈ Finset.range (s + 1), |μ| ^ j * |ν| ^ (s - j) := by
  have hH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM
  obtain ⟨U, e, hU, hMU, hte, hde⟩ : ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (e : Fin 2 → ℝ),
      Uᵀ * U = 1 ∧ M = U * Matrix.diagonal e * Uᵀ ∧ e 0 + e 1 = M.trace ∧
        e 0 * e 1 = M.det := by
    refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_, ?_⟩
    · have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    · have h := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h
      exact h
    · have h := hH.trace_eq_sum_eigenvalues
      rw [Fin.sum_univ_two] at h; exact h.symm
    · have h := hH.det_eq_prod_eigenvalues
      rw [Fin.prod_univ_two] at h; exact h.symm
  have hV : ((symPow s U).map Complex.ofReal)ᴴ * (symPow s U).map Complex.ofReal = 1 := by
    have h : (symPow s U)ᵀ * symPow s U = 1 := by
      rw [← symPow_transpose, ← symPow_mul, hU, symPow_one]
    have h' := congrArg (fun A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ =>
      A.map Complex.ofRealHom) h
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h'
    rw [← h']
    congr 1
  have hS : (symPow s M).map Complex.ofReal = (symPow s U).map Complex.ofReal *
      (Matrix.diagonal fun a : Fin (s + 1) =>
        ((e 0 ^ (a : ℕ) * e 1 ^ (s - (a : ℕ)) : ℝ) : ℂ)) *
      ((symPow s U).map Complex.ofReal)ᴴ := by
    have h : symPow s M = symPow s U * (Matrix.diagonal fun a : Fin (s + 1) =>
        e 0 ^ (a : ℕ) * e 1 ^ (s - (a : ℕ))) * (symPow s U)ᵀ := by
      rw [← symPow_transpose, ← symPow_diagonal, ← symPow_mul, ← symPow_mul, ← hMU]
    have h' := congrArg (fun A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ =>
      A.map Complex.ofRealHom) h
    simp only [Matrix.map_mul] at h'
    refine h'.trans ?_
    congr 1
    congr 1
    rw [Matrix.diagonal_map (map_zero _)]
    rfl
  rw [hS, traceNorm_isometry_conj hV, traceNorm_diagonal_ofReal]
  simp only [abs_mul, abs_pow]
  rw [Fin.sum_univ_eq_sum_range (fun a => |e 0| ^ a * |e 1| ^ (s - a))]
  have hroot : (e 0 - μ) * (e 0 - ν) = 0 := by
    linear_combination (-e 0) * ht + hd + e 0 * hte - hde
  rcases mul_eq_zero.mp hroot with h | h
  · rw [show e 0 = μ by linarith, show e 1 = ν by linarith]
  · rw [show e 0 = ν by linarith, show e 1 = μ by linarith, sum_pow_swap]

/-! ## The blocks of the partial transpose -/

/-- Matrix element `⟨a, s - a| ρ^Γ |b, s - b⟩` of the partially transposed lossy pair with
`t = tanh r`, without the normalisation `1 - t²`. Exactly `s - (a + b)` quanta were lost. -/
def lossyElem (t δ : ℝ) (s a b : ℕ) : ℝ :=
  if a + b ≤ s then t ^ (s - a) * t ^ (s - b) * √((s - a).choose b * (s - b).choose a) *
    √(1 - δ) ^ (a + b) * δ ^ (s - (a + b)) else 0

/-- Block of the partial transpose at total occupation `s`, without the factor `1 - t²`. -/
def lossyBlock (t δ : ℝ) (s : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  Matrix.of fun a b => (lossyElem t δ s a b : ℂ)

/-- The `2 × 2` matrix whose symmetric powers are the blocks of the partial transpose. -/
def lossyGen (t δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, t * √(1 - δ); t * √(1 - δ), t ^ 2 * δ]

private theorem lossyElem_comm (t δ : ℝ) (s a b : ℕ) :
    lossyElem t δ s a b = lossyElem t δ s b a := by
  unfold lossyElem
  rw [add_comm b a, mul_comm (t ^ (s - b)), mul_comm (((s - b).choose a : ℕ) : ℝ)]

/-- **Block identity.** At total occupation `s` the partial transpose is the `s`-th symmetric power
of `lossyGen t δ`. -/
theorem lossyBlock_eq_symPow (t δ : ℝ) (s : ℕ) :
    lossyBlock t δ s = (symPow s (lossyGen t δ)).map Complex.ofReal := by
  ext a b
  rw [lossyBlock, Matrix.of_apply, Matrix.map_apply]
  congr 1
  have ha : (a : ℕ) ≤ s := Nat.lt_succ_iff.mp a.2
  have hb : (b : ℕ) ≤ s := Nat.lt_succ_iff.mp b.2
  have hc : symPowCoeff s (lossyGen t δ) a b = (t * √(1 - δ)) ^ (a : ℕ) *
      ((s - (a : ℕ)).choose b * (t * √(1 - δ)) ^ (b : ℕ) *
        (t ^ 2 * δ) ^ (s - (a : ℕ) - (b : ℕ))) := by
    have h : symPowCoeff s (lossyGen t δ) a b = (Polynomial.C ((t * √(1 - δ)) ^ (a : ℕ)) *
        (Polynomial.C (t * √(1 - δ)) * Polynomial.X + Polynomial.C (t ^ 2 * δ)) ^
          (s - (a : ℕ))).coeff b := by
      simp [symPowCoeff, lossyGen]
    rw [h, Polynomial.coeff_C_mul, coeff_linear_pow]
  rw [symPow, Matrix.of_apply, hc, lossyElem]
  split_ifs with hab
  · have hnat : s.choose a * (s - a).choose b = s.choose b * (s - b).choose a := by
      have h1 := Nat.choose_mul (n := s) (k := a + b) (s := a) (Nat.le_add_right _ _)
      have h2 := Nat.choose_mul (n := s) (k := a + b) (s := b) (Nat.le_add_left _ _)
      rw [Nat.add_sub_cancel_left] at h1
      rw [Nat.add_sub_cancel] at h2
      rw [← h1, ← h2, Nat.choose_symm_add]
    have hR : (s.choose a : ℝ) * (s - a : ℕ).choose b = s.choose b * (s - b : ℕ).choose a := by
      exact_mod_cast hnat
    have hpa := sqrt_choose_pos a
    have hpb := sqrt_choose_pos b
    have hsq : √(((s - a : ℕ).choose b : ℝ) * ((s - b : ℕ).choose a : ℝ)) * √(s.choose b : ℝ) =
        √(s.choose a : ℝ) * (s - a : ℕ).choose b := by
      rw [← Real.sqrt_mul (by positivity)]
      refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr ?_
      have h1 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (s.choose a))
      linear_combination
        -((s - a : ℕ).choose b : ℝ) ^ 2 * h1 - ((s - a : ℕ).choose b : ℝ) * hR
    have ht : t ^ (s - (a : ℕ)) * t ^ (s - (b : ℕ)) =
        t ^ ((a : ℕ) + b) * (t ^ 2) ^ (s - ((a : ℕ) + b)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [eq_div_iff hpb.ne', ht, Nat.sub_sub, mul_pow, mul_pow, mul_pow, pow_add, pow_add]
    linear_combination t ^ (a : ℕ) * t ^ (b : ℕ) * (t ^ 2) ^ (s - ((a : ℕ) + b)) *
      (√(1 - δ) ^ (a : ℕ) * √(1 - δ) ^ (b : ℕ)) * δ ^ (s - ((a : ℕ) + b)) * hsq
  · rw [Nat.choose_eq_zero_of_lt (show s - (a : ℕ) < b by omega)]
    simp

/-- Positive eigenvalue of `lossyGen t δ`. -/
def lossyEigPos (t δ : ℝ) : ℝ := (t ^ 2 * δ + √((t ^ 2 * δ) ^ 2 + 4 * (t ^ 2 * (1 - δ)))) / 2

/-- Negative eigenvalue of `lossyGen t δ`. -/
def lossyEigNeg (t δ : ℝ) : ℝ := (t ^ 2 * δ - √((t ^ 2 * δ) ^ 2 + 4 * (t ^ 2 * (1 - δ)))) / 2

private theorem lossyDisc_nonneg (t : ℝ) {δ : ℝ} (h1 : δ ≤ 1) :
    0 ≤ (t ^ 2 * δ) ^ 2 + 4 * (t ^ 2 * (1 - δ)) := by
  have := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h1)
  positivity

private theorem lossyEig_mul (t : ℝ) {δ : ℝ} (h1 : δ ≤ 1) :
    lossyEigPos t δ * lossyEigNeg t δ = -(t ^ 2 * (1 - δ)) := by
  have h := Real.sq_sqrt (lossyDisc_nonneg t h1)
  unfold lossyEigPos lossyEigNeg
  linear_combination (-1 / 4 : ℝ) * h

private theorem lossyEigPos_nonneg (t : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) : 0 ≤ lossyEigPos t δ := by
  unfold lossyEigPos; positivity

private theorem lossyEigNeg_nonpos (t : ℝ) {δ : ℝ} (h1 : δ ≤ 1) :
    lossyEigNeg t δ ≤ 0 := by
  have h2 : t ^ 2 * δ ≤ √((t ^ 2 * δ) ^ 2 + 4 * (t ^ 2 * (1 - δ))) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h1)
    linarith
  unfold lossyEigNeg
  linarith

/-- **Trace norm of every block, exactly**: `∑ⱼ μ₊^j (-μ₋)^(s-j)`, where `μ₊ ≥ 0 ≥ μ₋` are the
eigenvalues `(t² δ ± √(t⁴ δ² + 4 t² (1 - δ))) / 2` of `lossyGen t δ`. -/
theorem traceNorm_lossyBlock (t : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (s : ℕ) :
    traceNorm (lossyBlock t δ s) =
      ∑ j ∈ Finset.range (s + 1), lossyEigPos t δ ^ j * (-lossyEigNeg t δ) ^ (s - j) := by
  have hq : √(1 - δ) * √(1 - δ) = 1 - δ := Real.mul_self_sqrt (sub_nonneg.mpr h1)
  have hS : (lossyGen t δ).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lossyGen]
  rw [lossyBlock_eq_symPow, traceNorm_symPow s hS (μ := lossyEigPos t δ) (ν := lossyEigNeg t δ),
    abs_of_nonneg (lossyEigPos_nonneg t h0), abs_of_nonpos (lossyEigNeg_nonpos t h1)]
  · simp only [lossyGen, Matrix.trace_fin_two_of, lossyEigPos, lossyEigNeg]
    ring
  · rw [lossyEig_mul t h1, lossyGen, Matrix.det_fin_two_of]
    linear_combination t ^ 2 * hq

/-! ## Sum over the blocks -/

private theorem tanh_sq_lt_one (r : ℝ) : Real.tanh r ^ 2 < 1 :=
  (sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr ⟨Real.neg_one_lt_tanh r, Real.tanh_lt_one r⟩)

private theorem nuMinus_eq_eig (r : ℝ) {δ : ℝ} (h1 : δ ≤ 1) :
    (1 - lossyEigPos (Real.tanh r) δ) * (1 - -lossyEigNeg (Real.tanh r) δ) =
      (1 - Real.tanh r ^ 2) * nuMinus r δ 0 := by
  have hc := Real.cosh_pos r
  have hcs := Real.cosh_sq r
  have hD := lossyDisc_nonneg (Real.tanh r) h1
  have hsum : lossyEigPos (Real.tanh r) δ - lossyEigNeg (Real.tanh r) δ =
      √((Real.tanh r ^ 2 * δ) ^ 2 + 4 * (Real.tanh r ^ 2 * (1 - δ))) := by
    unfold lossyEigPos lossyEigNeg; ring
  have hq : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hsh : Real.sinh r = Real.tanh r * Real.cosh r := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have hct : (1 - Real.tanh r ^ 2) * Real.cosh r ^ 2 = 1 := by
    rw [hsh] at hcs; linear_combination hcs
  have hc2 : Real.cosh (2 * r) = 1 + 2 * (Real.tanh r ^ 2 * Real.cosh r ^ 2) := by
    rw [Real.cosh_two_mul, hsh]; linear_combination hct
  have hs2 : Real.sinh (2 * r) = 2 * Real.tanh r * Real.cosh r ^ 2 := by
    rw [Real.sinh_two_mul, hsh]; ring
  have hroot : √((outVar r δ 0 - Real.cosh (2 * r)) ^ 2 + 4 * pairCorr r δ ^ 2) =
      2 * Real.cosh r ^ 2 *
        √((Real.tanh r ^ 2 * δ) ^ 2 + 4 * (Real.tanh r ^ 2 * (1 - δ))) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * Real.cosh r ^ 2 by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [pairCorr, mul_pow, hq, hs2, outVar, hc2]
    ring
  rw [nuMinus, hroot, outVar, hc2]
  generalize √((Real.tanh r ^ 2 * δ) ^ 2 + 4 * (Real.tanh r ^ 2 * (1 - δ))) = g at *
  have hm := lossyEig_mul (Real.tanh r) h1
  linear_combination (-1 : ℝ) * hm - hsum +
    (g - (2 - δ) * Real.tanh r ^ 2) * hct

/-- The absolute eigenvalues are below one, so the sum over the blocks converges. -/
private theorem lossyEig_lt_one (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    lossyEigPos (Real.tanh r) δ < 1 ∧ -lossyEigNeg (Real.tanh r) δ < 1 := by
  have ht := tanh_sq_lt_one r
  have hp := lossyEigPos_nonneg (Real.tanh r) h0
  have hn := lossyEigNeg_nonpos (Real.tanh r) h1
  have hm := lossyEig_mul (Real.tanh r) h1
  have hν := nuMinus_eq_eig r h1
  have hpos := mul_pos (sub_pos.mpr ht) (nuMinus_pos (r := r) (m := 0) h0 h1 le_rfl)
  rw [← hν] at hpos
  have hm1 : lossyEigPos (Real.tanh r) δ * -lossyEigNeg (Real.tanh r) δ < 1 := by
    nlinarith [mul_nonneg (sq_nonneg (Real.tanh r)) h0]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with h | h
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · nlinarith [h.1, h.2]

private theorem hasSum_blocks {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x < 1) (hy1 : y < 1) :
    HasSum (fun s : ℕ => ∑ j ∈ Finset.range (s + 1), x ^ j * y ^ (s - j))
      ((1 - x) * (1 - y))⁻¹ := by
  have hfx := (summable_geometric_of_lt_one hx hx1).norm
  have hfy := (summable_geometric_of_lt_one hy hy1).norm
  have hs := (summable_norm_sum_mul_range_of_summable_norm hfx hfy).of_norm
  have ht := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfx hfy
  rw [tsum_geometric_of_lt_one hx hx1, tsum_geometric_of_lt_one hy hy1, ← mul_inv] at ht
  rw [ht]
  exact hs.hasSum

/-- **Sum over all complete blocks.** The trace norms of the blocks of the partial transpose, with
the normalisation `1 - tanh² r` of the squeezed vacuum, sum to `1 / ν₋`. The statement is about the
family of finite blocks; the operator on the infinite dimensional Fock space is not defined here.
`ptB_lossyPair_apply` derives the matrix elements of the blocks from the loss channel. -/
theorem hasSum_traceNorm_lossyBlock (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    HasSum (fun s => (1 - Real.tanh r ^ 2) * traceNorm (lossyBlock (Real.tanh r) δ s))
      (nuMinus r δ 0)⁻¹ := by
  have hl := lossyEig_lt_one r h0 h1
  have h := (hasSum_blocks (lossyEigPos_nonneg (Real.tanh r) h0)
    (neg_nonneg.mpr (lossyEigNeg_nonpos (Real.tanh r) h1)) hl.1 hl.2).mul_left
      (1 - Real.tanh r ^ 2)
  rw [nuMinus_eq_eig r h1, mul_inv, mul_inv_cancel_left₀
    (sub_pos.mpr (tanh_sq_lt_one r)).ne'] at h
  simpa only [traceNorm_lossyBlock _ h0 h1] using h

/-! ## The lossy pair with a Fock cutoff -/

variable {N : ℕ}

/-- Kraus operator of the loss of `k` quanta on the Fock states `n < N`:
`A_k |n⟩ = √(C(n,k) (1 - δ)^(n-k) δ^k) |n - k⟩`. -/
def lossKraus (δ : ℝ) (N : ℕ) (k : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a n => if (n : ℕ) = a + k then
    ((√((n : ℕ).choose k) * √(1 - δ) ^ (a : ℕ) * √δ ^ (k : ℕ) : ℝ) : ℂ) else 0

/-- The loss is trace preserving, also with a cutoff, because it only lowers the occupation. -/
theorem isKrausChannel_lossKraus {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (N : ℕ) :
    IsKrausChannel (lossKraus δ N) := by
  have hq : √(1 - δ) * √(1 - δ) = 1 - δ := Real.mul_self_sqrt (sub_nonneg.mpr h1)
  have hd : √δ * √δ = δ := Real.mul_self_sqrt h0
  unfold IsKrausChannel
  ext n n'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lossKraus, Matrix.of_apply]
  by_cases hn : n = n'
  · subst hn
    have hk : ∀ k : Fin N, (∑ a : Fin N, star (if (n : ℕ) = a + k then
        ((√((n : ℕ).choose k) * √(1 - δ) ^ (a : ℕ) * √δ ^ (k : ℕ) : ℝ) : ℂ) else 0) *
        (if (n : ℕ) = a + k then
        ((√((n : ℕ).choose k) * √(1 - δ) ^ (a : ℕ) * √δ ^ (k : ℕ) : ℝ) : ℂ) else 0)) =
        ((δ ^ (k : ℕ) * (1 - δ) ^ ((n : ℕ) - k) * (n : ℕ).choose k : ℝ) : ℂ) := by
      intro k
      by_cases hkn : (k : ℕ) ≤ n
      · rw [Finset.sum_eq_single (⟨(n : ℕ) - k, by omega⟩ : Fin N)]
        · rw [ite_eq_left (by simp only; omega), Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul]
          congr 1
          have hc := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((n : ℕ).choose k))
          calc _ = (√((n : ℕ).choose k) * √((n : ℕ).choose k)) *
                (√(1 - δ) * √(1 - δ)) ^ ((n : ℕ) - k) * (√δ * √δ) ^ (k : ℕ) := by
                rw [mul_pow, mul_pow]; ring
            _ = _ := by rw [hc, hq, hd]; ring
        · intro a _ ha
          rw [ite_eq_right, mul_zero]
          intro h
          exact ha (Fin.ext (by simp only; omega))
        · simp
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkn)]
        refine (Finset.sum_eq_zero fun a _ => ?_).trans (by simp)
        rw [ite_eq_right (by omega), mul_zero]
    rw [Finset.sum_congr rfl fun k _ => hk k, ← Complex.ofReal_sum, Matrix.one_apply_eq,
      Fin.sum_univ_eq_sum_range
        (fun k => δ ^ k * (1 - δ) ^ ((n : ℕ) - k) * ((n : ℕ).choose k : ℝ)),
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt n.2)), ← add_pow]
    · simp
    · intro k _ hk'
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk')]
      simp
  · rw [Matrix.one_apply_ne hn]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases h : (n : ℕ) = a + k
    · rw [ite_eq_right (fun h' : (n' : ℕ) = a + k => hn (Fin.ext (h.trans h'.symm))), mul_zero]
    · rw [ite_eq_right h, star_zero, zero_mul]

/-- The truncated, normalised squeezed vacuum after mode 1 has lost the fraction `δ`. -/
def lossyPair (r δ : ℝ) (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  krausMap (fun k => lossKraus δ N k ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) (truncatedPair r N)

/-- The lossy pair is a density operator for every cutoff. -/
theorem lossyPair_isDensityOperator (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hN : N ≠ 0) :
    IsDensityOperator (lossyPair r δ N) :=
  krausMap_isDensityOperator (isKrausChannel_kronOne_general (isKrausChannel_lossKraus h0 h1 N))
    (truncatedPair_isDensityOperator r hN)

private theorem kraus_mulVec (δ : ℝ) (k : Fin N) (c : Fin N → ℝ) (p : Fin N × Fin N) :
    ((lossKraus δ N k ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ schmidtVec c) p =
      lossKraus δ N k p.1 p.2 * c p.2 := by
  obtain ⟨a, n⟩ := p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    schmidtVec]
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single n] <;> simp +contextual [eq_comm]
  · intro m _ hm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : m = j
    · subst h; simp [Ne.symm hm]
    · simp [h]
  · simp

private theorem lossyPair_apply (r δ : ℝ) (p q : Fin N × Fin N) :
    lossyPair r δ N p q = ∑ k : Fin N, lossKraus δ N k p.1 p.2 * pairCoeff (Real.tanh r) N p.2 *
      star (lossKraus δ N k q.1 q.2 * pairCoeff (Real.tanh r) N q.2) := by
  rw [lossyPair, krausMap, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [truncatedPair, schmidtState, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec, Matrix.vecMulVec_apply, Pi.star_apply, kraus_mulVec, kraus_mulVec]

/-- The Fock cutoff of the partial transpose, block by block, without normalisation. -/
private def boxMat (t δ : ℝ) (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun p q => if (p.1 : ℕ) + p.2 = q.1 + q.2 then
    (lossyElem t δ (p.1 + p.2) p.1 q.1 : ℂ) else 0

private theorem ptB_lossyPair (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (N : ℕ) :
    ptB (lossyPair r δ N) = (((∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ : ℝ) : ℂ) •
      boxMat (Real.tanh r) δ N := by
  have hd : √δ * √δ = δ := Real.mul_self_sqrt h0
  have hS : 0 ≤ ∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n :=
    Finset.sum_nonneg fun n _ => by positivity
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [ptB, Matrix.of_apply, lossyPair_apply, Matrix.smul_apply, boxMat, Matrix.of_apply]
  simp only [lossKraus, Matrix.of_apply, smul_eq_mul]
  by_cases h : (a : ℕ) + b = a' + b' ∧ (a : ℕ) ≤ b'
  · obtain ⟨hs, hab⟩ := h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
    have hkb : (b : ℕ) = a' + k := by omega
    have hkN : k < N := by have := b.2; omega
    rw [Finset.sum_eq_single (⟨k, hkN⟩ : Fin N)]
    · rw [ite_eq_left hk, ite_eq_left hkb, ite_eq_left hs, lossyElem,
        ite_eq_left (by omega), StarMul.star_mul]
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [pairCoeff, pairCoeff, Nat.add_sub_cancel_left,
        show (a : ℕ) + b - a' = b' by omega, show (a : ℕ) + b - (a + a') = k by omega,
        show ((b : ℕ).choose a') = (b : ℕ).choose k by rw [hkb, Nat.choose_symm_add],
        show ((b' : ℕ).choose a) = (b' : ℕ).choose k by rw [hk, Nat.choose_symm_add],
        Real.sqrt_mul (Nat.cast_nonneg _), ← Real.mul_self_sqrt hS, mul_inv, pow_add,
        Real.mul_self_sqrt hS]
      rw [show δ ^ k = √δ ^ k * √δ ^ k by rw [← mul_pow, hd]]
      simp only [div_eq_mul_inv]
      ring
    · intro j _ hj
      rw [ite_eq_right (fun h' => hj (Fin.ext (by simp only; omega)))]
      simp
    · simp
  · have hz : (if (a : ℕ) + b = a' + b' then
        (lossyElem (Real.tanh r) δ (a + b) a a' : ℂ) else 0) = 0 := by
      split_ifs with hs
      · rw [lossyElem, ite_eq_right (by omega), Complex.ofReal_zero]
      · rfl
    rw [hz, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : (b' : ℕ) = a + k
    · rw [ite_eq_right (fun h2 : (b : ℕ) = a' + k => h ⟨by omega, by omega⟩)]
      simp
    · rw [ite_eq_right h1]; simp

/-- **Matrix elements of the partial transpose**, derived from the Kraus operators: with a cutoff
they are `lossyElem` divided by the normalisation of the truncated squeezed vacuum, and they vanish
between states of different total occupation. -/
theorem ptB_lossyPair_apply (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (p q : Fin N × Fin N) :
    ptB (lossyPair r δ N) p q =
      (((∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ *
        if (p.1 : ℕ) + p.2 = q.1 + q.2 then lossyElem (Real.tanh r) δ (p.1 + p.2) p.1 q.1
        else 0 : ℝ) : ℂ) := by
  rw [ptB_lossyPair r h0, Matrix.smul_apply, boxMat, Matrix.of_apply, smul_eq_mul,
    Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_zero]

/-! ## Comparison of the cutoff with complete blocks -/

private def blockMat (t δ : ℝ) (L : ℕ) :
    Matrix (Σ s : Fin L, Fin ((s : ℕ) + 1)) (Σ s : Fin L, Fin ((s : ℕ) + 1)) ℂ :=
  Matrix.blockDiagonal' fun s : Fin L => lossyBlock t δ s

private theorem blockMat_apply (t δ : ℝ) (L : ℕ) (x y : Σ s : Fin L, Fin ((s : ℕ) + 1)) :
    blockMat t δ L x y =
      if (x.1 : ℕ) = y.1 then (lossyElem t δ x.1 x.2 y.2 : ℂ) else 0 := by
  obtain ⟨s, a⟩ := x
  obtain ⟨s', b⟩ := y
  by_cases h : s = s'
  · subst h
    rw [blockMat, Matrix.blockDiagonal'_apply_eq, ite_eq_left rfl]
    rfl
  · rw [blockMat, Matrix.blockDiagonal'_apply_ne _ _ _ h,
      ite_eq_right fun h' => h (Fin.ext h')]

private theorem traceNorm_blockMat (t δ : ℝ) (L : ℕ) :
    traceNorm (blockMat t δ L) = ∑ s ∈ Finset.range L, traceNorm (lossyBlock t δ s) := by
  rw [blockMat, traceNorm_blockDiagonal',
    Fin.sum_univ_eq_sum_range (fun s => traceNorm (lossyBlock t δ s))]

private theorem blockMat_isHermitian (t δ : ℝ) (L : ℕ) : (blockMat t δ L).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, blockMat_apply, blockMat_apply]
  by_cases h : (x.1 : ℕ) = y.1
  · rw [ite_eq_left h, ite_eq_left h.symm, Complex.star_def, Complex.conj_ofReal, lossyElem_comm]
    exact congrArg (fun s => (lossyElem t δ s x.2 y.2 : ℂ)) h.symm
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

private def boxIndex (N : ℕ) (p : Fin N × Fin N) : Σ s : Fin (2 * N - 1), Fin ((s : ℕ) + 1) :=
  ⟨⟨(p.1 : ℕ) + p.2, by have := p.1.2; have := p.2.2; omega⟩, ⟨p.1, by simp only; omega⟩⟩

private theorem boxMat_eq (t δ : ℝ) (N : ℕ) :
    boxMat t δ N = (blockMat t δ (2 * N - 1)).submatrix (boxIndex N) (boxIndex N) := by
  ext p q
  rw [Matrix.submatrix_apply, blockMat_apply]
  rfl

private theorem boxIndex_injective (N : ℕ) : Function.Injective (boxIndex N) := by
  intro p q h
  have h1 := congrArg (fun x : Σ s : Fin (2 * N - 1), Fin ((s : ℕ) + 1) => (x.1 : ℕ)) h
  have h2 := congrArg (fun x : Σ s : Fin (2 * N - 1), Fin ((s : ℕ) + 1) => (x.2 : ℕ)) h
  simp only [boxIndex] at h1 h2
  exact Prod.ext (Fin.ext h2) (Fin.ext (by omega))

private def blockIndex (N : ℕ) (x : Σ s : Fin N, Fin ((s : ℕ) + 1)) : Fin N × Fin N :=
  (⟨x.2, by have := x.1.2; have := x.2.2; omega⟩, ⟨x.1 - x.2, by have := x.1.2; omega⟩)

private theorem blockMat_eq (t δ : ℝ) (N : ℕ) :
    blockMat t δ N = (boxMat t δ N).submatrix (blockIndex N) (blockIndex N) := by
  ext x y
  have hx : (x.2 : ℕ) + (x.1 - x.2) = x.1 := by have := x.2.2; omega
  have hy : (y.2 : ℕ) + (y.1 - y.2) = y.1 := by have := y.2.2; omega
  rw [Matrix.submatrix_apply, blockMat_apply, boxMat, Matrix.of_apply]
  simp only [blockIndex, hx, hy]

private theorem blockIndex_injective (N : ℕ) : Function.Injective (blockIndex N) := by
  rintro ⟨s, a⟩ ⟨s', b⟩ h
  have h1 := congrArg (fun p : Fin N × Fin N => (p.1 : ℕ)) h
  have h2 := congrArg (fun p : Fin N × Fin N => (p.2 : ℕ)) h
  simp only [blockIndex] at h1 h2
  have ha := a.2
  have hb := b.2
  have hs : s = s' := Fin.ext (by omega)
  subst hs
  rw [Fin.ext h1]

private theorem traceNorm_ptB_lossyPair_eq (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (N : ℕ) :
    traceNorm (ptB (lossyPair r δ N)) =
      (∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ *
        traceNorm (boxMat (Real.tanh r) δ N) := by
  rw [ptB_lossyPair r h0, traceNorm_smul_nonneg]
  exact inv_nonneg.mpr (Finset.sum_nonneg fun n _ => by positivity)

/-- **Lower bound for every cutoff.** The blocks with total occupation below `N` are untouched by
the cutoff `n < N` on either mode. -/
theorem le_traceNorm_ptB_lossyPair (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (N : ℕ) :
    (∑ s ∈ Finset.range N, traceNorm (lossyBlock (Real.tanh r) δ s)) /
        ∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n ≤ traceNorm (ptB (lossyPair r δ N)) := by
  have hH : (boxMat (Real.tanh r) δ N).IsHermitian := by
    rw [boxMat_eq]; exact (blockMat_isHermitian _ _ _).submatrix _
  rw [traceNorm_ptB_lossyPair_eq r h0, div_eq_inv_mul, ← traceNorm_blockMat, blockMat_eq]
  exact mul_le_mul_of_nonneg_left (traceNorm_submatrix_le (blockIndex_injective N) hH)
    (inv_nonneg.mpr (Finset.sum_nonneg fun n _ => by positivity))

/-- **Upper bound for every cutoff.** The cutoff compresses blocks with total occupation at most
`2 N - 2`. -/
theorem traceNorm_ptB_lossyPair_le (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (N : ℕ) :
    traceNorm (ptB (lossyPair r δ N)) ≤
      (∑ s ∈ Finset.range (2 * N - 1), traceNorm (lossyBlock (Real.tanh r) δ s)) /
        ∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n := by
  rw [traceNorm_ptB_lossyPair_eq r h0, div_eq_inv_mul, ← traceNorm_blockMat, boxMat_eq]
  exact mul_le_mul_of_nonneg_left
    (traceNorm_submatrix_le (boxIndex_injective N) (blockMat_isHermitian _ _ _))
    (inv_nonneg.mpr (Finset.sum_nonneg fun n _ => by positivity))

/-! ## Removal of the cutoff -/

/-- **Trace norm of the partial transpose after loss.** It converges to `1 / ν₋` when the Fock
cutoff is removed, with `ν₋` the smaller symplectic eigenvalue of the partially transposed
covariance matrix. -/
theorem tendsto_traceNorm_ptB_lossyPair (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Tendsto (fun N => traceNorm (ptB (lossyPair r δ N))) atTop (𝓝 (nuMinus r δ 0)⁻¹) := by
  have ht := sub_pos.mpr (tanh_sq_lt_one r)
  have hB : HasSum (fun s => traceNorm (lossyBlock (Real.tanh r) δ s))
      ((1 - Real.tanh r ^ 2)⁻¹ * (nuMinus r δ 0)⁻¹) := by
    have h := (hasSum_traceNorm_lossyBlock r h0 h1).mul_left (1 - Real.tanh r ^ 2)⁻¹
    simpa only [inv_mul_cancel_left₀ ht.ne'] using h
  have hS := (hasSum_geometric_of_lt_one (sq_nonneg (Real.tanh r))
    (tanh_sq_lt_one r)).tendsto_sum_nat
  have hval : (1 - Real.tanh r ^ 2)⁻¹ * (nuMinus r δ 0)⁻¹ / (1 - Real.tanh r ^ 2)⁻¹ =
      (nuMinus r δ 0)⁻¹ := mul_div_cancel_left₀ _ (inv_ne_zero ht.ne')
  have hN : Tendsto (fun N : ℕ => 2 * N - 1) atTop atTop :=
    tendsto_atTop_mono (fun N => by simp only [id]; omega) tendsto_id
  have hl := hB.tendsto_sum_nat.div hS (inv_ne_zero ht.ne')
  have hu := (hB.tendsto_sum_nat.comp hN).div hS (inv_ne_zero ht.ne')
  rw [hval] at hl hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun N => le_traceNorm_ptB_lossyPair r h0 N) (fun N => traceNorm_ptB_lossyPair_le r h0 N)

/-- At every squeezing the smaller symplectic eigenvalue is at most one when the environment is in
its vacuum. -/
private theorem nuMinus_vacuum_le_one (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    nuMinus r δ 0 ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [nuMinus, outVar, pairCorr]
  · rcases h1.lt_or_eq with h | rfl
    · exact ((nuMinus_lt_one_iff hr h0 h1 le_rfl).mpr (by linarith)).le
    · have h2 := Real.one_le_cosh (2 * r)
      have h3 : √((1 - Real.cosh (2 * r)) ^ 2) = Real.cosh (2 * r) - 1 := by
        rw [← neg_sub, neg_sq, Real.sqrt_sq (by linarith)]
      simp only [nuMinus, outVar, pairCorr, sub_self, zero_mul, Real.sqrt_zero, mul_zero,
        zero_add, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, h3]
      linarith

/-- **The covariance matrix formula is the limit of Hilbert space values.** The logarithmic
negativity `log₂ ‖ρ^Γ‖₁` of the truncated squeezed vacuum after loss converges, when the cutoff is
removed, to the value `lossyLogNeg r δ 0` computed from the covariance matrix. -/
theorem tendsto_logNegB_lossyPair (r : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Tendsto (fun N => logNegB (lossyPair r δ N)) atTop (𝓝 (lossyLogNeg r δ 0)) := by
  have hν := nuMinus_pos (r := r) (m := 0) h0 h1 le_rfl
  have h := ((tendsto_traceNorm_ptB_lossyPair r h0 h1).log (inv_ne_zero hν.ne')).div_const
    (Real.log 2)
  have hval : lossyLogNeg r δ 0 = Real.log (nuMinus r δ 0)⁻¹ / Real.log 2 := by
    rw [lossyLogNeg, max_eq_right, ← Real.logb_inv, Real.logb]
    exact neg_nonneg.mpr
      (Real.logb_nonpos (by norm_num) hν.le (nuMinus_vacuum_le_one r h0 h1))
  rw [hval]
  exact h

/-- **Hawking pair after loss.** For a pair at frequency `ω` and temperature `T` the Hilbert space
logarithmic negativity of the truncated states converges to the closed form in the Planck
occupation `1 / (exp (ω / T) - 1)`. -/
theorem tendsto_logNegB_lossyPair_hawking {ω T δ : ℝ} (hω : 0 < ω) (hT : 0 < T) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) :
    Tendsto (fun N => logNegB (lossyPair (hawkingSqueezing ω T) δ N)) atTop
      (𝓝 (-Real.logb 2 (1 + (2 - δ) * (1 / (Real.exp (ω / T) - 1)) -
        √(((2 - δ) * (1 / (Real.exp (ω / T) - 1))) ^ 2 +
          4 * (1 - δ) * (1 / (Real.exp (ω / T) - 1)))))) := by
  rw [← hawking_lossyLogNeg_eq hω hT h0 h1]
  exact tendsto_logNegB_lossyPair _ h0 h1

end

end SKEFTHawking.LossyPairHilbert
