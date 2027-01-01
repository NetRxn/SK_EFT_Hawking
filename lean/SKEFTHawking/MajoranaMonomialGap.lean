import Mathlib
import SKEFTHawking.BrownMetabolic
import SKEFTHawking.FKGappedInterface

/-!
# Commuting Majorana monomials gap `n` modes exactly when `8 ∣ n`

Let `n = 2 m` Majorana operators act on a space of dimension `2^m`, with a time reversal that fixes
each of them. A product of operators over a set `v` of modes is bosonic for even `|v|`, and its
Hermitian form is invariant under time reversal exactly when `4 ∣ |v|`
(`timeReversal_invariant_iff`). Two such monomials commute exactly when `|v ∩ w|` is even
(`commute_monomial_iff`).

* `exists_unique_gapped_iff`: some Hamiltonian from commuting symmetric monomials has a unique
  gapped ground state exactly when `8 ∣ n`.
* `eight_dvd_iff_exists_metaboliser`: the reason. The supports span a code `L` in `F₂ⁿ` on which the
  form `q(v) = |v| mod 4` vanishes, a simple eigenvalue makes `L` its own orthogonal complement, and
  then the Brown invariant `n mod 8` of this form is zero. The converse uses the Hamming code.
* `finrank_jointEigenspace_mul`: the common eigenspaces have dimension `2^(n/2 - dim L)`.
* `realW_eq`, `finrank_eigenspace_realW`, `realW_gap`: the matrix `FK.W` is `1 + P - 16 Π` with the
  fermion parity `P` and the projector `Π` on its ground state. Its eigenvalues `-14`, `0`, `2` have
  the multiplicities `1`, `8`, `7`, and the gap is 14.
* `two_le_finrank_jointEigenspace_of_four`, `four_modes_no_simple_eigenvalue`: the control `n = 4`.
* `exists_isMajorana`: the operators and the time reversal exist for every even `n`.

**Scope.** Hamiltonians that are sums of commuting monomials only. That no symmetric interaction at
all gives a unique gapped ground state unless `8 ∣ n` is the stronger statement of Fidkowski and
Kitaev and is not proved here. The modulus 8 belongs to one spatial dimension; it is not the 16 of
the other classifications in this library. That `FK.W` is, up to signs, the identity and the parity,
the sum of the monomials of one Hamming code is not proved here either.

Credit: L. Fidkowski and A. Kitaev, Phys. Rev. B 81, 134509 (2010), for the interaction and the
reduction to `ℤ₈`. The relation of Majorana codes to doubly even codes is known in the coding
literature (from memory, without a specific reference).
-/

set_option autoImplicit false

namespace SKEFTHawking.MajoranaMonomialGap

open Matrix Module SKEFTHawking.Brown SKEFTHawking.Brown.Z4Quadratic

/-! ## 1. The spectrum of `FK.W` -/

section Spectrum

/-- The matrix `FK.W` with real entries. -/
noncomputable def realW : Matrix FK.Idx FK.Idx ℝ := (Int.castRingHom ℝ).mapMatrix FK.W

/-- The fermion parity `FK.parity` with real entries. -/
noncomputable def realParity : Matrix FK.Idx FK.Idx ℝ :=
  (Int.castRingHom ℝ).mapMatrix FK.parity

/-- The projector `Π = g gᵀ / 2` on the line of the ground vector `g = FK.gs_vec`, `|g|² = 2`. -/
noncomputable def groundProj : Matrix FK.Idx FK.Idx ℝ :=
  (1 / 2 : ℝ) • (Int.castRingHom ℝ).mapMatrix (vecMulVec FK.gs_vec FK.gs_vec)

/-- **`W = 1 + P - 16 Π`**, with the fermion parity `P` and the projector `Π` on the ground
vector. -/
theorem realW_eq : realW = 1 + realParity - (16 : ℝ) • groundProj := by
  have h : FK.W = 1 + FK.parity - 8 • vecMulVec FK.gs_vec FK.gs_vec := by decide +kernel
  have h' := congrArg (Int.castRingHom ℝ).mapMatrix h
  rw [map_sub, map_add, map_one, map_nsmul] at h'
  rw [realW, h', realParity, groundProj, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

/-- `Π` is a symmetric projector of trace one, and the parity is `+1` on its range. -/
theorem groundProj_spec :
    groundProj * groundProj = groundProj ∧ groundProjᵀ = groundProj ∧
      trace groundProj = 1 ∧ realParity * groundProj = groundProj := by
  have h1 : vecMulVec FK.gs_vec FK.gs_vec * vecMulVec FK.gs_vec FK.gs_vec =
      2 • vecMulVec FK.gs_vec FK.gs_vec := by decide +kernel
  have h2 : (vecMulVec FK.gs_vec FK.gs_vec)ᵀ = vecMulVec FK.gs_vec FK.gs_vec := by
    decide +kernel
  have h3 : trace (vecMulVec FK.gs_vec FK.gs_vec) = 2 := by decide +kernel
  have h4 : FK.parity * vecMulVec FK.gs_vec FK.gs_vec = vecMulVec FK.gs_vec FK.gs_vec := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (Int.castRingHom ℝ).mapMatrix h1
    rw [map_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] at h
    rw [groundProj, smul_mul_smul_comm, h, smul_smul]
    norm_num
  · rw [groundProj, transpose_smul, RingHom.mapMatrix_apply, ← transpose_map, h2]
  · have h := congrArg (Int.castRingHom ℝ) h3
    rw [AddMonoidHom.map_trace] at h
    rw [groundProj, Matrix.trace_smul, RingHom.mapMatrix_apply]
    refine (congrArg ((1 / 2 : ℝ) • ·) h).trans ?_
    norm_num
  · have h := congrArg (Int.castRingHom ℝ).mapMatrix h4
    rw [map_mul] at h
    rw [groundProj, realParity, mul_smul_comm, h]

/-- If the quadratic polynomial `Q = a A² + b A + d` satisfies `A Q = μ Q` and takes the value one
at `μ`, then `Q` is the projector on the eigenspace of `A` at `μ`, whose dimension is the trace
of `Q`. -/
private theorem finrank_eigenspace_eq_trace {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℝ) (a b d μ : ℝ) (h1 : a * μ ^ 2 + b * μ + d = 1)
    (h2 : A * (a • (A * A) + b • A + d • 1) = μ • (a • (A * A) + b • A + d • 1)) :
    (finrank ℝ (End.eigenspace A.mulVecLin μ) : ℝ) = trace (a • (A * A) + b • A + d • 1) := by
  have hp : LinearMap.IsProj (End.eigenspace A.mulVecLin μ)
      (a • (A * A) + b • A + d • 1).mulVecLin := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [End.mem_eigenspace_iff, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h2,
        smul_mulVec]
    · rw [End.mem_eigenspace_iff, mulVecLin_apply] at hx
      rw [mulVecLin_apply, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
        ← mulVec_mulVec, hx, mulVec_smul, hx, one_mulVec, smul_smul, smul_smul, smul_smul,
        ← add_smul, ← add_smul]
      rw [show a * μ * μ + b * μ + d = 1 by linarith, one_smul]
  rw [← hp.trace, trace_mulVecLin_eq]

private theorem realW_cubic : realW * (realW * realW) = (-12 : ℝ) • (realW * realW) +
    (28 : ℝ) • realW := by
  have h0 : FK.W * (FK.W * FK.W) + 12 • (FK.W * FK.W) = 28 • FK.W := by
    rw [← mul_assoc]
    exact sub_eq_zero.1 FK.W_minimal_poly
  have h := congrArg (Int.castRingHom ℝ).mapMatrix h0
  rw [map_add, map_nsmul, map_nsmul, map_mul, map_mul, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ] at h
  change realW * (realW * realW) + ((12 : ℕ) : ℝ) • (realW * realW) = ((28 : ℕ) : ℝ) • realW at h
  push_cast at h
  rw [← h]
  module

private theorem trace_realW : trace realW = 0 ∧ trace (realW * realW) = 224 := by
  have h1 := congrArg (Int.castRingHom ℝ) FK.W_trace
  have h2 := congrArg (Int.castRingHom ℝ) FK.W_frobenius
  rw [AddMonoidHom.map_trace] at h1 h2
  constructor
  · refine Eq.trans ?_ (h1.trans (map_zero _))
    rfl
  · rw [realW, ← map_mul]
    refine Eq.trans ?_ (h2.trans (by norm_num))
    rfl

/-- **The multiplicities of the spectrum of `W`**: the eigenspaces at `-14`, `0` and `2` have the
dimensions `1`, `8` and `7`. -/
theorem finrank_eigenspace_realW :
    finrank ℝ (End.eigenspace realW.mulVecLin (-14)) = 1 ∧
      finrank ℝ (End.eigenspace realW.mulVecLin 0) = 8 ∧
      finrank ℝ (End.eigenspace realW.mulVecLin 2) = 7 := by
  obtain ⟨t1, t2⟩ := trace_realW
  have ht (a b d : ℝ) : trace (a • (realW * realW) + b • realW + d • 1) = a * 224 + d * 16 := by
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, t1, t2, Matrix.trace_one]
    simp
  have hm (a b d μ : ℝ) (e1 : b - 12 * a = μ * a) (e2 : d + 28 * a = μ * b) (e3 : 0 = μ * d) :
      realW * (a • (realW * realW) + b • realW + d • 1) =
        μ • (a • (realW * realW) + b • realW + d • 1) := by
    have hl : realW * (a • (realW * realW) + b • realW + d • 1) =
        (b - 12 * a) • (realW * realW) + (d + 28 * a) • realW := by
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, realW_cubic, mul_one]
      module
    have hr : μ • (a • (realW * realW) + b • realW + d • (1 : Matrix FK.Idx FK.Idx ℝ)) =
        (μ * a) • (realW * realW) + (μ * b) • realW + (μ * d) • 1 := by module
    rw [hl, hr, e1, e2, ← e3, zero_smul, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · have := finrank_eigenspace_eq_trace realW (1 / 224) (-2 / 224) 0 (-14) (by norm_num)
      (hm _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    rw [ht] at this
    norm_num at this
    exact_mod_cast this
  · have := finrank_eigenspace_eq_trace realW (-1 / 28) (-12 / 28) 1 0 (by norm_num)
      (hm _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    rw [ht] at this
    norm_num at this
    exact_mod_cast this
  · have := finrank_eigenspace_eq_trace realW (1 / 32) (14 / 32) 0 2 (by norm_num)
      (hm _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    rw [ht] at this
    norm_num at this
    exact_mod_cast this

/-- **The spectrum of `W` is `{-14, 0, 2}`.** -/
theorem hasEigenvalue_realW_iff (μ : ℝ) :
    End.HasEigenvalue realW.mulVecLin μ ↔ μ = -14 ∨ μ = 0 ∨ μ = 2 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have h1 : realW *ᵥ x = μ • x := by simpa using hx.apply_eq_smul
    have h2 : (realW * (realW * realW)) *ᵥ x = (μ * μ * μ) • x := by
      simp only [← mulVec_mulVec, h1, mulVec_smul, smul_smul]
    rw [realW_cubic, add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, h1, mulVec_smul, h1,
      smul_smul, smul_smul, smul_smul, ← add_smul] at h2
    have h3 : _ = _ := smul_left_injective ℝ hx.2 h2
    have h4 : μ * ((μ - 2) * (μ + 14)) = 0 := by linear_combination -h3
    rcases mul_eq_zero.1 h4 with h | h
    · exact Or.inr (Or.inl h)
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl (by linarith)
  · obtain ⟨h1, h2, h3⟩ := finrank_eigenspace_realW
    have key (ν : ℝ) (h : finrank ℝ (End.eigenspace realW.mulVecLin ν) ≠ 0) :
        End.HasEigenvalue realW.mulVecLin ν := by
      rw [End.hasEigenvalue_iff]
      rintro e
      exact h (by rw [e, finrank_bot])
    rintro (rfl | rfl | rfl)
    · exact key _ (by rw [h1]; norm_num)
    · exact key _ (by rw [h2]; norm_num)
    · exact key _ (by rw [h3]; norm_num)

/-- **The gap of `W` is 14.** The least eigenvalue is `-14`, the least of the others is `0`, and the
ground states are the multiples of `FK.gs_vec`. -/
theorem realW_gap :
    IsLeast {μ | End.HasEigenvalue realW.mulVecLin μ} (-14) ∧
      IsLeast {μ | End.HasEigenvalue realW.mulVecLin μ ∧ μ ≠ -14} (-14 + 14) ∧
      End.eigenspace realW.mulVecLin (-14) =
        Submodule.span ℝ {fun i => (FK.gs_vec i : ℝ)} := by
  refine ⟨⟨(hasEigenvalue_realW_iff _).2 (Or.inl rfl), ?_⟩,
    ⟨⟨(hasEigenvalue_realW_iff _).2 (Or.inr (Or.inl (by norm_num))), by norm_num⟩, ?_⟩, ?_⟩
  · intro μ hμ
    rcases (hasEigenvalue_realW_iff _).1 hμ with h | h | h <;> rw [h] <;> norm_num
  · rintro μ ⟨hμ, hne⟩
    rcases (hasEigenvalue_realW_iff _).1 hμ with h | h | h
    · exact absurd h hne
    · rw [h]; norm_num
    · rw [h]; norm_num
  · symm
    have h0 : (fun i => (FK.gs_vec i : ℝ)) ≠ 0 := fun h => by
      have := congrFun h 0
      simp [FK.gs_vec] at this
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, End.mem_eigenspace_iff, mulVecLin_apply]
      funext i
      have h := congrArg (fun z : ℤ => (z : ℝ)) (congrFun FK.eigenvalue_ground i)
      simpa [realW, mulVec, dotProduct] using h
    · rw [finrank_span_singleton h0, finrank_eigenspace_realW.1]

end Spectrum

/-! ## 2. Doubly even self-dual codes -/

section Codes

/-- The number of modes in the support of `v`. It is Mathlib's `hammingNorm`
(`weight_eq_hammingNorm`), written as a sum. -/
def weight {n : ℕ} (v : Fin n → ZMod 2) : ℕ := ∑ i, (v i).val

/-- The weight is the Hamming norm. -/
theorem weight_eq_hammingNorm {n : ℕ} (v : Fin n → ZMod 2) : weight v = hammingNorm v := by
  rw [weight, hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize v i = b
  revert b
  decide

/-- The number of modes in the common support of `v` and `w`. -/
def overlap {n : ℕ} (v w : Fin n → ZMod 2) : ℕ := ∑ i, (v i).val * (w i).val

/-- The quadratic form of `stdQuadratic` is the weight modulo 4. -/
theorem stdQuadratic_q_eq_weight {n : ℕ} (v : Fin n → ZMod 2) :
    (stdQuadratic n).q v = (weight v : ZMod 4) := by
  change ∑ i, ((v i).val : ZMod 4) = _
  rw [weight, Nat.cast_sum]

/-- The bilinear form of `stdQuadratic` is the overlap modulo 2. -/
theorem stdQuadratic_B_eq_overlap {n : ℕ} (v w : Fin n → ZMod 2) :
    (stdQuadratic n).B v w = (overlap v w : ZMod 2) := by
  change ∑ i, v i * w i = _
  rw [overlap, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul, ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id, ZMod.cast_id]

/-- Four generators of the extended Hamming code `[8,4,4]`. -/
def hammingRow : Fin 4 → Fin 8 → ZMod 2 :=
  ![![1, 1, 1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1, 1, 1],
    ![1, 0, 1, 0, 1, 0, 1, 0]]

/-- The words on `8 k` modes whose `k` blocks of eight are all orthogonal to the four rows of the
Hamming code, which is its own orthogonal complement. -/
def hammingBlocks (k : ℕ) : Submodule (ZMod 2) (Fin (8 * k) → ZMod 2) where
  carrier := {v | ∀ j r, ∑ i, v (finProdFinEquiv (i, j)) * hammingRow r i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw j r
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hv j r, hw j r, add_zero]
  smul_mem' := by
    intro c v hv j r
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hv j r, mul_zero]

/-- On each block the quadratic form vanishes. -/
private theorem hamming_block_q : ∀ u : Fin 8 → ZMod 2,
    (∀ r, ∑ i, u i * hammingRow r i = 0) → ∑ i, ((u i).val : ZMod 4) = 0 := by
  decide +kernel

/-- **`8 ∣ n` exactly when there is a doubly even self-dual code of length `n`**: a subspace `L` of
`F₂ⁿ` on which the weight vanishes modulo 4 and which contains its orthogonal complement. Forward
direction by blocks of the Hamming code, backward direction by the Brown invariant: such an `L` is a
metaboliser of `stdQuadratic n`, whose Brown invariant is `n mod 8`. -/
theorem eight_dvd_iff_exists_metaboliser (n : ℕ) :
    8 ∣ n ↔ ∃ L : Submodule (ZMod 2) (Fin n → ZMod 2),
      (∀ v ∈ L, (stdQuadratic n).q v = 0) ∧
        ∀ v, (∀ w ∈ L, (stdQuadratic n).B v w = 0) → v ∈ L := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨hammingBlocks k, fun v hv => ?_, fun v hv j r => ?_⟩
    · change ∑ i, ((v i).val : ZMod 4) = 0
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
      exact Finset.sum_eq_zero fun j _ => hamming_block_q _ (hv j)
    · have hw := hv (fun m => if (finProdFinEquiv.symm m).2 = j then
        hammingRow r (finProdFinEquiv.symm m).1 else 0) ?_
      · replace hw : ∑ m, v m * (if (finProdFinEquiv.symm m).2 = j then
          hammingRow r (finProdFinEquiv.symm m).1 else 0) = 0 := hw
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right] at hw
        simpa using hw
      · intro j' r'
        by_cases h : j' = j
        · simp only [Equiv.symm_apply_apply, h, ite_true]
          revert r r'
          decide
        · simp [h]
  · rintro ⟨L, hq, hmax⟩
    classical
    have h := (stdQuadratic n).brown_eq_zero_of_metabolic L hq hmax
    rw [brown_stdQuadratic] at h
    exact (ZMod.natCast_eq_zero_iff n 8).1 h

/-- **Four modes**: the largest code with weights divisible by 4 has dimension 1. -/
theorem finrank_le_one_of_four (L : Submodule (ZMod 2) (Fin 4 → ZMod 2))
    (hL : ∀ v ∈ L, (stdQuadratic 4).q v = 0) : finrank (ZMod 2) L ≤ 1 := by
  have key : ∀ v : Fin 4 → ZMod 2, ∑ i, ((v i).val : ZMod 4) = 0 → v = 0 ∨ v = 1 := by
    decide +kernel
  have hle : L ≤ Submodule.span (ZMod 2) {1} := fun v hv => by
    rcases key v (hL v hv) with h | h
    · rw [h]; exact zero_mem _
    · rw [h]; exact Submodule.mem_span_singleton_self _
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton one_ne_zero).le

/-- The bound in `finrank_le_one_of_four` is attained by the line of the full word. -/
theorem exists_finrank_eq_one_of_four : ∃ L : Submodule (ZMod 2) (Fin 4 → ZMod 2),
    (∀ v ∈ L, (stdQuadratic 4).q v = 0) ∧ finrank (ZMod 2) L = 1 := by
  refine ⟨Submodule.span (ZMod 2) {1}, fun v hv => ?_, finrank_span_singleton one_ne_zero⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  change ∑ i, (((c • (1 : Fin 4 → ZMod 2)) i).val : ZMod 4) = 0
  clear hv
  revert c
  decide

end Codes

/-! ## 3. Majorana monomials -/

section Monomials

variable {A : Type*} [Ring A] {n : ℕ}

/-- `n` Majorana operators: each squares to one and different ones anticommute. -/
structure IsMajorana (γ : Fin n → A) : Prop where
  /-- Each operator squares to one. -/
  sq : ∀ a, γ a * γ a = 1
  /-- Different operators anticommute. -/
  anticomm : ∀ a b, a ≠ b → γ a * γ b = -(γ b * γ a)

/-- The product of the operators in the list `l` that lie in the support of `v`. -/
def listMonomial (γ : Fin n → A) (l : List (Fin n)) (v : Fin n → ZMod 2) : A :=
  (l.map fun i => γ i ^ (v i).val).prod

/-- The Majorana monomial on the support of `v`, with the factors in increasing order. -/
def monomial (γ : Fin n → A) (v : Fin n → ZMod 2) : A := listMonomial γ (List.finRange n) v

private theorem val_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b; decide

private theorem listMonomial_cons (γ : Fin n → A) (a : Fin n) (l : List (Fin n))
    (v : Fin n → ZMod 2) :
    listMonomial γ (a :: l) v = γ a ^ (v a).val * listMonomial γ l v := by
  simp [listMonomial]

private def listWeight (l : List (Fin n)) (v : Fin n → ZMod 2) : ℕ :=
  (l.map fun i => (v i).val).sum

private theorem listWeight_cons (a : Fin n) (l : List (Fin n)) (v : Fin n → ZMod 2) :
    listWeight (a :: l) v = (v a).val + listWeight l v := by
  simp [listWeight]

private theorem listWeight_finRange (v : Fin n → ZMod 2) :
    listWeight (List.finRange n) v = weight v := by
  rw [listWeight, weight, Fin.sum_univ_def]

/-- The monomial of the empty set is one. -/
theorem monomial_zero (γ : Fin n → A) : monomial γ 0 = 1 := by
  have key (l : List (Fin n)) : listMonomial γ l 0 = 1 := by
    induction l with
    | nil => simp [listMonomial]
    | cons a l ih => rw [listMonomial_cons, ih]; simp
  exact key _

variable [Algebra ℂ A] {γ : Fin n → A}

private theorem gen_mul_listMonomial_of_notMem (hγ : IsMajorana γ) (v : Fin n → ZMod 2)
    (a : Fin n) (l : List (Fin n)) (ha : a ∉ l) :
    γ a * listMonomial γ l v = (-1 : ℂ) ^ listWeight l v • (listMonomial γ l v * γ a) := by
  induction l with
  | nil => simp [listMonomial, listWeight]
  | cons b l ih =>
    rw [List.mem_cons, not_or] at ha
    rw [listMonomial_cons, listWeight_cons]
    rcases val_cases (v b) with h | h
    · simp only [h, ZMod.val_zero, pow_zero, one_mul, zero_add]
      exact ih ha.2
    · have h1 : (1 : ZMod 2).val = 1 := rfl
      rw [h, h1, pow_one, ← mul_assoc, hγ.anticomm a b ha.1, neg_mul, mul_assoc, ih ha.2,
        mul_smul_comm, mul_assoc, pow_add, pow_one, neg_one_mul, neg_smul]

private theorem gen_mul_listMonomial (hγ : IsMajorana γ) (v : Fin n → ZMod 2)
    (a : Fin n) (l : List (Fin n)) (hl : l.Nodup) (ha : a ∈ l) :
    γ a * listMonomial γ l v =
      (-1 : ℂ) ^ (listWeight l v + (v a).val) • (listMonomial γ l v * γ a) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [listMonomial_cons, listWeight_cons]
    by_cases hab : a = b
    · subst hab
      rw [← mul_assoc, (Commute.refl (γ a)).pow_right _ |>.eq, mul_assoc,
        gen_mul_listMonomial_of_notMem hγ v a l hl.1, mul_smul_comm, mul_assoc]
      congr 1
      rw [show (v a).val + listWeight l v + (v a).val = listWeight l v + 2 * (v a).val by ring,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    · have ha' : a ∈ l := (List.mem_cons.1 ha).resolve_left hab
      rcases val_cases (v b) with h | h
      · simp only [h, ZMod.val_zero, pow_zero, one_mul, zero_add]
        exact ih hl.2 ha'
      · have h1 : (1 : ZMod 2).val = 1 := rfl
        rw [h, h1, pow_one, ← mul_assoc, hγ.anticomm a b hab, neg_mul, mul_assoc, ih hl.2 ha',
          mul_smul_comm, mul_assoc, add_assoc, pow_add _ 1, pow_one, neg_one_mul, neg_smul]

/-- A Majorana operator passes a monomial with the sign `(-1)^(|v| + v a)`. -/
theorem gen_mul_monomial (hγ : IsMajorana γ) (v : Fin n → ZMod 2) (a : Fin n) :
    γ a * monomial γ v = (-1 : ℂ) ^ (weight v + (v a).val) • (monomial γ v * γ a) := by
  have h := gen_mul_listMonomial hγ v a _ (List.nodup_finRange n) (List.mem_finRange a)
  rwa [listWeight_finRange] at h

/-- **The exchange sign of two monomials**: `M_v M_w = (-1)^(|v| |w| + |v ∩ w|) M_w M_v`. -/
theorem monomial_mul_comm (hγ : IsMajorana γ) (v w : Fin n → ZMod 2) :
    monomial γ v * monomial γ w =
      (-1 : ℂ) ^ (weight v * weight w + overlap v w) • (monomial γ w * monomial γ v) := by
  have key (l : List (Fin n)) : listMonomial γ l v * monomial γ w =
      (-1 : ℂ) ^ ((l.map fun i => (v i).val * (weight w + (w i).val)).sum) •
        (monomial γ w * listMonomial γ l v) := by
    induction l with
    | nil => simp [listMonomial]
    | cons a l ih =>
      rw [listMonomial_cons, List.map_cons, List.sum_cons]
      rcases val_cases (v a) with h | h
      · simp only [h, ZMod.val_zero, pow_zero, one_mul, zero_mul, zero_add]
        exact ih
      · have h1 : (1 : ZMod 2).val = 1 := rfl
        rw [h, h1, pow_one, one_mul, mul_assoc, ih, mul_smul_comm, ← mul_assoc,
          gen_mul_monomial hγ w a, smul_mul_assoc, smul_smul, mul_assoc, ← pow_add]
        congr 2
        ring
  have h := key (List.finRange n)
  rw [← Fin.sum_univ_def] at h
  rw [monomial, h]
  congr 2
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rfl

/-- The square of a monomial is `(-1)^(k (k - 1) / 2)` for weight `k`. -/
theorem monomial_mul_self (hγ : IsMajorana γ) (v : Fin n → ZMod 2) :
    monomial γ v * monomial γ v = (-1 : ℂ) ^ (weight v).choose 2 • (1 : A) := by
  have key (l : List (Fin n)) (hl : l.Nodup) : listMonomial γ l v * listMonomial γ l v =
      (-1 : ℂ) ^ (listWeight l v).choose 2 • (1 : A) := by
    induction l with
    | nil => simp [listMonomial, listWeight]
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [listMonomial_cons, listWeight_cons]
      rcases val_cases (v a) with h | h
      · simp only [h, ZMod.val_zero, pow_zero, one_mul, zero_add]
        exact ih hl.2
      · have h1 : (1 : ZMod 2).val = 1 := rfl
        rw [h, h1, pow_one]
        nth_rewrite 1 [gen_mul_listMonomial_of_notMem hγ v a l hl.1]
        rw [smul_mul_assoc, mul_assoc, ← mul_assoc (γ a), hγ.sq, one_mul, ih hl.2, smul_smul,
          add_comm 1, Nat.choose_succ_succ' _ 1, Nat.choose_one_right, pow_add]
  have h := key _ (List.nodup_finRange n)
  rwa [listWeight_finRange] at h

/-- The product of two monomials is, up to a sign, the monomial of the sum. -/
theorem exists_monomial_mul (hγ : IsMajorana γ) (v w : Fin n → ZMod 2) :
    ∃ m : ℕ, monomial γ v * monomial γ w = (-1 : ℂ) ^ m • monomial γ (v + w) := by
  have key (l : List (Fin n)) (hl : l.Nodup) : ∃ m : ℕ,
      listMonomial γ l v * listMonomial γ l w = (-1 : ℂ) ^ m • listMonomial γ l (v + w) := by
    induction l with
    | nil => exact ⟨0, by simp [listMonomial]⟩
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      obtain ⟨m, hm⟩ := ih hl.2
      have h1 : (1 : ZMod 2).val = 1 := rfl
      have h2 : ((1 : ZMod 2) + 1).val = 0 := rfl
      simp only [listMonomial_cons, Pi.add_apply]
      have hp : listMonomial γ l v * γ a =
          (-1 : ℂ) ^ listWeight l v • (γ a * listMonomial γ l v) := by
        rw [gen_mul_listMonomial_of_notMem hγ v a l hl.1, smul_smul, ← mul_pow]
        simp
      rcases val_cases (v a) with h | h <;> rcases val_cases (w a) with h' | h' <;>
        simp only [h, h', h1, h2, ZMod.val_zero, pow_zero, pow_one, one_mul, zero_add, add_zero]
      · exact ⟨m, hm⟩
      · refine ⟨listWeight l v + m, ?_⟩
        rw [← mul_assoc, hp, smul_mul_assoc, mul_assoc, hm, mul_smul_comm, smul_smul, pow_add]
      · exact ⟨m, by rw [mul_assoc, hm, mul_smul_comm]⟩
      · refine ⟨listWeight l v + m, ?_⟩
        rw [mul_assoc, ← mul_assoc _ (γ a), hp, smul_mul_assoc, mul_smul_comm, mul_assoc,
          ← mul_assoc (γ a), hγ.sq, one_mul, hm, smul_smul, pow_add]
  exact key _ (List.nodup_finRange n)

private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_pow]
  simp

private theorem monomial_ne_zero [Nontrivial A] (hγ : IsMajorana γ) (v : Fin n → ZMod 2) :
    monomial γ v ≠ 0 := by
  intro h
  have h1 := monomial_mul_self hγ v
  rw [h, mul_zero] at h1
  exact smul_ne_zero (pow_ne_zero _ (by norm_num)) one_ne_zero h1.symm

/-- **Two monomials, one of them of even weight, commute exactly when their overlap is even.** -/
theorem commute_monomial_iff [Nontrivial A] (hγ : IsMajorana γ) {v w : Fin n → ZMod 2}
    (hv : Even (weight v)) : Commute (monomial γ v) (monomial γ w) ↔ Even (overlap v w) := by
  have h := monomial_mul_comm hγ v w
  rw [pow_add, (hv.mul_right _).neg_one_pow, one_mul] at h
  constructor
  · intro hc
    by_contra ho
    rw [(Nat.not_even_iff_odd.1 ho).neg_one_pow, hc.eq] at h
    have h2 : (2 : ℂ) • (monomial γ w * monomial γ v) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      rw [neg_one_smul, neg_add_cancel]
    have h3 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h4 : monomial γ w * (monomial γ w * monomial γ v) = 0 := by rw [h3, mul_zero]
    rw [← mul_assoc, monomial_mul_self hγ, smul_mul_assoc, one_mul] at h4
    exact monomial_ne_zero hγ v
      ((smul_eq_zero.1 h4).resolve_left (pow_ne_zero _ (by norm_num)))
  · intro ho
    rw [ho.neg_one_pow, one_smul] at h
    exact h

/-- The monomial with the phase `i^(k (k - 1) / 2)`, `k` the weight, which makes it an involution
and, for Hermitian operators, Hermitian. -/
def phasedMonomial (γ : Fin n → A) (v : Fin n → ZMod 2) : A :=
  Complex.I ^ (weight v).choose 2 • monomial γ v

/-- The phased monomial squares to one. -/
theorem phasedMonomial_mul_self (hγ : IsMajorana γ) (v : Fin n → ZMod 2) :
    phasedMonomial γ v * phasedMonomial γ v = 1 := by
  rw [phasedMonomial, smul_mul_smul_comm, monomial_mul_self hγ, smul_smul, ← mul_pow, ← mul_pow,
    Complex.I_mul_I]
  simp

/-- **Time reversal.** Let `τ` be an antilinear multiplicative map that fixes every Majorana
operator. It multiplies the phased monomial of weight `k` by `(-1)^(k (k - 1) / 2)`. -/
theorem timeReversal_phasedMonomial (τ : A →+* A) (hτ : ∀ (c : ℂ) x, τ (c • x) = star c • τ x)
    (hτγ : ∀ a, τ (γ a) = γ a) (v : Fin n → ZMod 2) :
    τ (phasedMonomial γ v) = (-1 : ℂ) ^ (weight v).choose 2 • phasedMonomial γ v := by
  have h : τ (monomial γ v) = monomial γ v := by
    rw [monomial, listMonomial, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [hτγ]
  rw [phasedMonomial, hτ, h, smul_smul, star_pow, ← mul_pow]
  simp

/-- **A Hermitian monomial of even weight is invariant under time reversal exactly when its weight
is divisible by four.** -/
theorem timeReversal_invariant_iff [Nontrivial A] (hγ : IsMajorana γ) (τ : A →+* A)
    (hτ : ∀ (c : ℂ) x, τ (c • x) = star c • τ x) (hτγ : ∀ a, τ (γ a) = γ a)
    {v : Fin n → ZMod 2} (hv : Even (weight v)) :
    τ (phasedMonomial γ v) = phasedMonomial γ v ↔ 4 ∣ weight v := by
  rw [timeReversal_phasedMonomial τ hτ hτγ]
  obtain ⟨j, hj⟩ := hv
  have hc : (weight v).choose 2 = j * (2 * j - 1) := by
    rw [hj, Nat.choose_two_right, ← two_mul, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  have hpar : Even ((weight v).choose 2) ↔ 4 ∣ weight v := by
    rw [hc, hj, Nat.even_mul]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, hi⟩)
      · exact ⟨i, by ring⟩
      · exact ⟨0, by omega⟩
    · rintro ⟨i, hi⟩
      exact Or.inl ⟨i, by omega⟩
  rw [← hpar]
  constructor
  · intro h
    by_contra ho
    rw [(Nat.not_even_iff_odd.1 ho).neg_one_pow] at h
    have h2 : (2 : ℂ) • phasedMonomial γ v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h]
      rw [neg_one_smul, neg_add_cancel]
    have h3 := phasedMonomial_mul_self hγ v
    rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, mul_zero] at h3
    exact zero_ne_one h3
  · intro h
    rw [h.neg_one_pow, one_smul]

/-- If the Majorana operators are self-adjoint, so are the phased monomials. -/
theorem star_phasedMonomial [StarRing A] [StarModule ℂ A] (hγ : IsMajorana γ)
    (hs : ∀ a, star (γ a) = γ a) (v : Fin n → ZMod 2) :
    star (phasedMonomial γ v) = phasedMonomial γ v := by
  have key (l : List (Fin n)) : star (listMonomial γ l v) * listMonomial γ l v = 1 := by
    induction l with
    | nil => simp [listMonomial]
    | cons a l ih =>
      rw [listMonomial_cons, star_mul, star_pow, hs]
      have h1 : γ a ^ (v a).val * γ a ^ (v a).val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, pow_two, hγ.sq, one_pow]
      rw [mul_assoc, ← mul_assoc (γ a ^ _), h1, one_mul, ih]
  have h := phasedMonomial_mul_self hγ v
  have h2 : star (phasedMonomial γ v) * phasedMonomial γ v = 1 := by
    rw [phasedMonomial, star_smul, smul_mul_smul_comm, star_pow, ← mul_pow]
    rw [show monomial γ v = listMonomial γ (List.finRange n) v from rfl, key]
    simp
  calc star (phasedMonomial γ v)
      = star (phasedMonomial γ v) * (phasedMonomial γ v * phasedMonomial γ v) := by
        rw [h, mul_one]
    _ = phasedMonomial γ v := by rw [← mul_assoc, h2, one_mul]

end Monomials

/-! ## 4. Common eigenspaces -/

section Eigenspaces

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {γ : Fin n → Matrix ι ι ℂ}

private theorem weight_dvd_iff {v : Fin n → ZMod 2} :
    (stdQuadratic n).q v = 0 ↔ 4 ∣ weight v := by
  rw [stdQuadratic_q_eq_weight, ZMod.natCast_eq_zero_iff]

private theorem add_self_vec (w : Fin n → ZMod 2) : w + w = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (w i)

private theorem even_of_dvd {v : Fin n → ZMod 2} (h : 4 ∣ weight v) : Even (weight v) :=
  even_iff_two_dvd.2 (dvd_trans (by norm_num) h)

private theorem monomial_sq_of_dvd (hγ : IsMajorana γ) {v : Fin n → ZMod 2}
    (h : 4 ∣ weight v) : monomial γ v * monomial γ v = 1 := by
  obtain ⟨k, hk⟩ := h
  have : (weight v).choose 2 = 2 * (k * (4 * k - 1)) := by
    rw [hk, Nat.choose_two_right, show 4 * k * (4 * k - 1) = 2 * (2 * (k * (4 * k - 1))) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  rw [monomial_mul_self hγ, this, pow_mul, neg_one_sq, one_pow, one_smul]

/-- The trace of a monomial of even weight vanishes, unless the monomial is empty. -/
theorem trace_monomial_eq_zero (hγ : IsMajorana γ) {v : Fin n → ZMod 2} (hv : v ≠ 0)
    (he : Even (weight v)) : trace (monomial γ v) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have ha1 : v a = 1 := (val_cases _).resolve_left ha
  have h := gen_mul_monomial hγ v a
  rw [ha1, show (1 : ZMod 2).val = 1 from rfl, he.add_one.neg_one_pow, neg_one_smul] at h
  have h1 : trace (γ a * monomial γ v * γ a) = trace (monomial γ v) := by
    rw [trace_mul_comm, ← mul_assoc, hγ.sq, one_mul]
  rw [h, neg_mul, mul_assoc, hγ.sq, mul_one, trace_neg] at h1
  linear_combination (-1 / 2 : ℂ) * h1

/-- The common eigenspace of the monomials of `L` with the eigenvalues `χ`. -/
def jointEigenspace (γ : Fin n → Matrix ι ι ℂ) (L : Submodule (ZMod 2) (Fin n → ZMod 2))
    (χ : (Fin n → ZMod 2) → ℂ) : Submodule ℂ (ι → ℂ) where
  carrier := {ψ | ∀ v ∈ L, monomial γ v *ᵥ ψ = χ v • ψ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy v hv
    rw [mulVec_add, hx v hv, hy v hv, smul_add]
  smul_mem' := by
    intro c x hx v hv
    rw [mulVec_smul, hx v hv, smul_comm]

private theorem mem_jointEigenspace {L : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {χ : (Fin n → ZMod 2) → ℂ} {ψ : ι → ℂ} :
    ψ ∈ jointEigenspace γ L χ ↔ ∀ v ∈ L, monomial γ v *ᵥ ψ = χ v • ψ := Iff.rfl

open Classical in
/-- The sum of `χ v M_v` over the code `L`. -/
private noncomputable def codeSum (γ : Fin n → Matrix ι ι ℂ)
    (L : Submodule (ZMod 2) (Fin n → ZMod 2)) (χ : (Fin n → ZMod 2) → ℂ) : Matrix ι ι ℂ :=
  ∑ v ∈ Finset.univ.filter (· ∈ L), χ v • monomial γ v

open Classical in
private theorem card_filter_code (L : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Finset.univ.filter (· ∈ L)).card = 2 ^ finrank (ZMod 2) L := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := L)
  rw [ZMod.card] at h
  rw [← h, Fintype.card_subtype]

section Character

variable {L : Submodule (ZMod 2) (Fin n → ZMod 2)} {χ : (Fin n → ZMod 2) → ℂ}
  (hγ : IsMajorana γ) (hL : ∀ v ∈ L, 4 ∣ weight v) (hne : jointEigenspace γ L χ ≠ ⊥)

include hγ hL hne

private theorem char_sq {v : Fin n → ZMod 2} (hv : v ∈ L) : χ v * χ v = 1 := by
  obtain ⟨ψ, hψ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h : monomial γ v *ᵥ (monomial γ v *ᵥ ψ) = ψ := by
    rw [mulVec_mulVec, monomial_sq_of_dvd hγ (hL v hv), one_mulVec]
  rw [hψ v hv, mulVec_smul, hψ v hv, smul_smul] at h
  exact smul_left_injective ℂ h0 (h.trans (one_smul ℂ ψ).symm)

omit hγ hL in
private theorem char_zero : χ 0 = 1 := by
  obtain ⟨ψ, hψ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h := hψ 0 (zero_mem _)
  rw [monomial_zero, one_mulVec] at h
  exact smul_left_injective ℂ h0 (h.symm.trans (one_smul ℂ ψ).symm)

private theorem monomial_mul_codeSum {w : Fin n → ZMod 2} (hw : w ∈ L) :
    monomial γ w * codeSum γ L χ = χ w • codeSum γ L χ := by
  classical
  rw [codeSum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_nbij' (w + ·) (w + ·) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact add_mem hw hv
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact add_mem hw hv
  · intro v _
    rw [← add_assoc, add_self_vec, zero_add]
  · intro v _
    rw [← add_assoc, add_self_vec, zero_add]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨m, hm⟩ := exists_monomial_mul hγ w v
    obtain ⟨ψ, hψ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h : monomial γ w *ᵥ (monomial γ v *ᵥ ψ) =
        ((-1 : ℂ) ^ m * χ (w + v)) • ψ := by
      rw [mulVec_mulVec, hm, smul_mulVec, hψ _ (add_mem hw hv), smul_smul]
    rw [hψ v hv, mulVec_smul, hψ w hw, smul_smul] at h
    have h1 : χ v * χ w = (-1 : ℂ) ^ m * χ (w + v) := smul_left_injective ℂ h0 h
    have h2 := char_sq hγ hL hne hw
    have h3 := neg_one_pow_mul_self m
    rw [mul_smul_comm, hm, smul_smul, smul_smul]
    congr 1
    linear_combination (-(χ v) * (-1 : ℂ) ^ m) * h2 + ((-1 : ℂ) ^ m * χ w) * h1 +
      χ w * χ (w + v) * h3

private theorem isProj_codeSum : LinearMap.IsProj (jointEigenspace γ L χ)
    (((2 : ℂ) ^ finrank (ZMod 2) L)⁻¹ • codeSum γ L χ).mulVecLin := by
  classical
  refine ⟨fun x v hv => ?_, fun x hx => ?_⟩
  · rw [mulVecLin_apply, mulVec_mulVec, mul_smul_comm, monomial_mul_codeSum hγ hL hne hv,
      smul_comm, smul_mulVec]
  · rw [mulVecLin_apply, smul_mulVec, codeSum, sum_mulVec]
    have h : ∀ v ∈ Finset.univ.filter (· ∈ L), (χ v • monomial γ v) *ᵥ x = x := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [smul_mulVec, hx v hv, smul_smul, char_sq hγ hL hne hv, one_smul]
    rw [Finset.sum_congr rfl h, Finset.sum_const, card_filter_code, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

/-- **The common eigenspaces.** Let `L` be a code with weights divisible by 4. Every nonzero common
eigenspace of the monomials of `L` has dimension `D / 2^(dim L)` on a space of dimension `D`. For
`D = 2^(n/2)` this is `2^(n/2 - dim L)`. -/
theorem finrank_jointEigenspace_mul :
    finrank ℂ (jointEigenspace γ L χ) * 2 ^ finrank (ZMod 2) L = Fintype.card ι := by
  classical
  have h := (isProj_codeSum hγ hL hne).trace
  rw [trace_mulVecLin_eq, Matrix.trace_smul, codeSum, trace_sum,
    Finset.sum_eq_single_of_mem (0 : Fin n → ZMod 2) (by simp)] at h
  · rw [Matrix.trace_smul, monomial_zero, trace_one, char_zero hne, one_smul, smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ two_ne_zero)] at h
    have h' : (Fintype.card ι : ℂ) =
        ((2 ^ finrank (ZMod 2) L * finrank ℂ (jointEigenspace γ L χ) : ℕ) : ℂ) := by
      rw [h]; push_cast; rfl
    rw [mul_comm]
    exact (Nat.cast_injective h').symm
  · intro v hv h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [Matrix.trace_smul, trace_monomial_eq_zero hγ h0 (even_of_dvd (hL v hv)), smul_zero]

end Character

/-- **Four modes stay degenerate.** On the four-dimensional space of four Majorana modes every
nonzero common eigenspace of commuting symmetric monomials has at least dimension two. -/
theorem two_le_finrank_jointEigenspace_of_four {γ : Fin 4 → Matrix ι ι ℂ} (hγ : IsMajorana γ)
    (hcard : Fintype.card ι = 4) {L : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    {χ : (Fin 4 → ZMod 2) → ℂ} (hL : ∀ v ∈ L, 4 ∣ weight v) (hne : jointEigenspace γ L χ ≠ ⊥) :
    2 ≤ finrank ℂ (jointEigenspace γ L χ) := by
  have h := finrank_jointEigenspace_mul hγ hL hne
  have h1 := finrank_le_one_of_four L fun v hv => weight_dvd_iff.2 (hL v hv)
  rw [hcard] at h
  generalize finrank (ZMod 2) L = d at h h1
  interval_cases d <;> omega

/-! ## 5. Commuting monomial Hamiltonians -/

/-- The Hamiltonian `∑ c_v M_v` with real coefficients. -/
noncomputable def hamiltonian (γ : Fin n → Matrix ι ι ℂ) (c : (Fin n → ZMod 2) → ℝ) :
    Matrix ι ι ℂ := ∑ v, (c v : ℂ) • monomial γ v

/-- The terms that occur in the Hamiltonian have a weight divisible by four, so they are bosonic,
Hermitian and invariant under time reversal, and they commute with each other. -/
structure IsSymmetricCommuting (γ : Fin n → Matrix ι ι ℂ) (c : (Fin n → ZMod 2) → ℝ) : Prop where
  /-- The weights are divisible by four. -/
  four_dvd : ∀ v, c v ≠ 0 → 4 ∣ weight v
  /-- The terms commute. -/
  comm : ∀ v w, c v ≠ 0 → c w ≠ 0 → Commute (monomial γ v) (monomial γ w)

/-- Such a Hamiltonian is Hermitian, if the Majorana operators are. -/
theorem isHermitian_hamiltonian (hγ : IsMajorana γ) (hs : ∀ a, (γ a).IsHermitian)
    {c : (Fin n → ZMod 2) → ℝ} (hc : IsSymmetricCommuting γ c) :
    (hamiltonian γ c).IsHermitian := by
  rw [IsHermitian, hamiltonian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : c v = 0
  · simp [hv]
  obtain ⟨k, hk⟩ := hc.four_dvd v hv
  have hch : (weight v).choose 2 = 2 * (k * (4 * k - 1)) := by
    rw [hk, Nat.choose_two_right, show 4 * k * (4 * k - 1) = 2 * (2 * (k * (4 * k - 1))) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  have h : star (phasedMonomial γ v) = phasedMonomial γ v :=
    star_phasedMonomial hγ (fun a => hs a) v
  have hI : star (Complex.I ^ (weight v).choose 2) = Complex.I ^ (weight v).choose 2 := by
    rw [hch, pow_mul, Complex.I_sq]
    simp
  rw [phasedMonomial, star_smul, hI] at h
  have h' : (monomial γ v)ᴴ = monomial γ v :=
    smul_right_injective _ (pow_ne_zero _ Complex.I_ne_zero) h
  rw [conjTranspose_smul, h']
  simp

/-- Such a Hamiltonian is invariant under time reversal, an antilinear multiplicative map that
fixes the Majorana operators. This needs the real coefficients only; the condition on the weights is
what makes the terms Hermitian. -/
theorem timeReversal_hamiltonian (τ : Matrix ι ι ℂ →+* Matrix ι ι ℂ)
    (hτ : ∀ (c : ℂ) x, τ (c • x) = star c • τ x) (hτγ : ∀ a, τ (γ a) = γ a)
    (c : (Fin n → ZMod 2) → ℝ) : τ (hamiltonian γ c) = hamiltonian γ c := by
  rw [hamiltonian, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : τ (monomial γ v) = monomial γ v := by
    rw [monomial, listMonomial, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [hτγ]
  rw [hτ, h]
  simp

/-- The standard bilinear form on `F₂ⁿ`, as a bilinear map. -/
private def stdB (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (stdQuadratic n).B (stdQuadratic n).B_add_left
    (fun c x y => by
      change ∑ i, c * x i * y i = c * ∑ i, x i * y i
      simp only [Finset.mul_sum, mul_assoc])
    (stdQuadratic n).B_add_right
    (fun c x y => by
      change ∑ i, x i * (c * y i) = c * ∑ i, x i * y i
      simp only [Finset.mul_sum, mul_left_comm])

private theorem finrank_orthogonal_eq_sub (L : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    finrank (ZMod 2) ((stdB n).orthogonal L) = n - finrank (ZMod 2) L := by
  have hs : (stdB n).Nondegenerate := by
    refine ⟨fun x h => (stdQuadratic n).nondeg x h, fun x h => (stdQuadratic n).nondeg x ?_⟩
    exact fun y => ((stdQuadratic n).B_symm x y).trans (h y)
  rw [LinearMap.BilinForm.finrank_orthogonal hs]
  simp

private theorem le_orthogonal {L : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hL : ∀ v ∈ L, 4 ∣ weight v) : L ≤ (stdB n).orthogonal L := fun _ hv _ hw =>
  B_eq_zero_of_q_eq_zero _ (fun l hl => weight_dvd_iff.2 (hL l hl)) hw hv

/-- A code with weights divisible by four and dimension `n/2` contains its orthogonal
complement. -/
private theorem mem_of_orthogonal {m : ℕ} {L : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hL : ∀ v ∈ L, 4 ∣ weight v) (hd : finrank (ZMod 2) L = m) (v : Fin (2 * m) → ZMod 2)
    (hv : ∀ w ∈ L, (stdQuadratic (2 * m)).B v w = 0) : v ∈ L := by
  have h : L = (stdB (2 * m)).orthogonal L :=
    Submodule.eq_of_le_of_finrank_eq (le_orthogonal hL)
      (by rw [finrank_orthogonal_eq_sub, hd]; omega)
  rw [h]
  exact fun w hw => ((stdQuadratic (2 * m)).B_symm w v).trans (hv w hw)

/-- **A simple eigenvalue forces `8 ∣ n`.** Let `n = 2 m` Majorana operators act on a space of
dimension `2^m`. If a Hamiltonian from commuting symmetric monomials has any eigenvalue without
degeneracy, then `n` is divisible by eight. -/
theorem eight_dvd_of_simple_eigenvalue {m : ℕ} {γ : Fin (2 * m) → Matrix ι ι ℂ}
    (hγ : IsMajorana γ) (hcard : Fintype.card ι = 2 ^ m) {c : (Fin (2 * m) → ZMod 2) → ℝ}
    (hc : IsSymmetricCommuting γ c) {E : ℂ}
    (hE : finrank ℂ (End.eigenspace (hamiltonian γ c).mulVecLin E) = 1) : 8 ∣ 2 * m := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hcard]; positivity)
  set Q := stdQuadratic (2 * m) with hQ
  set S : Set (Fin (2 * m) → ZMod 2) := {v | c v ≠ 0} with hS
  have hBS : ∀ v ∈ S, ∀ w ∈ S, Q.B v w = 0 := fun v hv w hw => by
    rw [hQ, stdQuadratic_B_eq_overlap, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.1
      ((commute_monomial_iff hγ (even_of_dvd (hc.four_dvd v hv))).1 (hc.comm v w hv hw))
  have hB0 (v : Fin (2 * m) → ZMod 2) : Q.B v 0 = 0 := (Q.B_symm _ _).trans (Q.B_zero_left v)
  have hBs (a : ZMod 2) (v w : Fin (2 * m) → ZMod 2) (h : Q.B v w = 0) : Q.B v (a • w) = 0 := by
    rcases val_cases a with rfl | rfl
    · rw [zero_smul]; exact hB0 v
    · rwa [one_smul]
  have hB1 : ∀ v ∈ S, ∀ w ∈ Submodule.span (ZMod 2) S, Q.B v w = 0 := fun v hv w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw => exact hBS v hv w hw
    | zero => exact hB0 v
    | add x y _ _ hx hy => rw [Q.B_add_right, hx, hy, add_zero]
    | smul a x _ hx => exact hBs a v x hx
  have hB2 : ∀ v ∈ Submodule.span (ZMod 2) S, ∀ w ∈ Submodule.span (ZMod 2) S, Q.B v w = 0 := by
    intro v hv w hw
    rw [Q.B_symm]
    induction hv using Submodule.span_induction with
    | mem v hv => rw [Q.B_symm]; exact hB1 v hv w hw
    | zero => exact hB0 w
    | add x y _ _ hx hy => rw [Q.B_add_right, hx, hy, add_zero]
    | smul a x _ hx => exact hBs a w x hx
  have hq : ∀ v ∈ Submodule.span (ZMod 2) S, Q.q v = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => exact weight_dvd_iff.2 (hc.four_dvd v hv)
    | zero => exact Q.q_zero
    | add x y hx' hy' hx hy =>
      rw [Q.refine', hx, hy, hB2 x hx' y hy']
      decide
    | smul a x _ hx =>
      rcases val_cases a with rfl | rfl
      · rw [zero_smul]; exact Q.q_zero
      · rwa [one_smul]
  have hL : ∀ v ∈ Submodule.span (ZMod 2) S, 4 ∣ weight v := fun v hv =>
    weight_dvd_iff.1 (hq v hv)
  obtain ⟨⟨ψ, hψ⟩, h0, hspan⟩ := finrank_eq_one_iff'.1 hE
  have h0' : ψ ≠ 0 := fun h => h0 (Subtype.ext h)
  have hev : ∀ w ∈ Submodule.span (ZMod 2) S, ∃ a : ℂ, monomial γ w *ᵥ ψ = a • ψ := by
    intro w hw
    have hcomm : hamiltonian γ c * monomial γ w = monomial γ w * hamiltonian γ c := by
      rw [hamiltonian, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : c v = 0
      · simp [hv]
      · have ho := hB1 v hv w hw
        rw [hQ, stdQuadratic_B_eq_overlap, ZMod.natCast_eq_zero_iff] at ho
        rw [smul_mul_assoc, mul_smul_comm, ((commute_monomial_iff hγ
          (even_of_dvd (hc.four_dvd v hv))).2 (even_iff_two_dvd.2 ho)).eq]
    have hmem : monomial γ w *ᵥ ψ ∈ End.eigenspace (hamiltonian γ c).mulVecLin E := by
      rw [End.mem_eigenspace_iff, mulVecLin_apply] at hψ ⊢
      rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hψ, mulVec_smul]
    obtain ⟨a, ha⟩ := hspan ⟨_, hmem⟩
    exact ⟨a, (congrArg Subtype.val ha).symm⟩
  choose! χ hχ using hev
  have hmem : ψ ∈ jointEigenspace γ (Submodule.span (ZMod 2) S) χ := hχ
  have hne : jointEigenspace γ (Submodule.span (ZMod 2) S) χ ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨ψ, hmem, h0'⟩
  have hsum (φ : ι → ℂ) (hφ : φ ∈ jointEigenspace γ (Submodule.span (ZMod 2) S) χ) :
      hamiltonian γ c *ᵥ φ = (∑ v, (c v : ℂ) * χ v) • φ := by
    rw [hamiltonian, sum_mulVec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : c v = 0
    · simp [hv]
    · rw [smul_mulVec, hφ v (Submodule.subset_span hv), smul_smul]
  have hEs : ∑ v, (c v : ℂ) * χ v = E := by
    rw [End.mem_eigenspace_iff, mulVecLin_apply, hsum ψ hmem] at hψ
    exact smul_left_injective ℂ h0' hψ
  have hle : jointEigenspace γ (Submodule.span (ZMod 2) S) χ ≤
      End.eigenspace (hamiltonian γ c).mulVecLin E := fun φ hφ => by
    rw [End.mem_eigenspace_iff, mulVecLin_apply, hsum φ hφ, hEs]
  have h1 : finrank ℂ (jointEigenspace γ (Submodule.span (ZMod 2) S) χ) = 1 := by
    refine le_antisymm ((Submodule.finrank_mono hle).trans hE.le) ?_
    exact Nat.one_le_iff_ne_zero.2 fun h => hne (Submodule.finrank_eq_zero.1 h)
  have hdim := finrank_jointEigenspace_mul hγ hL hne
  rw [h1, one_mul, hcard] at hdim
  exact (eight_dvd_iff_exists_metaboliser (2 * m)).2
    ⟨_, hq, mem_of_orthogonal hL (Nat.pow_right_injective le_rfl hdim)⟩

/-- A finite set of commuting monomials with weights divisible by four has a common eigenvector. -/
private theorem exists_common_eigenvector [Nonempty ι] (hγ : IsMajorana γ)
    {L : Submodule (ZMod 2) (Fin n → ZMod 2)} (hL : ∀ v ∈ L, 4 ∣ weight v)
    (s : Finset (Fin n → ZMod 2)) (hs : ∀ v ∈ s, v ∈ L) :
    ∃ ψ : ι → ℂ, ψ ≠ 0 ∧ ∀ v ∈ s, ∃ a : ℂ, monomial γ v *ᵥ ψ = a • ψ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert w s _ ih =>
    obtain ⟨ψ, h0, h⟩ := ih fun v hv => hs v (Finset.mem_insert_of_mem hv)
    have hw := hs w (Finset.mem_insert_self _ _)
    by_cases hφ : ψ + monomial γ w *ᵥ ψ = 0
    · refine ⟨ψ, h0, fun v hv => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ⟨-1, by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right hφ⟩
      · exact h v hv
    · refine ⟨_, hφ, fun v hv => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · refine ⟨1, ?_⟩
        rw [mulVec_add, mulVec_mulVec, monomial_sq_of_dvd hγ (hL v hw), one_mulVec, one_smul,
          add_comm]
      · obtain ⟨a, ha⟩ := h v hv
        refine ⟨a, ?_⟩
        have hvL := hs v (Finset.mem_insert_of_mem hv)
        have ho : (stdQuadratic n).B v w = 0 :=
          B_eq_zero_of_q_eq_zero _ (fun l hl => weight_dvd_iff.2 (hL l hl)) hvL hw
        rw [stdQuadratic_B_eq_overlap, ZMod.natCast_eq_zero_iff] at ho
        have hcm := (commute_monomial_iff hγ (even_of_dvd (hL v hvL))).2 (even_iff_two_dvd.2 ho)
        rw [mulVec_add, ha, mulVec_mulVec, hcm.eq, ← mulVec_mulVec, ha, mulVec_smul, smul_add]

/-- **Eight modes can be gapped.** If `8 ∣ 2 m`, there is a Hamiltonian from commuting symmetric
monomials with a unique ground state of energy `-2^m`, and every other energy is zero. -/
theorem exists_unique_ground_state {m : ℕ} {γ : Fin (2 * m) → Matrix ι ι ℂ}
    (hγ : IsMajorana γ) (hcard : Fintype.card ι = 2 ^ m) (h8 : 8 ∣ 2 * m) :
    ∃ c : (Fin (2 * m) → ZMod 2) → ℝ, IsSymmetricCommuting γ c ∧
      finrank ℂ (End.eigenspace (hamiltonian γ c).mulVecLin (-2 ^ m)) = 1 ∧
      ∀ μ, End.HasEigenvalue (hamiltonian γ c).mulVecLin μ → μ = -2 ^ m ∨ μ = 0 := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hcard]; positivity)
  obtain ⟨L, hq, hmax⟩ := (eight_dvd_iff_exists_metaboliser (2 * m)).1 h8
  have hL : ∀ v ∈ L, 4 ∣ weight v := fun v hv => weight_dvd_iff.1 (hq v hv)
  have hdim : finrank (ZMod 2) L = m := by
    have h : L = (stdB (2 * m)).orthogonal L := le_antisymm (le_orthogonal hL) fun v hv =>
      hmax v fun w hw => ((stdQuadratic (2 * m)).B_symm v w).trans (hv w hw)
    have h1 := finrank_orthogonal_eq_sub L
    rw [← h] at h1
    have h2 := Submodule.finrank_le L
    rw [finrank_fin_fun] at h2
    omega
  obtain ⟨ψ, h0, hψ⟩ := exists_common_eigenvector hγ hL (Finset.univ.filter (· ∈ L))
    (by simp)
  have hψ' : ∀ v ∈ L, ∃ a : ℂ, monomial γ v *ᵥ ψ = a • ψ := fun v hv => hψ v (by simpa using hv)
  choose! χ hχ using hψ'
  have hne : jointEigenspace γ L χ ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨ψ, hχ, h0⟩
  have hreal : ∀ v ∈ L, ((χ v).re : ℂ) = χ v := fun v hv => by
    rcases mul_self_eq_one_iff.1 (char_sq hγ hL hne hv) with h | h <;> rw [h] <;> simp
  set c : (Fin (2 * m) → ZMod 2) → ℝ := fun v => if v ∈ L then -(χ v).re else 0 with hc
  have hcL : ∀ v, c v ≠ 0 → v ∈ L := fun v hv => by
    by_contra h
    exact hv (ite_eq_right h)
  have hH : hamiltonian γ c = -codeSum γ L χ := by
    rw [hamiltonian, codeSum, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ L
    · rw [hc]
      simp only [hv, ite_true]
      rw [Complex.ofReal_neg, hreal v hv, neg_smul]
    · simp [hc, hv]
  have hpr := isProj_codeSum hγ hL hne
  rw [hdim] at hpr
  have h2 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have hspace : End.eigenspace (hamiltonian γ c).mulVecLin (-2 ^ m) = jointEigenspace γ L χ := by
    ext x
    rw [End.mem_eigenspace_iff, mulVecLin_apply, hH, neg_mulVec, neg_smul, neg_inj]
    constructor
    · intro h
      have h3 := hpr.map_mem x
      rwa [mulVecLin_apply, smul_mulVec, h, smul_smul, inv_mul_cancel₀ h2, one_smul] at h3
    · intro h
      have h3 := hpr.map_id x h
      rw [mulVecLin_apply, smul_mulVec] at h3
      rw [← smul_right_injective _ (inv_ne_zero h2) |>.eq_iff, h3, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
  refine ⟨c, ⟨fun v hv => hL v (hcL v hv), fun v w hv hw => ?_⟩, ?_, fun μ hμ => ?_⟩
  · refine (commute_monomial_iff hγ (even_of_dvd (hL v (hcL v hv)))).2 (even_iff_two_dvd.2 ?_)
    rw [← ZMod.natCast_eq_zero_iff, ← stdQuadratic_B_eq_overlap]
    exact B_eq_zero_of_q_eq_zero _ hq (hcL v hv) (hcL w hw)
  · have h := finrank_jointEigenspace_mul hγ hL hne
    rw [hdim, hcard] at h
    rw [hspace]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (h.trans (one_mul _).symm)
  · obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have h1 : hamiltonian γ c *ᵥ x = μ • x := by simpa using hx.apply_eq_smul
    rw [hH, neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at h1
    have h3 := hpr.map_id _ (hpr.map_mem x)
    simp only [mulVecLin_apply, smul_mulVec, h1, mulVec_smul, smul_smul] at h3
    have h4 := smul_left_injective ℂ hx.2 h3
    by_cases hz : μ = 0
    · exact Or.inr hz
    · left
      field_simp at h4
      exact h4

/-- **`n` Majorana modes have a unique gapped ground state under some Hamiltonian from commuting
symmetric monomials exactly when `8 ∣ n`.** The `n = 2 m` operators act on a space of dimension
`2^m`. The last clause says that the simple level `E₀` is the lowest one. The space has finite
dimension, so the spectrum is finite and a unique lowest level always has a gap: the gap is not a
further condition, and no bound on it that is uniform in `n` is stated. -/
theorem exists_unique_gapped_iff {m : ℕ} {γ : Fin (2 * m) → Matrix ι ι ℂ}
    (hγ : IsMajorana γ) (hcard : Fintype.card ι = 2 ^ m) :
    (∃ c : (Fin (2 * m) → ZMod 2) → ℝ, IsSymmetricCommuting γ c ∧
      ∃ E₀ : ℝ, finrank ℂ (End.eigenspace (hamiltonian γ c).mulVecLin (E₀ : ℂ)) = 1 ∧
        ∀ μ, End.HasEigenvalue (hamiltonian γ c).mulVecLin μ → μ = E₀ ∨ E₀ < μ.re) ↔
      8 ∣ 2 * m := by
  constructor
  · rintro ⟨c, hc, E₀, hE, -⟩
    exact eight_dvd_of_simple_eigenvalue hγ hcard hc hE
  · intro h
    obtain ⟨c, hc, hE, hμ⟩ := exists_unique_ground_state hγ hcard h
    have e : ((-2 ^ m : ℝ) : ℂ) = -2 ^ m := by
      rw [Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
    refine ⟨c, hc, -2 ^ m, by rw [e]; exact hE, fun μ h => ?_⟩
    rcases hμ μ h with h | h
    · left
      rw [h, e]
    · right
      rw [h, Complex.zero_re]
      exact neg_neg_of_pos (by positivity)

end Eigenspaces

/-! ## 6. The operators exist -/

section Existence

open Kronecker

/-- There are `n` Hermitian Majorana operators on a space of dimension `2^m` and two unitaries `U`,
`V` that relate the complex conjugates of the operators to the operators, `U` with the sign `+1` and
`V` with the sign `-1`. -/
private def HasMajoranaPair (n m : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (γ : Fin n → Matrix ι ι ℂ)
    (U V : Matrix ι ι ℂ),
    Fintype.card ι = 2 ^ m ∧ IsMajorana γ ∧ (∀ a, (γ a).IsHermitian) ∧
      (U * Uᴴ = 1 ∧ V * Vᴴ = 1) ∧
      ∀ a, U * (γ a).map star = γ a * U ∧ V * (γ a).map star = -(γ a * V)

/-- Two more operators on a space of twice the dimension. -/
private theorem HasMajoranaPair.succ {n m : ℕ} (h : HasMajoranaPair n m) :
    HasMajoranaPair (n + 1 + 1) (m + 1) := by
  obtain ⟨ι, i1, i2, γ, U, V, h1, h2, h3, ⟨h4, h4'⟩, h5⟩ := h
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
  let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have sqX : X * X = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have sqY : Y * Y = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have sqZ : Z * Z = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have XY : X * Y = -(Y * X) := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y]
  have XZ : X * Z = -(Z * X) := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Z]
  have YZ : Y * Z = -(Z * Y) := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Z]
  have hX : Xᴴ = X := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hY : Yᴴ = Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have hZ : Zᴴ = Z := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have cX : X.map star = X := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have cY : Y.map star = -Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have cZ : Z.map star = Z := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have nl (A : Matrix ι ι ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
    ext i j; simp [kroneckerMap_apply]
  have nr (A : Matrix ι ι ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
    ext i j; simp [kroneckerMap_apply]
  have cK (A : Matrix ι ι ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
      (A ⊗ₖ B).map star = A.map star ⊗ₖ B.map star := by
    ext i j; simp [kroneckerMap_apply]
  have c1 : (1 : Matrix ι ι ℂ).map star = 1 := Matrix.map_one _ (star_zero _) (star_one _)
  let γ' : Fin (n + 1 + 1) → Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
    Fin.snoc (α := fun _ => Matrix (ι × Fin 2) (ι × Fin 2) ℂ)
      (Fin.snoc (α := fun _ => Matrix (ι × Fin 2) (ι × Fin 2) ℂ) (fun a => γ a ⊗ₖ Z)
        ((1 : Matrix ι ι ℂ) ⊗ₖ X)) ((1 : Matrix ι ι ℂ) ⊗ₖ Y)
  have g0 (a : Fin n) : γ' a.castSucc.castSucc = γ a ⊗ₖ Z := by simp [γ']
  have g1 : γ' (Fin.last n).castSucc = (1 : Matrix ι ι ℂ) ⊗ₖ X := by simp [γ']
  have g2 : γ' (Fin.last (n + 1)) = (1 : Matrix ι ι ℂ) ⊗ₖ Y := by simp [γ']
  refine ⟨ι × Fin 2, inferInstance, inferInstance, γ', V ⊗ₖ X, U ⊗ₖ Y, ?_, ⟨?_, ?_⟩, ?_,
    ⟨?_, ?_⟩, ?_⟩
  · rw [Fintype.card_prod, h1, Fintype.card_fin, pow_succ]
  · refine Fin.lastCases ?_ (Fin.lastCases ?_ fun a => ?_)
    · rw [g2, ← mul_kronecker_mul, sqY, one_mul, one_kronecker_one]
    · rw [g1, ← mul_kronecker_mul, sqX, one_mul, one_kronecker_one]
    · rw [g0, ← mul_kronecker_mul, sqZ, h2.sq, one_kronecker_one]
  · refine Fin.lastCases ?_ (Fin.lastCases ?_ fun a => ?_)
    · refine Fin.lastCases ?_ (Fin.lastCases ?_ fun b => ?_)
      · exact fun h => absurd rfl h
      · intro _
        rw [g1, g2, ← mul_kronecker_mul, ← mul_kronecker_mul, XY, nr, neg_neg]
      · intro _
        rw [g0, g2, ← mul_kronecker_mul, ← mul_kronecker_mul, YZ, nr, mul_one, one_mul]
    · refine Fin.lastCases ?_ (Fin.lastCases ?_ fun b => ?_)
      · intro _
        rw [g1, g2, ← mul_kronecker_mul, ← mul_kronecker_mul, XY, nr]
      · exact fun h => absurd rfl h
      · intro _
        rw [g0, g1, ← mul_kronecker_mul, ← mul_kronecker_mul, XZ, nr, mul_one, one_mul]
    · refine Fin.lastCases ?_ (Fin.lastCases ?_ fun b => ?_)
      · intro _
        rw [g0, g2, ← mul_kronecker_mul, ← mul_kronecker_mul, YZ, nr, mul_one, one_mul, neg_neg]
      · intro _
        rw [g0, g1, ← mul_kronecker_mul, ← mul_kronecker_mul, XZ, nr, mul_one, one_mul, neg_neg]
      · intro h
        have hab : a ≠ b := fun e => h (by rw [e])
        rw [g0, g0, ← mul_kronecker_mul, ← mul_kronecker_mul, h2.anticomm a b hab, nl]
  · refine Fin.lastCases ?_ (Fin.lastCases ?_ fun a => ?_)
    · rw [g2, IsHermitian, conjTranspose_kronecker, conjTranspose_one, hY]
    · rw [g1, IsHermitian, conjTranspose_kronecker, conjTranspose_one, hX]
    · rw [g0, IsHermitian, conjTranspose_kronecker, hZ, (h3 a).eq]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, h4', hX, sqX, one_kronecker_one]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, h4, hY, sqY, one_kronecker_one]
  · refine Fin.lastCases ?_ (Fin.lastCases ?_ fun a => ?_)
    · rw [g2, cK, c1, cY]
      simp only [← mul_kronecker_mul, mul_neg, nr, XY, one_mul, mul_one, neg_neg, and_self]
    · rw [g1, cK, c1, cX]
      simp only [← mul_kronecker_mul, nr, XY, one_mul, mul_one, neg_neg, and_self]
    · rw [g0, cK, cZ]
      simp only [← mul_kronecker_mul, nr, nl, XZ, YZ, (h5 a).1, (h5 a).2, neg_neg, and_self]

private theorem hasMajoranaPair (m : ℕ) : HasMajoranaPair (2 * m) m := by
  induction m with
  | zero =>
    exact ⟨Unit, inferInstance, inferInstance, fun a => a.elim0, 1, 1, rfl,
      ⟨fun a => a.elim0, fun a => a.elim0⟩, fun a => a.elim0, by simp, fun a => a.elim0⟩
  | succ m ih => exact ih.succ

/-- **Jordan-Wigner operators.** For every `m` there are `2 m` Hermitian Majorana operators on a
space of dimension `2^m`, together with an antilinear multiplicative map that fixes all of them
(time reversal). So the hypotheses of the theorems of this file can be satisfied for every even
number of modes. -/
theorem exists_isMajorana (m : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (γ : Fin (2 * m) → Matrix ι ι ℂ) (τ : Matrix ι ι ℂ →+* Matrix ι ι ℂ),
    Fintype.card ι = 2 ^ m ∧ IsMajorana γ ∧ (∀ a, (γ a).IsHermitian) ∧
      (∀ (c : ℂ) x, τ (c • x) = star c • τ x) ∧ ∀ a, τ (γ a) = γ a := by
  obtain ⟨ι, i1, i2, γ, U, V, h1, h2, h3, ⟨h4, -⟩, h5⟩ := hasMajoranaPair m
  have h4' : Uᴴ * U = 1 := mul_eq_one_comm.1 h4
  let τ : Matrix ι ι ℂ →+* Matrix ι ι ℂ :=
    { toFun := fun x => U * x.map star * Uᴴ
      map_one' := by rw [Matrix.map_one _ (star_zero _) (star_one _), mul_one, h4]
      map_mul' := fun x y => by
        have e : (x * y).map star = x.map star * y.map star :=
          Matrix.map_mul (f := starRingEnd ℂ)
        symm
        calc U * x.map star * Uᴴ * (U * y.map star * Uᴴ)
            = U * x.map star * (Uᴴ * U) * y.map star * Uᴴ := by simp only [mul_assoc]
          _ = U * (x * y).map star * Uᴴ := by rw [h4', mul_one, e, mul_assoc U]
      map_zero' := by rw [Matrix.map_zero _ (star_zero _), mul_zero, zero_mul]
      map_add' := fun x y => by
        rw [Matrix.map_add _ star_add, mul_add, add_mul] }
  refine ⟨ι, i1, i2, γ, τ, h1, h2, h3, fun c x => ?_, fun a => ?_⟩
  · change U * (c • x).map star * Uᴴ = star c • (U * x.map star * Uᴴ)
    have e : (c • x).map star = star c • x.map star := by
      ext i j; simp
    rw [e, mul_smul_comm, smul_mul_assoc]
  · change U * (γ a).map star * Uᴴ = γ a
    rw [(h5 a).1, mul_assoc, h4, mul_one]

/-- Eight modes: the hypotheses hold together and give a Hamiltonian with a unique ground state at
`-16` and the rest of the spectrum at zero. -/
example : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (γ : Fin 8 → Matrix ι ι ℂ)
    (c : (Fin 8 → ZMod 2) → ℝ), Fintype.card ι = 16 ∧ IsMajorana γ ∧ IsSymmetricCommuting γ c ∧
      finrank ℂ (End.eigenspace (hamiltonian γ c).mulVecLin (-2 ^ 4)) = 1 := by
  obtain ⟨ι, i1, i2, γ, -, h1, h2, -⟩ := exists_isMajorana 4
  obtain ⟨c, hc, h, -⟩ := exists_unique_ground_state h2 h1 (by norm_num)
  exact ⟨ι, i1, i2, γ, c, h1, h2, hc, h⟩

/-- Four modes: no Hamiltonian from commuting symmetric monomials has a simple eigenvalue. -/
theorem four_modes_no_simple_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : Fin (2 * 2) → Matrix ι ι ℂ} (hγ : IsMajorana γ) (hcard : Fintype.card ι = 2 ^ 2)
    {c : (Fin (2 * 2) → ZMod 2) → ℝ} (hc : IsSymmetricCommuting γ c) (E : ℂ) :
    finrank ℂ (End.eigenspace (hamiltonian γ c).mulVecLin E) ≠ 1 := fun hE => by
  have := eight_dvd_of_simple_eigenvalue hγ hcard hc hE
  omega

end Existence

end SKEFTHawking.MajoranaMonomialGap
