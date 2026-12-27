import SKEFTHawking.QuantumNetwork.ErrorBasisDiamondPair

/-!
# Diamond distance between Pauli channels on any number of qubits

Formalization of a known result (Magesan, Gambetta, Emerson, arXiv:1109.6887, Eq. (5.4);
attributed there to Sacchi, arXiv:quant-ph/0505183): for two Pauli channels on `N` qubits with
probability vectors `p, q` indexed by the `4ᴺ` Pauli strings,

`diamondDist Φ_p Φ_q = ½ ∑ₛ |pₛ − qₛ|`.

The strings are indexed by `Fin N → Fin 4` (one of `1, X, Y, Z` per qubit), not by a group with
phases, so no operator is repeated.

* `siteTensor` : the tensor product of one-site operators, as a matrix on `Fin N → Fin d`, with
  its product, adjoint, identity and trace rules.
* `pauliString` : the Pauli string of `s : Fin N → Fin 4` as a `2ᴺ × 2ᴺ` matrix.
* `pauliStringUEB` : the `4ᴺ` strings form a unitary error basis on `ℂ^(2ᴺ)`.
* `krausMap_pauliStringKraus` : the channel is `ρ ↦ ∑ₛ pₛ Pₛ ρ Pₛᴴ`.
* `diamondDist_pauliStringKraus` : the total-variation formula.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder

variable {N d : ℕ}

/-! ## Tensor products of one-site operators -/

/-- The tensor product `A₀ ⊗ ⋯ ⊗ A_{N−1}` of one-site operators, as a matrix indexed by
configurations `Fin N → Fin d`: its `(x, y)` entry is `∏ₖ Aₖ (x k) (y k)`. -/
noncomputable def siteTensor (A : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  Matrix.of fun x y => ∏ k, A k (x k) (y k)

theorem siteTensor_mul (A B : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    siteTensor A * siteTensor B = siteTensor fun k => A k * B k := by
  ext x y
  simp only [siteTensor, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

theorem siteTensor_conjTranspose (A : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (siteTensor A)ᴴ = siteTensor fun k => (A k)ᴴ := by
  ext x y
  simp only [siteTensor, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_prod]

theorem siteTensor_one :
    siteTensor (fun _ : Fin N => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext x y
  simp only [siteTensor, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem trace_siteTensor (A : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (siteTensor A).trace = ∏ k, (A k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, siteTensor, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-! ## Pauli strings -/

/-- The Pauli string `σ_{s 0} ⊗ ⋯ ⊗ σ_{s (N−1)}` as a `2ᴺ × 2ᴺ` matrix (configurations of `N`
bits are numbered by `finFunctionFinEquiv`). -/
noncomputable def pauliString (s : Fin N → Fin 4) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (siteTensor fun k => pauliOp (s k))

theorem pauliString_unitary (s : Fin N → Fin 4) : (pauliString s)ᴴ * pauliString s = 1 := by
  unfold pauliString
  rw [reindex_conjTranspose_eq, reindex_mul_eq, siteTensor_conjTranspose, siteTensor_mul]
  simp only [pauliOp_conjTranspose, pauliOp_mul_self]
  rw [siteTensor_one, reindex_one_eq]

/-- Hilbert–Schmidt orthogonality of Pauli strings: `tr(Pₛᴴ Pₜ) = 2ᴺ δₛₜ`. -/
theorem pauliString_trace_orthonormal (s t : Fin N → Fin 4) :
    ((pauliString s)ᴴ * pauliString t).trace = if s = t then ((2 ^ N : ℕ) : ℂ) else 0 := by
  unfold pauliString
  rw [reindex_conjTranspose_eq, reindex_mul_eq, trace_reindex_eq, siteTensor_conjTranspose,
    siteTensor_mul, trace_siteTensor]
  simp only [pauliOp_trace_orthonormal]
  rw [Finset.prod_ite_zero]
  by_cases h : s = t
  · subst h; simp
  · have hall : ¬ ∀ k ∈ Finset.univ, s k = t k :=
      fun hall => h (funext fun k => hall k (Finset.mem_univ k))
    simp only [h, hall, ↓reduceIte]

/-- The numbering of Pauli strings by `Fin (4ᴺ − 1 + 1)`, with the identity string first. -/
noncomputable def pauliIdx (N : ℕ) : Fin (4 ^ N - 1 + 1) ≃ (Fin N → Fin 4) :=
  (finCongr (Nat.sub_add_cancel (Nat.one_le_pow N 4 (by norm_num)))).trans
    finFunctionFinEquiv.symm

theorem pauliIdx_zero (N : ℕ) : pauliIdx N 0 = fun _ => 0 := by
  unfold pauliIdx
  rw [Equiv.trans_apply, Equiv.symm_apply_eq]
  apply Fin.ext
  simp [finFunctionFinEquiv]

/-- **The `4ᴺ` Pauli strings form a unitary error basis on `ℂ^(2ᴺ)`.** -/
noncomputable def pauliStringUEB (N : ℕ) : UnitaryErrorBasis (2 ^ N) (4 ^ N - 1) where
  op i := pauliString (pauliIdx N i)
  op_zero := by
    show pauliString (pauliIdx N 0) = 1
    rw [pauliIdx_zero]
    unfold pauliString
    rw [show (fun _ : Fin N => pauliOp 0) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl,
      siteTensor_one, reindex_one_eq]
  op_unitary i := pauliString_unitary _
  op_orthonormal i j := by
    rw [pauliString_trace_orthonormal]
    by_cases h : i = j
    · subst h; simp
    · have hs : pauliIdx N i ≠ pauliIdx N j := fun hs => h ((pauliIdx N).injective hs)
      simp only [h, hs, ↓reduceIte]

/-- **Pauli channel on `N` qubits**: Kraus operators `√(pₛ) Pₛ` for weights `p` on the Pauli
strings. -/
noncomputable def pauliStringKraus (N : ℕ) (p : (Fin N → Fin 4) → ℝ) :
    Fin (4 ^ N - 1 + 1) → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  errorBasisKraus (pauliStringUEB N) fun i => p (pauliIdx N i)

/-- The channel is `ρ ↦ ∑ₛ pₛ Pₛ ρ Pₛᴴ`. -/
theorem krausMap_pauliStringKraus {p : (Fin N → Fin 4) → ℝ} (hp : ∀ s, 0 ≤ p s)
    (ρ : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) :
    krausMap (pauliStringKraus N p) ρ
      = ∑ s, (p s : ℂ) • (pauliString s * ρ * (pauliString s)ᴴ) := by
  unfold krausMap pauliStringKraus errorBasisKraus
  rw [← (pauliIdx N).sum_comp fun s => (p s : ℂ) • (pauliString s * ρ * (pauliString s)ᴴ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ((Real.sqrt (p (pauliIdx N i)) : ℂ) • pauliString (pauliIdx N i)) * ρ
      * ((Real.sqrt (p (pauliIdx N i)) : ℂ) • pauliString (pauliIdx N i))ᴴ = _
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp _)]

/-- **Diamond distance between two Pauli channels on `N` qubits is the total-variation distance
of their probability vectors:** `½ ∑ₛ |pₛ − qₛ|` (Magesan–Gambetta–Emerson, arXiv:1109.6887,
Eq. (5.4), in the convention `diamondDist = ½‖·‖_◇`). -/
theorem diamondDist_pauliStringKraus {p q : (Fin N → Fin 4) → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hpsum : ∑ s, p s = 1) (hqsum : ∑ s, q s = 1) :
    diamondDist (pauliStringKraus N p) (pauliStringKraus N q) = (1 / 2) * ∑ s, |p s - q s| := by
  unfold pauliStringKraus
  rw [diamondDist_errorBasisKraus_pair (pauliStringUEB N) (fun i => hp _) (fun i => hq _)
    (by rw [(pauliIdx N).sum_comp p]; exact hpsum) (by rw [(pauliIdx N).sum_comp q]; exact hqsum),
    (pauliIdx N).sum_comp fun s => |p s - q s|]

end SKEFTHawking.QuantumNetwork
