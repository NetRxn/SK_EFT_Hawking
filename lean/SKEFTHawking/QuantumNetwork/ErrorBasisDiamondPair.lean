import SKEFTHawking.QuantumNetwork.ErrorBasisDiamond

/-!
# Diamond distance between two channels diagonal in the same unitary error basis

Formalization of a known result. For unitaries `Uᵢ` on `ℂⁿ` with `tr(Uᵢᴴ Uⱼ) = n δᵢⱼ` and two
probability vectors `p, q`, the channels `Φ_p(ρ) = ∑ᵢ pᵢ Uᵢ ρ Uᵢᴴ` and `Φ_q` satisfy

`diamondDist Φ_p Φ_q = ½ ∑ᵢ |pᵢ − qᵢ|`,

the total-variation distance of the probability vectors. In the norm convention without the one
half this is `‖Φ_p − Φ_q‖_◇ = ∑ᵢ |pᵢ − qᵢ|`: Magesan, Gambetta, Emerson, arXiv:1109.6887, Sec. V.A,
Eq. (5.4), who prove it with the primal and dual points used here and attribute the result to
Sacchi, arXiv:quant-ph/0505183. The lower bound is attained on the maximally entangled input, as in
Sacchi's argument (`diamondDist_ge_choi_traceNorm` evaluates that input).

Scope. `UnitaryErrorBasis` carries the identity at index `0`, which the cited statement does not
require; the family need not be a complete basis. The Pauli strings on any number of qubits are an
instance (`PauliStringDiamond.lean`).

* `diamondDist_errorBasisKraus_pair` : the equality.
* `errorBasisKraus_pure_zero` and `diamondDist_errorBasisKraus_eq_of_pair` : the identity channel
  is the point mass at index `0`, and the earlier value `1 − p₀` against the identity is the
  special case.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {n M : ℕ}

/-- The Choi difference of two channels in the same basis: `∑ᵢ (pᵢ − qᵢ) Bᵢ`. -/
theorem eb_choi_diff_pair (E : UnitaryErrorBasis n M) {p q : Fin (M + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    choiMatrix (krausMap (errorBasisKraus E p)) - choiMatrix (krausMap (errorBasisKraus E q))
      = ∑ i, ((p i - q i : ℝ) : ℂ) • ebBlock E i := by
  rw [eb_choiMatrix E hp, eb_choiMatrix E hq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul, Complex.ofReal_sub]

/-- The partial trace of a real block combination: `Tr₂ (∑ᵢ cᵢ Bᵢ) = (∑ᵢ cᵢ) • 1`. -/
theorem ptrace2_ebCombo (E : UnitaryErrorBasis n M) (c : Fin (M + 1) → ℝ) :
    ptrace2 (∑ i, (c i : ℂ) • ebBlock E i)
      = ((∑ i, c i : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hlin : ptrace2 (∑ i, (c i : ℂ) • ebBlock E i)
      = ∑ i, (c i : ℂ) • ptrace2 (ebBlock E i) := by
    ext a b
    simp only [ptrace2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hlin]
  simp_rw [ptrace2_ebBlock]
  rw [← Finset.sum_smul, Complex.ofReal_sum]

/-- A nonnegative real block combination is positive semidefinite. -/
theorem ebCombo_posSemidef (E : UnitaryErrorBasis n M) {c : Fin (M + 1) → ℝ}
    (hc : ∀ i, 0 ≤ c i) : (∑ i, (c i : ℂ) • ebBlock E i).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ =>
    (ebBlock_posSemidef E i).smul (Complex.zero_le_real.mpr (hc i))

/-- For two probability vectors, the positive parts of the differences sum to half the
`ℓ¹` distance. -/
theorem sum_posPart_sub_eq_half_sum_abs {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hsum : ∑ i, p i = ∑ i, q i) :
    ∑ i, max (p i - q i) 0 = (1 / 2) * ∑ i, |p i - q i| := by
  have h : ∀ i, max (p i - q i) 0 = (1 / 2) * (|p i - q i| + (p i - q i)) := by
    intro i
    rcases le_total (p i - q i) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hsum, sub_self, add_zero]

/-- **Diamond distance between two channels in the same unitary error basis is the
total-variation distance of their probability vectors:**
`diamondDist Φ_p Φ_q = ½ ∑ᵢ |pᵢ − qᵢ|` (Magesan–Gambetta–Emerson, arXiv:1109.6887, Eq. (5.4), in
the convention `diamondDist = ½‖·‖_◇`). -/
theorem diamondDist_errorBasisKraus_pair (E : UnitaryErrorBasis n M) [NeZero n]
    {p q : Fin (M + 1) → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1) :
    diamondDist (errorBasisKraus E p) (errorBasisKraus E q) = (1 / 2) * ∑ i, |p i - q i| := by
  have hKp := isKrausChannel_errorBasisKraus E hp hpsum
  have hKq := isKrausChannel_errorBasisKraus E hq hqsum
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  refine le_antisymm ?_ ?_
  · -- dual witness `W = ∑ᵢ (pᵢ − qᵢ)₊ Bᵢ`
    have hW : (∑ i, ((max (p i - q i) 0 : ℝ) : ℂ) • ebBlock E i).PosSemidef :=
      ebCombo_posSemidef E fun i => le_max_right _ _
    have hWC : ((∑ i, ((max (p i - q i) 0 : ℝ) : ℂ) • ebBlock E i)
        - (choiMatrix (krausMap (errorBasisKraus E p))
          - choiMatrix (krausMap (errorBasisKraus E q)))).PosSemidef := by
      rw [eb_choi_diff_pair E hp hq, ← Finset.sum_sub_distrib]
      have : ∀ i, ((max (p i - q i) 0 : ℝ) : ℂ) • ebBlock E i
          - ((p i - q i : ℝ) : ℂ) • ebBlock E i
          = ((max (p i - q i) 0 - (p i - q i) : ℝ) : ℂ) • ebBlock E i := by
        intro i; rw [← sub_smul]; push_cast; rfl
      simp_rw [this]
      exact ebCombo_posSemidef E fun i => sub_nonneg.mpr (le_max_left _ _)
    have hub := diamondDist_le_dual_witness hKp hKq hW hWC
    have hnn : (0 : ℝ) ≤ ∑ i, max (p i - q i) 0 :=
      Finset.sum_nonneg fun i _ => le_max_right _ _
    rwa [ptrace2_ebCombo, norm_smul, norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hnn, sum_posPart_sub_eq_half_sum_abs (hpsum.trans hqsum.symm)] at hub
  · -- maximally entangled input, through the Choi trace norm
    have hbound := diamondDist_ge_choi_traceNorm hKp hKq
    rw [eb_choi_diff_pair E hp hq, traceNorm_ebCombo] at hbound
    calc (1 / 2) * ∑ i, |p i - q i|
        = (1 : ℝ) / (2 * (n : ℕ)) * ((n : ℝ) * ∑ i, |p i - q i|) := by field_simp
      _ ≤ _ := hbound

/-- The identity channel, padded, is the error-basis channel of the point mass at index `0`. -/
theorem errorBasisKraus_pure_zero (E : UnitaryErrorBasis n M) :
    errorBasisKraus E (fun i => if i = 0 then 1 else 0) = idKrausPad M n := by
  funext i
  unfold errorBasisKraus idKrausPad
  by_cases h : i = 0
  · subst h; simp [E.op_zero]
  · simp [h]

/-- The value `1 − p₀` against the identity (`diamondDist_errorBasisKraus_eq`) is the special case
`q = δ₀` of the pair formula. -/
theorem diamondDist_errorBasisKraus_eq_of_pair (E : UnitaryErrorBasis n M) [NeZero n]
    {p : Fin (M + 1) → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : p 0 ≤ 1) (hsum : ∑ i, p i = 1) :
    diamondDist (errorBasisKraus E p) (idKrausPad M n) = 1 - p 0 := by
  rw [← errorBasisKraus_pure_zero E,
    diamondDist_errorBasisKraus_pair E h0 (fun i => by split_ifs <;> norm_num) hsum (by simp),
    sum_abs_eb_coeff h0 h1 hsum]
  ring

end SKEFTHawking.QuantumNetwork
