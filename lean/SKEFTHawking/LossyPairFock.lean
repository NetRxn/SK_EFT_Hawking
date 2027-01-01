import SKEFTHawking.LossyPairEntanglement
import SKEFTHawking.QuantumNetwork.MaxEntNegativity

/-!
# The lossless Hawking pair in Fock space

The two-mode squeezed vacuum is `∑ₙ √(1 - t²) tⁿ |n n⟩` with `t = tanh r`. Truncated to `n < N`
and normalised it is a pure state on two finite dimensional parties, so the Hilbert space
logarithmic negativity `QuantumNetwork.logNegB` of the library applies to it. This file computes
that number exactly for every truncation and shows that it converges, for `N → ∞`, to the
covariance matrix value `LossyPairEntanglement.lossyLogNeg r 0 m`.

The trace norm of the partial transpose of a pure state with Schmidt coefficients `cᵢ ≥ 0` is
`(∑ cᵢ)²` (Vidal and Werner 2002). No novelty is claimed. Only the lossless pair is treated: the
state after loss is mixed, and its Hilbert space negativity is computed in `LossyPairHilbert`.
-/

namespace SKEFTHawking.LossyPairFock

open Matrix Filter Topology
open SKEFTHawking.QuantumNetwork SKEFTHawking.LossyPairEntanglement
open scoped ComplexOrder

noncomputable section

variable {N : ℕ}

/-- The vector `∑ᵢ cᵢ |i i⟩`. -/
def schmidtVec (c : Fin N → ℝ) : Fin N × Fin N → ℂ :=
  fun p => if p.1 = p.2 then (c p.1 : ℂ) else 0

/-- The operator `|ψ⟩⟨ψ|` of `ψ = ∑ᵢ cᵢ |i i⟩`. -/
def schmidtState (c : Fin N → ℝ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.vecMulVec (schmidtVec c) (star (schmidtVec c))

/-- The operator is a density operator when the squares of the coefficients sum to one. -/
theorem schmidtState_isDensityOperator {c : Fin N → ℝ} (hc : ∑ i, c i ^ 2 = 1) :
    IsDensityOperator (schmidtState c) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  have h : (schmidtState c).trace = ((∑ i, c i ^ 2 : ℝ) : ℂ) := by
    simp only [schmidtState, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, schmidtVec, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp [sq]
  rw [h, hc, Complex.ofReal_one]

private def schmidtDiag (c : Fin N → ℝ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.diagonal fun p => ((c p.1 * c p.2 : ℝ) : ℂ)

private theorem ptB_schmidtState (c : Fin N → ℝ) :
    ptB (schmidtState c) = schmidtDiag c * swapMat N := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [schmidtDiag, Matrix.diagonal_mul]
  simp only [ptB, schmidtState, Matrix.vecMulVec_apply, schmidtVec, swapMat, Matrix.of_apply,
    Pi.star_apply, Prod.swap, Prod.mk.injEq]
  by_cases h₁ : i = l <;> by_cases h₂ : k = j
  · subst h₁ h₂; simp
  · simp [h₁, h₂, Ne.symm h₂]
  · simp [h₁]
  · simp [h₁]

private theorem swap_comm (c : Fin N → ℝ) :
    swapMat N * schmidtDiag c = schmidtDiag c * swapMat N := by
  ext p q
  rw [schmidtDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [swapMat, Matrix.of_apply]
  by_cases h : p = Prod.swap q
  · subst h; simp [mul_comm]
  · simp [h]

/-- **Trace norm of the partial transpose of a pure state** with Schmidt coefficients
`cᵢ ≥ 0`: it is `(∑ cᵢ)²`. -/
theorem traceNorm_ptB_schmidtState {c : Fin N → ℝ} (hc : ∀ i, 0 ≤ c i) :
    traceNorm (ptB (schmidtState c)) = (∑ i, c i) ^ 2 := by
  have hD : (schmidtDiag c)ᴴ = schmidtDiag c := by
    rw [schmidtDiag, Matrix.diagonal_conjTranspose]
    exact congrArg Matrix.diagonal (funext fun p => Complex.conj_ofReal _)
  have hpos : (schmidtDiag c).PosSemidef :=
    Matrix.PosSemidef.diagonal fun p =>
      Complex.zero_le_real.mpr (mul_nonneg (hc p.1) (hc p.2))
  have habs : absOp (ptB (schmidtState c)) = schmidtDiag c := by
    refine posSemidef_eq_of_mul_self_eq (absOp_posSemidef _) hpos ?_
    rw [absOp_mul_self, ptB_schmidtState, Matrix.conjTranspose_mul, swapMat_isHermitian, hD]
    calc swapMat N * schmidtDiag c * (schmidtDiag c * swapMat N)
        = schmidtDiag c * swapMat N * (schmidtDiag c * swapMat N) := by rw [swap_comm]
      _ = schmidtDiag c * (swapMat N * schmidtDiag c) * swapMat N := by
          simp only [Matrix.mul_assoc]
      _ = schmidtDiag c * schmidtDiag c * (swapMat N * swapMat N) := by
          rw [swap_comm]; simp only [Matrix.mul_assoc]
      _ = schmidtDiag c * schmidtDiag c := by rw [swapMat_mul_self, Matrix.mul_one]
  rw [traceNorm_eq_trace_absOp, habs, schmidtDiag, Matrix.trace_diagonal, ← Complex.ofReal_sum,
    Complex.ofReal_re, Fintype.sum_prod_type, sq, Finset.sum_mul_sum]

/-! ## The truncated squeezed vacuum -/

/-- Schmidt coefficients `tⁿ / √(∑ t²ᵏ)` of the truncated, normalised squeezed vacuum. -/
def pairCoeff (t : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  t ^ (n : ℕ) / √(∑ k ∈ Finset.range N, (t ^ 2) ^ k)

/-- The squeezed vacuum with `t = tanh r`, truncated to `n < N` and normalised. -/
def truncatedPair (r : ℝ) (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  schmidtState (pairCoeff (Real.tanh r) N)

private theorem normSum_pos (t : ℝ) (hN : N ≠ 0) :
    0 < ∑ k ∈ Finset.range N, (t ^ 2) ^ k := by
  have h := Finset.single_le_sum (f := fun k => (t ^ 2) ^ k) (fun k _ => by positivity)
    (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN))
  simp only [pow_zero] at h
  linarith

/-- The truncated squeezed vacuum is a density operator. -/
theorem truncatedPair_isDensityOperator (r : ℝ) (hN : N ≠ 0) :
    IsDensityOperator (truncatedPair r N) := by
  have hS := normSum_pos (Real.tanh r) hN
  refine schmidtState_isDensityOperator ?_
  have h : ∀ n : Fin N, pairCoeff (Real.tanh r) N n ^ 2 =
      (Real.tanh r ^ 2) ^ (n : ℕ) / ∑ k ∈ Finset.range N, (Real.tanh r ^ 2) ^ k := fun n => by
    rw [pairCoeff, div_pow, Real.sq_sqrt hS.le, pow_right_comm]
  rw [Finset.sum_congr rfl fun n _ => h n, ← Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun k => (Real.tanh r ^ 2) ^ k),
    div_self hS.ne']

private theorem tanh_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Real.tanh r := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hr) (Real.cosh_pos r).le

/-- **Every truncation, exactly**: `‖ρ^Γ‖₁ = (∑ tⁿ)² / ∑ t²ⁿ` with `t = tanh r`, so the
negativity `(‖ρ^Γ‖₁ - 1) / 2` is `((∑ tⁿ)² / ∑ t²ⁿ - 1) / 2`. For `N = 0` both sides are 0. -/
theorem traceNorm_ptB_truncatedPair {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    traceNorm (ptB (truncatedPair r N)) =
      (∑ n ∈ Finset.range N, Real.tanh r ^ n) ^ 2 /
        ∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n := by
  have ht := tanh_nonneg hr
  rw [truncatedPair, traceNorm_ptB_schmidtState fun i => by unfold pairCoeff; positivity]
  simp only [pairCoeff]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => Real.tanh r ^ k), div_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun k _ => by positivity)]

/-- The trace norm converges to `exp (2 r)` when the truncation is removed. -/
theorem tendsto_traceNorm_ptB_truncatedPair {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun N => traceNorm (ptB (truncatedPair r N))) atTop (𝓝 (Real.exp (2 * r))) := by
  have ht := tanh_nonneg hr
  have ht1 := Real.tanh_lt_one r
  have hsq : Real.tanh r ^ 2 < 1 := by nlinarith
  have h := ((hasSum_geometric_of_lt_one ht ht1).tendsto_sum_nat.pow 2).div
    (hasSum_geometric_of_lt_one (sq_nonneg _) hsq).tendsto_sum_nat
    (inv_ne_zero (sub_pos.mpr hsq).ne')
  have hval : (1 - Real.tanh r)⁻¹ ^ 2 / (1 - Real.tanh r ^ 2)⁻¹ = Real.exp (2 * r) := by
    have hc := Real.cosh_pos r
    have hd : 0 < Real.cosh r - Real.sinh r := by rw [Real.cosh_sub_sinh]; positivity
    have h1 : 1 - Real.tanh r = (Real.cosh r - Real.sinh r) / Real.cosh r := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp
    have h2 : 1 - Real.tanh r ^ 2 = 1 / Real.cosh r ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
      linarith [Real.cosh_sq r]
    rw [h1, h2, Real.cosh_sub_sinh, two_mul, Real.exp_add, Real.exp_neg]
    field_simp
  rw [hval] at h
  exact h.congr fun N => (traceNorm_ptB_truncatedPair hr N).symm

/-- **The truncated Hilbert space values converge to the covariance matrix value** for the lossless
pair. The negativity of the infinite dimensional state is not treated. The environment
occupation `m` is irrelevant at `δ = 0`. -/
theorem tendsto_logNegB_truncatedPair {r : ℝ} (hr : 0 ≤ r) (m : ℝ) :
    Tendsto (fun N => logNegB (truncatedPair r N)) atTop (𝓝 (lossyLogNeg r 0 m)) := by
  have h := ((tendsto_traceNorm_ptB_truncatedPair hr).log (Real.exp_pos _).ne').div_const
    (Real.log 2)
  rw [Real.log_exp, ← lossyLogNeg_lossless hr m] at h
  exact h

/-- For a Hawking pair at frequency `ω` and temperature `T`, the Hilbert space logarithmic
negativity of the truncated states converges to `log₂ coth (ω / (4 T))`. -/
theorem tendsto_logNegB_hawking {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) :
    Tendsto (fun N => logNegB (truncatedPair (hawkingSqueezing ω T) N)) atTop
      (𝓝 (Real.logb 2 (Real.tanh (ω / (4 * T)))⁻¹)) := by
  rw [← hawking_lossyLogNeg_lossless hω hT 0]
  exact tendsto_logNegB_truncatedPair (hawkingSqueezing_pos hω hT).le 0

end

end SKEFTHawking.LossyPairFock
