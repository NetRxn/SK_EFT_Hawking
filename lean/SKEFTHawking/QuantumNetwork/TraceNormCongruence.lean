import SKEFTHawking.QuantumNetwork.MixedState

/-!
# The trace norm of a congruence `B Y Bᴴ` depends only on `Bᴴ B`

For matrices `B : κ × ι` and `B' : κ' × ι` with `Bᴴ B = B'ᴴ B'` and any `Y : ι × ι`,

`‖B Y Bᴴ‖₁ = ‖B' Y B'ᴴ‖₁`,

although the two matrices may have different sizes. In particular an isometry `V` (`Vᴴ V = 1`)
preserves the trace norm, `‖V Y Vᴴ‖₁ = ‖Y‖₁`. This is the tool for comparing stabilized outputs
across ancilla and output spaces of different dimension. `traceNorm_reindex_equiv` is the special
case of relabelling the index set.

Proof. `‖Z‖₁` is the sum of square roots of the roots of the characteristic polynomial of `Zᴴ Z`
(`traceNorm_eq_sqrtRootSum`). For `Z = B Y Bᴴ`, `Zᴴ Z = B · (Yᴴ G Y Bᴴ)` with `G = Bᴴ B`, and
`Matrix.charpoly_mul_comm'` relates its characteristic polynomial to that of `Yᴴ G Y G` up to a
power of `X`, whose roots are zero and do not contribute.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix Polynomial

/-- Zero roots do not contribute: `sqrtRootSum (X ^ a * p) = sqrtRootSum p` for `p ≠ 0`. -/
theorem sqrtRootSum_X_pow_mul (a : ℕ) {p : Polynomial ℂ} (hp : p ≠ 0) :
    sqrtRootSum (X ^ a * p) = sqrtRootSum p := by
  unfold sqrtRootSum
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero a Polynomial.X_ne_zero) hp),
    Polynomial.roots_X_pow, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
    Multiset.sum_nsmul]
  simp

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

/-- The trace norm of `B Y Bᴴ` through the characteristic polynomial of `Yᴴ G Y G`, `G = Bᴴ B`. -/
theorem traceNorm_congruence_eq_sqrtRootSum (B : Matrix κ ι ℂ) (Y : Matrix ι ι ℂ) :
    traceNorm (B * Y * Bᴴ) = sqrtRootSum (Yᴴ * (Bᴴ * B) * Y * (Bᴴ * B)).charpoly := by
  rw [traceNorm_eq_sqrtRootSum]
  have h1 : (B * Y * Bᴴ)ᴴ * (B * Y * Bᴴ) = B * (Yᴴ * (Bᴴ * B) * Y * Bᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h2 : (Yᴴ * (Bᴴ * B) * Y * Bᴴ) * B = Yᴴ * (Bᴴ * B) * Y * (Bᴴ * B) := by
    simp only [Matrix.mul_assoc]
  have hc := Matrix.charpoly_mul_comm' B (Yᴴ * (Bᴴ * B) * Y * Bᴴ)
  rw [h2, ← h1] at hc
  rw [← sqrtRootSum_X_pow_mul (Fintype.card ι) (Matrix.charpoly_monic _).ne_zero, hc,
    sqrtRootSum_X_pow_mul _ (Matrix.charpoly_monic _).ne_zero]

/-- **The trace norm of a congruence depends only on `Bᴴ B`.** -/
theorem traceNorm_congruence_congr {B : Matrix κ ι ℂ} {B' : Matrix κ' ι ℂ}
    (h : Bᴴ * B = B'ᴴ * B') (Y : Matrix ι ι ℂ) :
    traceNorm (B * Y * Bᴴ) = traceNorm (B' * Y * B'ᴴ) := by
  rw [traceNorm_congruence_eq_sqrtRootSum, traceNorm_congruence_eq_sqrtRootSum, h]

/-- **An isometry preserves the trace norm:** `‖V Y Vᴴ‖₁ = ‖Y‖₁` when `Vᴴ V = 1`, for `V` of any
shape. -/
theorem traceNorm_isometry_conj {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1) (Y : Matrix ι ι ℂ) :
    traceNorm (V * Y * Vᴴ) = traceNorm Y := by
  have h : Vᴴ * V = (1 : Matrix ι ι ℂ)ᴴ * 1 := by rw [hV, Matrix.conjTranspose_one, Matrix.one_mul]
  rw [traceNorm_congruence_congr h Y, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- The trace norm is unchanged by reindexing along an equivalence of index types. -/
theorem traceNorm_reindex_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : κ ≃ ι) (A : Matrix ι ι ℂ) : traceNorm (A.submatrix e e) = traceNorm A := by
  rw [traceNorm_eq_sqrtRootSum, traceNorm_eq_sqrtRootSum, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  congr 1
  exact Matrix.charpoly_reindex e.symm (Aᴴ * A)

end SKEFTHawking.QuantumNetwork
