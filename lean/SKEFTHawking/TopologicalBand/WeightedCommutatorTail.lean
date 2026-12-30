import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted commutator bounds for finite polynomial tails

The norm is submultiplicative. Only positive powers enter the tail, so no normalization of
the unit is needed. For the centered polynomial we assume a norm bound on the signed residual.
The commutator uses an algebra element. Identifying a spatial derivative in a periodic system
would require a separate argument.
-/

noncomputable section

namespace WeightedCommutatorTail

open Finset

/-- Coefficients in the binomial expansion of the inverse square root of `1 - x`. -/
def coeff (j : ℕ) : ℝ := (j.centralBinom : ℝ) / 4 ^ j

theorem coeff_pos (j : ℕ) : 0 < coeff j := by
  unfold coeff
  have := Nat.centralBinom_pos j
  positivity

theorem coeff_antitone : Antitone coeff := by
  apply antitone_nat_of_succ_le
  intro j
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ j)
  push_cast at h
  unfold coeff
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : 0 ≤ (j.centralBinom : ℝ) := by positivity
  have hu : ((j + 1).centralBinom : ℝ) ≤ 4 * j.centralBinom := by
    apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ) + 1 by positivity)
    rw [h]
    nlinarith
  exact (mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ 4 ^ j)).trans_eq (by ring)

section Ring

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The real-linear commutator with a fixed element. -/
def comm (Y : R) : R →ₗ[ℝ] R := LinearMap.mulLeft ℝ Y - LinearMap.mulRight ℝ Y

theorem comm_mul (Y A Q : R) : comm Y (A * Q) = comm Y A * Q + A * comm Y Q := by
  change Y * (A * Q) - A * Q * Y = (Y * A - A * Y) * Q + A * (Y * Q - Q * Y)
  noncomm_ring

theorem comm_one (Y : R) : comm Y 1 = 0 := by
  change Y * 1 - 1 * Y = 0
  simp

/-- Half of the centered binomial polynomial, restricted to degrees `n + 1` through `n + m`.
The input is the scaled element `A`, typically `s⁻¹ • X`. -/
def centeredBlock (A : R) (n m : ℕ) : R :=
  (1 / 2 : ℝ) • ∑ k ∈ range m, coeff (n + 1 + k) • (A * (1 - A ^ 2) ^ (n + 1 + k))

end Ring

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
variable {Y A Q : R} {a b C d r : ℝ}

theorem norm_comm_mul_le (Y A Q : R) :
    ‖comm Y (A * Q)‖ ≤ ‖comm Y A‖ * ‖Q‖ + ‖A‖ * ‖comm Y Q‖ := by
  rw [comm_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- The shift handles the first power even at zero radius. -/
theorem norm_comm_pow_le (hQ : ‖Q‖ ≤ r) (hd : ‖comm Y Q‖ ≤ d) (k : ℕ) :
    ‖comm Y (Q ^ (k + 1))‖ ≤ (k + 1 : ℝ) * r ^ k * d := by
  have hr := (norm_nonneg _).trans hQ
  have hd₀ := (norm_nonneg _).trans hd
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ Q (k + 1)]
    refine (norm_comm_mul_le _ _ _).trans ?_
    calc
      _ ≤ (k + 1 : ℝ) * r ^ k * d * r + r ^ (k + 1) * d := by
        have hp := (norm_pow_le' Q (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg _) hQ _)
        gcongr
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

/-- Compare a finite block against a nonnegative scalar series. -/
theorem norm_block_le {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {g : ℕ → ℝ} {B : ℝ} {m : ℕ}
    (hs : HasSum g B) (hg : ∀ k, 0 ≤ g k) (hf : ∀ k < m, ‖f k‖ ≤ g k) :
    ‖∑ k ∈ range m, f k‖ ≤ B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk ↦ hf k (mem_range.mp hk)).trans ?_)
  exact (hs.summable.sum_le_tsum _ fun i _ ↦ hg i).trans_eq hs.tsum_eq

/-- A uniform bound in the finite block length. The coefficient cap is only needed in the block. -/
theorem norm_weighted_comm_le (hA : ‖A‖ ≤ a) (hb : ‖comm Y A‖ ≤ b) (hQ : ‖Q‖ ≤ r)
    (hd : ‖comm Y Q‖ ≤ d) (hr₁ : r < 1) (n m : ℕ) (c : ℕ → ℝ) (hC : 0 ≤ C)
    (hc : ∀ k < m, |c (n + 1 + k)| ≤ C) :
    ‖∑ k ∈ range m, c (n + 1 + k) • comm Y (A * Q ^ (n + 1 + k))‖ ≤
      C * r ^ n * (b * r / (1 - r) + a * d * ((n + 1 : ℝ) / (1 - r) + r / (1 - r) ^ 2)) := by
  have ha := (norm_nonneg _).trans hA
  have hb₀ := (norm_nonneg _).trans hb
  have hr := (norm_nonneg _).trans hQ
  have hd₀ := (norm_nonneg _).trans hd
  have hgeo := hasSum_geometric_of_lt_one hr hr₁
  have hder := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr])
  have hs := ((hgeo.mul_left (b * r)).add
    (((hgeo.mul_left (n + 1 : ℝ)).add hder).mul_left (a * d))).mul_left (C * r ^ n)
  rw [div_eq_mul_inv (b * r), div_eq_mul_inv (n + 1 : ℝ)]
  refine norm_block_le hs (fun k ↦ by positivity) ?_
  intro k hk
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul (hc k hk) (norm_comm_mul_le _ _ _) (norm_nonneg _) hC).trans ?_
  rw [Nat.add_right_comm n 1 k]
  have hp := (norm_pow_le' Q (Nat.succ_pos (n + k))).trans
    (pow_le_pow_left₀ (norm_nonneg _) hQ _)
  have hdq := norm_comm_pow_le hQ hd (n + k)
  calc
    _ ≤ C * (b * r ^ (n + k + 1) + a * ((((n + k : ℕ) : ℝ) + 1) * r ^ (n + k) * d)) := by
      gcongr
    _ = _ := by rw [pow_succ, pow_add, Nat.cast_add]; ring

theorem norm_comm_residual_le (hA : ‖A‖ ≤ a) (hb : ‖comm Y A‖ ≤ b) :
    ‖comm Y (1 - A ^ 2)‖ ≤ 2 * a * b := by
  have ha := (norm_nonneg _).trans hA
  have hb₀ := (norm_nonneg _).trans hb
  rw [map_sub, comm_one, zero_sub, norm_neg, sq]
  refine (norm_comm_mul_le _ _ _).trans ?_
  calc
    _ ≤ b * a + a * b := by gcongr
    _ = _ := by ring

variable {M K s : ℝ}

/-- Scale both estimates by the same positive divisor. -/
theorem scaled_bounds {X : R} (hs : 0 < s) (hX : ‖X‖ ≤ M) (hK : ‖comm Y X‖ ≤ K) :
    ‖s⁻¹ • X‖ ≤ M / s ∧ ‖comm Y (s⁻¹ • X)‖ ≤ K / s := by
  rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    inv_mul_eq_div, inv_mul_eq_div]
  exact ⟨div_le_div_of_nonneg_right hX hs.le, div_le_div_of_nonneg_right hK hs.le⟩

/-- A signed residual is allowed. In particular the factor `M / s` need not be at most one. -/
theorem norm_comm_centeredBlock_le (hs : 0 < s) (hA : ‖A‖ ≤ M / s)
    (hb : ‖comm Y A‖ ≤ K / s) (hQ : ‖1 - A ^ 2‖ ≤ r) (hr₁ : r < 1) (n m : ℕ) :
    ‖comm Y (centeredBlock A n m)‖ ≤
      K * coeff (n + 1) / (2 * s) * (r ^ (n + 1) / (1 - r) +
        2 * (M ^ 2 / s ^ 2) * r ^ n * ((n + 1 : ℝ) / (1 - r) + r / (1 - r) ^ 2)) := by
  have h := norm_weighted_comm_le hA hb hQ (norm_comm_residual_le hA hb) hr₁ n m coeff
    (coeff_pos (n + 1)).le (fun k _ ↦ by
      rw [abs_of_pos (coeff_pos _)]
      exact coeff_antitone (Nat.le_add_right _ _))
  unfold centeredBlock
  rw [map_smul, map_sum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [map_smul]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

/-- The companion estimate without a commutator. -/
theorem norm_centeredBlock_le (hA : ‖A‖ ≤ a) (hQ : ‖1 - A ^ 2‖ ≤ r)
    (hr₁ : r < 1) (n m : ℕ) :
    ‖centeredBlock A n m‖ ≤ a * coeff (n + 1) * r ^ (n + 1) / (2 * (1 - r)) := by
  have ha := (norm_nonneg _).trans hA
  have hr := (norm_nonneg _).trans hQ
  have hc := coeff_pos (n + 1)
  have h := (hasSum_geometric_of_lt_one hr hr₁).mul_left (a * coeff (n + 1) * r ^ (n + 1))
  unfold centeredBlock
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [show a * coeff (n + 1) * r ^ (n + 1) / (2 * (1 - r)) =
    1 / 2 * (a * coeff (n + 1) * r ^ (n + 1) * (1 - r)⁻¹) by rw [div_eq_mul_inv, mul_inv]; ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine norm_block_le h (fun k ↦ by positivity) ?_
  intro k _
  rw [norm_smul, Real.norm_of_nonneg (coeff_pos _).le]
  have hp := (norm_pow_le' (1 - A ^ 2) (show 0 < n + 1 + k by omega)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hQ _)
  have hw := coeff_antitone (Nat.le_add_right (n + 1) k)
  refine (mul_le_mul hw (norm_mul_le _ _) (norm_nonneg _) hc.le).trans ?_
  calc
    _ ≤ coeff (n + 1) * (a * r ^ (n + 1 + k)) := by gcongr
    _ = _ := by rw [pow_add _ (n + 1)]; ring

/-- At zero radius the block itself vanishes, including the case `n = 0`. -/
theorem centeredBlock_eq_zero (hQ : ‖1 - A ^ 2‖ ≤ 0) (n m : ℕ) :
    centeredBlock A n m = 0 := by
  apply norm_le_zero_iff.mp
  simpa using norm_centeredBlock_le (le_refl ‖A‖) hQ zero_lt_one n m

/- Exact noncommuting check. With Y = E₁₂ the residual has diagonal (-120, 120)/169.
Both its commutator and the commutator of the first omitted term are nonzero. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![17 / 13, 0; 0, 7 / 13]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    comm Y (1 - A ^ 2) 0 1 = 240 / 169 ∧
      comm Y (centeredBlock A 0 1) 0 1 = 720 / 2197 := by
  norm_num [comm, centeredBlock, coeff, Nat.centralBinom, Nat.choose, sq, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply, Matrix.vecMul, dotProduct, Matrix.vecHead]

end WeightedCommutatorTail
