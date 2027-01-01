import Mathlib

/-!
# A binomial count of witnesses and its geometric series

Write `t(w) = ⌈27 w / 16⌉`. This file bounds the number of subsets of size `t(w)` in a set of
`41 μ w` elements by `(67 μ) ^ t(w)`, and sums the resulting series over `w ≥ d`.

## Main results

* `witnessSize_eq_ceil`, `witnessSize_strictMono`: the size `t(w)`, which takes each value at most
  once.
* `choose_witnessSize_le`: `(41 μ w).choose t(w) ≤ (67 μ) ^ t(w)`. The proof gives the constant
  `e * 656 / 27 = 66.04...`, so it does not give `66`. `choose_witnessSize_le_of_le` is the same
  bound for a set of any size `n ≤ 41 μ w`.
* `summable_witness`, `tsum_witness_le`: for `0 ≤ q` and `x = 67 μ q < 1`, the sum over `w ≥ d` of
  `(41 μ w).choose t(w) * q ^ t(w)` is at most `x ^ t(d) / (1 - x)`.
* `pow_witnessSize_lt_two_pow`: for `μ, w ≥ 1` the bound is smaller than `2 ^ (41 μ w)`, the number
  of all subsets.

## Scope

`choose_witnessSize_le` is the arithmetic for one counting step in a proposed improvement of a
published memory lifetime estimate (arXiv:2611.21749), see issue #1249. The series over `w ≥ d` is a
separate consequence and is not a step of that paper. The iteration over scales and the other
factors in the witness count are not treated. Nothing is proved about the code construction, the
bath, or a critical temperature. The estimates are elementary and no novelty is claimed.
-/

namespace SKEFTHawking.FaultTolerance

/-- The witness size `⌈27 w / 16⌉`, written with natural number division. -/
def witnessSize (w : ℕ) : ℕ := (27 * w + 15) / 16

/-- `witnessSize w` is the ceiling of `27 w / 16`. -/
theorem witnessSize_eq_ceil (w : ℕ) : witnessSize w = ⌈(27 * w / 16 : ℚ)⌉₊ := by
  unfold witnessSize
  refine le_antisymm ?_ (Nat.ceil_le.2 ?_)
  · have h := Nat.le_ceil (27 * w / 16 : ℚ)
    rw [div_le_iff₀ (by norm_num)] at h
    have h' : 27 * w ≤ ⌈(27 * w / 16 : ℚ)⌉₊ * 16 := by exact_mod_cast h
    omega
  · have h : 27 * w ≤ (27 * w + 15) / 16 * 16 := by omega
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast h

/-- Raising `w` by `k` raises the witness size by at least `k`. -/
theorem witnessSize_add_le (d k : ℕ) : witnessSize d + k ≤ witnessSize (d + k) := by
  unfold witnessSize
  omega

/-- **The witness size is strictly increasing,** so it takes each value at most once. -/
theorem witnessSize_strictMono : StrictMono witnessSize :=
  strictMono_nat_of_lt_succ fun w => witnessSize_add_le w 1

/-- **The count of witnesses.** A set of `41 μ w` elements has at most `(67 μ) ^ t` subsets of size
`t = ⌈27 w / 16⌉`. For `w = 0` both sides are `1`. -/
theorem choose_witnessSize_le (μ w : ℕ) :
    (41 * μ * w).choose (witnessSize w) ≤ (67 * μ) ^ witnessSize w := by
  have hw : 27 * w ≤ 16 * witnessSize w := by
    unfold witnessSize
    omega
  set t := witnessSize w
  have hwR : (27 * w : ℝ) ≤ 16 * t := by exact_mod_cast hw
  have hfac : (0 : ℝ) < t.factorial := by positivity
  have h1 : ((41 * μ * w).choose t : ℝ) ≤ (41 * μ * w) ^ t / t.factorial := by
    have := Nat.choose_le_pow_div (α := ℝ) t (41 * μ * w)
    push_cast at this
    exact this
  have h2 : (t : ℝ) ^ t ≤ Real.exp 1 ^ t * t.factorial := by
    have := Real.pow_div_factorial_le_exp (t : ℝ) (Nat.cast_nonneg t) t
    rwa [div_le_iff₀ hfac, ← Real.exp_one_pow] at this
  have h3 : (41 * μ * w : ℝ) ≤ 656 / 27 * μ * t := by
    have : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
    nlinarith
  have h4 : 656 / 27 * Real.exp 1 ≤ 67 := by
    have := Real.exp_one_lt_d9
    linarith
  have h5 : ((41 * μ * w).choose t : ℝ) ≤ (67 * μ) ^ t := by
    refine h1.trans ((div_le_iff₀ hfac).2 ?_)
    calc (41 * μ * w : ℝ) ^ t ≤ (656 / 27 * μ * t) ^ t := by gcongr
      _ = (656 / 27 * μ) ^ t * (t : ℝ) ^ t := by rw [mul_pow]
      _ ≤ (656 / 27 * μ) ^ t * (Real.exp 1 ^ t * t.factorial) := by gcongr
      _ = (656 / 27 * Real.exp 1 * μ) ^ t * t.factorial := by
          rw [← mul_assoc, ← mul_pow]
          ring_nf
      _ ≤ (67 * μ) ^ t * t.factorial := by gcongr
  exact_mod_cast h5

/-- **The count of witnesses in a pool of at most `41 μ w` elements.** A set of `n ≤ 41 μ w`
elements has at most `(67 μ) ^ t` subsets of size `t = ⌈27 w / 16⌉`. -/
theorem choose_witnessSize_le_of_le {n μ w : ℕ} (hn : n ≤ 41 * μ * w) :
    n.choose (witnessSize w) ≤ (67 * μ) ^ witnessSize w :=
  (Nat.choose_le_choose _ hn).trans (choose_witnessSize_le μ w)

section Series

variable {μ : ℕ} {q : ℝ}

/-- One term of the series, compared with a geometric series started at `witnessSize d`. -/
theorem witness_term_le (hq : 0 ≤ q) (hx : 67 * μ * q < 1) (d k : ℕ) :
    ((41 * μ * (d + k)).choose (witnessSize (d + k)) : ℝ) * q ^ witnessSize (d + k) ≤
      (67 * μ * q) ^ witnessSize d * (67 * μ * q) ^ k := by
  have h : ((41 * μ * (d + k)).choose (witnessSize (d + k)) : ℝ) ≤
      (67 * μ) ^ witnessSize (d + k) := by
    exact_mod_cast choose_witnessSize_le μ (d + k)
  calc _ ≤ (67 * μ : ℝ) ^ witnessSize (d + k) * q ^ witnessSize (d + k) := by gcongr
    _ = (67 * μ * q) ^ witnessSize (d + k) := (mul_pow _ _ _).symm
    _ ≤ (67 * μ * q) ^ (witnessSize d + k) :=
        pow_le_pow_of_le_one (by positivity) hx.le (witnessSize_add_le d k)
    _ = _ := pow_add _ _ _

/-- The series over the sizes `w = d + k` converges when `67 μ q < 1`. -/
theorem summable_witness (hq : 0 ≤ q) (hx : 67 * μ * q < 1) (d : ℕ) :
    Summable fun k : ℕ =>
      ((41 * μ * (d + k)).choose (witnessSize (d + k)) : ℝ) * q ^ witnessSize (d + k) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (witness_term_le hq hx d)
    ((summable_geometric_of_lt_one (by positivity) hx).mul_left _)

/-- **The sum over all sizes `w ≥ d`,** written `w = d + k`. With `x = 67 μ q < 1` it is at most
`x ^ ⌈27 d / 16⌉ / (1 - x)`. -/
theorem tsum_witness_le (hq : 0 ≤ q) (hx : 67 * μ * q < 1) (d : ℕ) :
    ∑' k : ℕ, ((41 * μ * (d + k)).choose (witnessSize (d + k)) : ℝ) * q ^ witnessSize (d + k) ≤
      (67 * μ * q) ^ witnessSize d / (1 - 67 * μ * q) := by
  have hg := (summable_geometric_of_lt_one (by positivity) hx).mul_left
    ((67 * μ * q) ^ witnessSize d)
  refine ((summable_witness hq hx d).tsum_le_tsum (witness_term_le hq hx d) hg).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hx, div_eq_mul_inv]

end Series

/-- **Control:** for `μ, w ≥ 1` the bound of `choose_witnessSize_le` is smaller than the number
`2 ^ (41 μ w)` of all subsets, so restricting to subsets of size `⌈27 w / 16⌉` gains something. -/
theorem pow_witnessSize_lt_two_pow {μ w : ℕ} (hμ : 1 ≤ μ) (hw : 1 ≤ w) :
    (67 * μ) ^ witnessSize w < 2 ^ (41 * μ * w) := by
  have ht : witnessSize w ≤ 3 * w := by
    unfold witnessSize
    omega
  have hbase : 67 * μ ≤ 2 ^ (7 + μ) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le
  calc (67 * μ) ^ witnessSize w ≤ (67 * μ) ^ (3 * w) := Nat.pow_le_pow_right (by omega) ht
    _ ≤ (2 ^ (7 + μ)) ^ (3 * w) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((7 + μ) * (3 * w)) := (pow_mul _ _ _).symm
    _ < 2 ^ (41 * μ * w) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- The control at `μ = w = 1`: there `t = 2` and `67 ^ 2 = 4489`, against `2 ^ 41` subsets. -/
example :
    witnessSize 1 = 2 ∧ (67 * 1) ^ witnessSize 1 = 4489 ∧ 4489 < 2 ^ (41 * 1 * 1) := by
  norm_num [witnessSize]

end SKEFTHawking.FaultTolerance
