import Mathlib

/-!
# A binomial count of witnesses and its geometric series

Write `t(w) = ⌈27 w / 16⌉`. This file bounds the number of subsets of size `t(w)` in a set of
`41 μ w` elements by `(67 μ) ^ t(w)`, and sums the resulting series over `w ≥ d`.

## Main results

* `witnessSize_eq_ceil`, `witnessSize_strictMono`: the size `t(w)`, which takes each value at most
  once.
* `choose_witnessSize_le_exp`: `(41 μ w).choose t(w) ≤ ((656 / 27) e μ) ^ t(w)`, where
  `656 e / 27 = 66.04...`.
* `choose_witnessSize_le`: the same with the integer constant `67`. `choose_witnessSize_le_of_le` is
  this bound for a set of any size `n ≤ 41 μ w`.
* `exists_pow_lt_choose_witnessSize`: no constant below `656 e / 27` works for all `μ` and `w`. So
  `656 e / 27` is the least constant (`isLeast_witness_constant`). In particular `66`
  fails (`exists_sixtysix_pow_lt_choose_witnessSize`), so `67` is the best integer constant. The
  proof gives no explicit pair. Numerically (not proved here) the `t(w)`-th root of the count,
  divided by `μ`, is about `66.029` at `μ = 10 ^ 4`, `w = 16000`.
* `summable_witness`, `tsum_witness_le`: for `0 ≤ q` and `x = 67 μ q < 1`, the sum over `w ≥ d` of
  `(41 μ w).choose t(w) * q ^ t(w)` is at most `x ^ t(d) / (1 - x)`.
  `summable_and_tsum_witness_exp_le` is the case `q = exp (-β)` with `β > log (67 μ)`.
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

/-- **The count of witnesses, with the constant `656 e / 27 = 66.04...`.** A set of `41 μ w`
elements has at most `((656 / 27) e μ) ^ t` subsets of size `t = ⌈27 w / 16⌉`. No smaller constant
works for all `μ` and `w` (`exists_pow_lt_choose_witnessSize`, `isLeast_witness_constant`). -/
theorem choose_witnessSize_le_exp (μ w : ℕ) :
    ((41 * μ * w).choose (witnessSize w) : ℝ) ≤
      (656 / 27 * Real.exp 1 * μ) ^ witnessSize w := by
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
  refine h1.trans ((div_le_iff₀ hfac).2 ?_)
  calc (41 * μ * w : ℝ) ^ t ≤ (656 / 27 * μ * t) ^ t := by gcongr
    _ = (656 / 27 * μ) ^ t * (t : ℝ) ^ t := by rw [mul_pow]
    _ ≤ (656 / 27 * μ) ^ t * (Real.exp 1 ^ t * t.factorial) := by gcongr
    _ = (656 / 27 * Real.exp 1 * μ) ^ t * t.factorial := by
        rw [← mul_assoc, ← mul_pow]
        ring_nf

/-- **The count of witnesses.** A set of `41 μ w` elements has at most `(67 μ) ^ t` subsets of size
`t = ⌈27 w / 16⌉`. For `w = 0` both sides are `1`. This is `choose_witnessSize_le_exp` with the
constant `656 e / 27` rounded up to an integer. -/
theorem choose_witnessSize_le (μ w : ℕ) :
    (41 * μ * w).choose (witnessSize w) ≤ (67 * μ) ^ witnessSize w := by
  have h4 : 656 / 27 * Real.exp 1 ≤ 67 := by
    have := Real.exp_one_lt_d9
    linarith
  have h5 : ((41 * μ * w).choose (witnessSize w) : ℝ) ≤ (67 * μ) ^ witnessSize w :=
    (choose_witnessSize_le_exp μ w).trans (by gcongr)
  exact_mod_cast h5

/-- **The count of witnesses in a pool of at most `41 μ w` elements.** A set of `n ≤ 41 μ w`
elements has at most `(67 μ) ^ t` subsets of size `t = ⌈27 w / 16⌉`. -/
theorem choose_witnessSize_le_of_le {n μ w : ℕ} (hn : n ≤ 41 * μ * w) :
    n.choose (witnessSize w) ≤ (67 * μ) ^ witnessSize w :=
  (Nat.choose_le_choose _ hn).trans (choose_witnessSize_le μ w)

/-! ## The constant -/

/-- An upper bound for the factorial, `t! ≤ e t (t / e) ^ t`, without the division. -/
theorem factorial_mul_exp_pow_le {t : ℕ} (ht : 1 ≤ t) :
    (t.factorial : ℝ) * Real.exp 1 ^ t ≤ Real.exp 1 * t * (t : ℝ) ^ t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
    have h : Real.exp 1 * (t : ℝ) ^ (t + 1) ≤ (t + 1) ^ (t + 1) := by
      have h1 : (1 : ℝ) / (t + 1) ≤ Real.log ((t + 1) / t) := by
        have := Real.one_sub_inv_le_log_of_pos (x := (t + 1) / (t : ℝ)) (by positivity)
        refine le_of_eq_of_le ?_ this
        field_simp
        ring
      have h2 : Real.exp 1 ≤ ((t + 1) / t) ^ (t + 1) := by
        rw [← Real.exp_log (show (0 : ℝ) < (t + 1) / t by positivity), ← Real.exp_natCast_mul,
          Real.exp_le_exp]
        rw [div_le_iff₀ (by positivity)] at h1
        push_cast
        linarith
      rwa [div_pow, le_div_iff₀ (by positivity)] at h2
    push_cast [Nat.factorial_succ]
    calc ((t : ℝ) + 1) * t.factorial * Real.exp 1 ^ (t + 1)
        = (t + 1) * Real.exp 1 * (t.factorial * Real.exp 1 ^ t) := by ring
      _ ≤ (t + 1) * Real.exp 1 * (Real.exp 1 * t * (t : ℝ) ^ t) := by gcongr
      _ = (t + 1) * Real.exp 1 * (Real.exp 1 * (t : ℝ) ^ (t + 1)) := by ring
      _ ≤ (t + 1) * Real.exp 1 * (t + 1) ^ (t + 1) := by gcongr
      _ = _ := by ring

/-- **No constant below `656 e / 27` works.** For `0 ≤ c < 656 e / 27` there are `μ` and `w` with
more than `(c μ) ^ t` subsets of size `t = ⌈27 w / 16⌉` in a set of `41 μ w` elements. -/
theorem exists_pow_lt_choose_witnessSize {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 656 / 27 * Real.exp 1) :
    ∃ μ w : ℕ, (c * μ) ^ witnessSize w < ((41 * μ * w).choose (witnessSize w) : ℝ) := by
  have he := Real.exp_pos 1
  -- choose `μ` with `c < (656 / 27 - 1 / μ) e`
  obtain ⟨μ, hμ⟩ := exists_nat_gt (Real.exp 1 / (656 / 27 * Real.exp 1 - c))
  have hgap : 0 < 656 / 27 * Real.exp 1 - c := sub_pos.2 hc
  have hμ0 : (0 : ℝ) < μ := (by positivity : (0 : ℝ) ≤ _).trans_lt hμ
  have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast Nat.cast_pos.1 hμ0
  set b : ℝ := (656 / 27 * μ - 1) * Real.exp 1 with hb
  have hcb : c * μ < b := by
    rw [div_lt_iff₀ hgap] at hμ
    rw [hb]
    linarith
  have hb0 : 0 < b := mul_pos (by linarith) he
  -- the ratio `(c μ / b) ^ t` beats the factor `e t`
  have hr : |c * μ / b| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hb0]
    exact hcb
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr).const_mul (Real.exp 1)
  rw [mul_zero] at hlim
  obtain ⟨m, hN⟩ := (hlim.eventually_lt_const one_pos).exists_forall_of_atTop
  have hm := hN (27 * (m + 1)) (by omega)
  have hm1 : 1 ≤ 27 * (m + 1) := by omega
  clear hN hlim
  refine ⟨μ, 16 * (m + 1), ?_⟩
  have hw : witnessSize (16 * (m + 1)) = 27 * (m + 1) := by
    unfold witnessSize
    omega
  rw [hw]
  set t := 27 * (m + 1) with ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast hm1
  have hn : (((41 * μ * (16 * (m + 1)) : ℕ) : ℝ)) = 656 / 27 * μ * t := by
    rw [ht]
    push_cast
    ring
  set n := 41 * μ * (16 * (m + 1))
  have hnt : t ≤ n := by
    have : (t : ℝ) ≤ n := by rw [hn]; nlinarith
    exact_mod_cast this
  have hfac : (0 : ℝ) < t.factorial := by positivity
  have h1 : ((656 / 27 * μ - 1) * t : ℝ) ^ t ≤ n.choose t * t.factorial := by
    have h := Nat.pow_sub_le_descFactorial n t
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at h
    have h' : (((n + 1 - t : ℕ) : ℝ)) ^ t ≤ n.choose t * t.factorial := by exact_mod_cast h
    refine le_trans (pow_le_pow_left₀ (mul_nonneg (by linarith) ht0.le) ?_ t) h'
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [hn]
    linarith
  have h2 := factorial_mul_exp_pow_le hm1
  have h3 : Real.exp 1 * t * (c * μ) ^ t < b ^ t := by
    rw [div_pow, pow_one, mul_div_assoc', mul_div_assoc', div_lt_one (by positivity)] at hm
    linarith
  refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ (t.factorial : ℝ) * Real.exp 1 ^ t)
  calc (c * μ) ^ t * (t.factorial * Real.exp 1 ^ t)
      ≤ (c * μ) ^ t * (Real.exp 1 * t * (t : ℝ) ^ t) := by gcongr
    _ = Real.exp 1 * t * (c * μ) ^ t * (t : ℝ) ^ t := by ring
    _ < b ^ t * (t : ℝ) ^ t := by gcongr
    _ = ((656 / 27 * μ - 1) * t : ℝ) ^ t * Real.exp 1 ^ t := by rw [hb]; simp only [mul_pow]; ring
    _ ≤ n.choose t * t.factorial * Real.exp 1 ^ t := by gcongr
    _ = _ := by ring

/-- **`656 e / 27` is the least constant.** It is the smallest real `c ≥ 0` for which a set of
`41 μ w` elements has at most `(c μ) ^ ⌈27 w / 16⌉` subsets of size `⌈27 w / 16⌉` for all `μ` and
`w`. -/
theorem isLeast_witness_constant :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ μ w : ℕ,
      ((41 * μ * w).choose (witnessSize w) : ℝ) ≤ (c * μ) ^ witnessSize w}
      (656 / 27 * Real.exp 1) := by
  refine ⟨⟨by positivity, choose_witnessSize_le_exp⟩, fun c ⟨hc0, hc⟩ => ?_⟩
  by_contra hlt
  obtain ⟨μ, w, h⟩ := exists_pow_lt_choose_witnessSize hc0 (not_le.1 hlt)
  exact (hc μ w).not_gt h

/-- **The constant `66` is false,** so `67` is the best integer constant in
`choose_witnessSize_le`. -/
theorem exists_sixtysix_pow_lt_choose_witnessSize :
    ∃ μ w : ℕ, (66 * μ) ^ witnessSize w < (41 * μ * w).choose (witnessSize w) := by
  obtain ⟨μ, w, h⟩ := exists_pow_lt_choose_witnessSize (c := 66) (by norm_num) (by
    have := Real.exp_one_gt_d9
    linarith)
  exact ⟨μ, w, by exact_mod_cast h⟩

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

/-- **The series with Boltzmann weight.** For `q = exp (-β)` with `β > log (67 μ)` the series over
`w ≥ d` converges, with the bound of `tsum_witness_le`. -/
theorem summable_and_tsum_witness_exp_le {β : ℝ} (hβ : Real.log (67 * μ) < β) (d : ℕ) :
    (Summable fun k : ℕ => ((41 * μ * (d + k)).choose (witnessSize (d + k)) : ℝ) *
      Real.exp (-β) ^ witnessSize (d + k)) ∧
    ∑' k : ℕ, ((41 * μ * (d + k)).choose (witnessSize (d + k)) : ℝ) *
        Real.exp (-β) ^ witnessSize (d + k) ≤
      (67 * μ * Real.exp (-β)) ^ witnessSize d / (1 - 67 * μ * Real.exp (-β)) := by
  have hx : 67 * μ * Real.exp (-β) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos β)]
    exact Real.lt_exp_of_log_lt hβ
  exact ⟨summable_witness (Real.exp_pos _).le hx d, tsum_witness_le (Real.exp_pos _).le hx d⟩

/-- The series at `μ = 1`, `q = 1 / 100`, `d = 1`: there `x = 0.67`, and the sum is at most
`0.67 ^ 2 / 0.33 = 4489 / 3300`. -/
example : ∑' k : ℕ, ((41 * (1 + k)).choose (witnessSize (1 + k)) : ℝ) *
    (1 / 100) ^ witnessSize (1 + k) ≤ 4489 / 3300 := by
  have h := tsum_witness_le (μ := 1) (q := 1 / 100) (by norm_num) (by norm_num) 1
  norm_num [show witnessSize 1 = 2 from rfl] at h ⊢
  exact h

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
