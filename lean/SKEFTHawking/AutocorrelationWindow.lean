import SKEFTHawking.VerifiedStatistics
import Mathlib

/-!
# Window dependence of the integrated autocorrelation time

Algebraic facts about the estimator `intAutocorrTime` of `VerifiedJackknife`, for arbitrary data
`x : Fin n → ℝ`. The library's `autocovariance n x t` is the raw lag sum
`C(t) = ∑_{i < n - t} (x i - x̄) (x (i + t) - x̄)`, with no factor depending on `t`.

* The deviations from the sample mean sum to zero, so `C(0) + 2 ∑_{t=1}^{n-1} C(t) = 0`. Summed
  over every lag, the estimated integrated autocorrelation time vanishes for all nonconstant
  data.
* `intAutocorrTime` allows windows `W ≤ n - 2`. At `W = n - 2` it equals
  `-(x 0 - x̄) (x (n-1) - x̄) / C(0)`, whose absolute value is at most `1/2`.
* Nonconstant data have a strictly negative `C(t)` at some lag `1 ≤ t ≤ n - 1`.
* The triangular (Bartlett) window turns the sum into a sum of squares, so that the estimate is
  strictly positive for nonconstant data.

These are textbook facts of time series analysis. They show that the unweighted estimate carries no
information on the correlation time once the window extends over the whole data, and they say
nothing about how to choose a shorter window.

## References

- Priestley, "Spectral Analysis and Time Series" (Academic Press, 1981)
- Wolff, Comput. Phys. Commun. 156, 143 (2004)
-/

open Finset BigOperators

namespace SKEFTHawking.AutocorrelationWindow

open SKEFTHawking.VerifiedStatistics

/-! ## 1. Zero padding and lag sums -/

/-- Deviation of the data from the sample mean, extended by zero to all integer positions. -/
noncomputable def paddedDeviation (n : ℕ) (x : Fin n → ℝ) (k : ℤ) : ℝ :=
  if h : 0 ≤ k ∧ k < n then x ⟨k.toNat, by omega⟩ - sampleMean n x else 0

private theorem padded_nat (n : ℕ) (x : Fin n → ℝ) (i : ℕ) (h : i < n) :
    paddedDeviation n x (i : ℤ) = x ⟨i, h⟩ - sampleMean n x := by
  unfold paddedDeviation
  rw [dite_eq_left ⟨by omega, by omega⟩]
  simp

private theorem padded_out (n : ℕ) (x : Fin n → ℝ) (k : ℤ) (h : k < 0 ∨ (n : ℤ) ≤ k) :
    paddedDeviation n x k = 0 := by
  unfold paddedDeviation
  rw [dite_eq_right (by omega)]

private theorem autocov_eq (n : ℕ) (x : Fin n → ℝ) (t : ℕ) (ht : t < n) :
    autocovariance n x t ht = ∑ i ∈ range (n - t),
      paddedDeviation n x (i : ℤ) * paddedDeviation n x ((i : ℤ) + t) := by
  rw [Finset.sum_range]
  unfold autocovariance
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [padded_nat n x i (by omega), ← Nat.cast_add, padded_nat n x (i + t) (by omega)]

private theorem sum_padded (n : ℕ) (x : Fin n → ℝ) :
    ∑ i ∈ range n, paddedDeviation n x (i : ℤ) = 0 := by
  rw [Finset.sum_range, Finset.sum_congr rfl fun (i : Fin n) _ => padded_nat n x i.val i.isLt]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := by positivity
    simp only [Fin.eta, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sampleMean]
    field_simp
    ring

private theorem sum_sum_symm (F : ℕ → ℕ → ℝ) (hF : ∀ i j, F i j = F j i) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, F i j = ∑ i ∈ range n, F i i +
      2 * ∑ t ∈ range n, ∑ i ∈ range (n - (t + 1)), F i (i + (t + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), F i j =
        ∑ i ∈ range n, ∑ j ∈ range n, F i j + 2 * ∑ i ∈ range n, F i n + F n n := by
      simp only [sum_range_succ, sum_add_distrib]
      rw [sum_congr rfl (fun i _ => hF n i)]
      ring
    have h2 : ∑ t ∈ range (n + 1), ∑ i ∈ range (n + 1 - (t + 1)), F i (i + (t + 1)) =
        ∑ t ∈ range n, ∑ i ∈ range (n - (t + 1)), F i (i + (t + 1)) +
          ∑ i ∈ range n, F i n := by
      rw [sum_range_succ, show n + 1 - (n + 1) = 0 by omega, range_zero, sum_empty, add_zero,
        ← sum_range_reflect (fun i => F i n), ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have ht := mem_range.1 ht
      rw [show n + 1 - (t + 1) = (n - (t + 1)) + 1 by omega, sum_range_succ,
        show n - (t + 1) + (t + 1) = n by omega, show n - (t + 1) = n - 1 - t by omega]
    rw [h1, h2, ih, sum_range_succ]
    ring

/-- The lag-zero sum `C(0)` is strictly positive exactly when the data are not constant. -/
theorem autocovariance_zero_pos_iff (n : ℕ) (x : Fin n → ℝ) (hn : 0 < n) :
    0 < autocovariance n x 0 hn ↔ ∃ i j, x i ≠ x j := by
  have h0 : autocovariance n x 0 hn = ∑ i : Fin n, (x i - sampleMean n x) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [h0]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hm : ∀ i, x i - sampleMean n x = 0 := by
      intro i
      have : (n : ℝ) ≠ 0 := by positivity
      rw [sampleMean, Finset.sum_congr rfl fun j _ => hc j i]
      simp [this]
    simp [hm] at h
  · rintro ⟨i, j, hij⟩
    have hne : x i - sampleMean n x ≠ 0 ∨ x j - sampleMean n x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hij (by linarith [hc.1, hc.2])
    rcases hne with h | h
    · exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, by positivity⟩
    · exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, by positivity⟩

/-! ## 2. The full window -/

/-- **Exact cancellation over all lags.** The raw lag sums satisfy
`C(0) + 2 ∑_{t=1}^{n-1} C(t) = (∑ (x i - x̄))² = 0` for any data. -/
theorem autocovariance_full_sum (n : ℕ) (x : Fin n → ℝ) (hn : 0 < n) :
    autocovariance n x 0 hn +
      2 * ∑ t : Fin (n - 1), autocovariance n x (t.val + 1) (by omega) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key := sum_sum_symm (fun i j => paddedDeviation (m + 1) x (i : ℤ) *
    paddedDeviation (m + 1) x (j : ℤ)) (fun i j => mul_comm _ _) (m + 1)
  simp only [← Finset.mul_sum, sum_padded, mul_zero, Finset.sum_const_zero] at key
  have h2 := Finset.sum_range_succ (fun t => ∑ i ∈ range (m + 1 - (t + 1)),
    paddedDeviation (m + 1) x (i : ℤ) * paddedDeviation (m + 1) x ((i + (t + 1) : ℕ) : ℤ)) m
  simp only [Nat.sub_self, range_zero, sum_empty, add_zero] at h2
  rw [h2] at key
  rw [autocov_eq, Finset.sum_congr rfl fun (t : Fin (m + 1 - 1)) _ =>
    autocov_eq (m + 1) x (t.val + 1) (by omega)]
  simp only [Nat.sub_zero, Nat.cast_zero, add_zero]
  rw [Finset.sum_range (n := m)] at key
  push_cast at key ⊢
  exact key.symm

/-- **The estimate summed over every lag is zero.** For nonconstant data
`1/2 + ∑_{t=1}^{n-1} C(t)/C(0) = 0`, whatever the correlations of the process that produced
them. This window, `W = n - 1`, is one more than `intAutocorrTime` admits. -/
theorem normalizedAutocorr_full_sum (n : ℕ) (x : Fin n → ℝ) (hx : ∃ i j, x i ≠ x j) :
    1 / 2 + ∑ t : Fin (n - 1), normalizedAutocorr n x (t.val + 1) (by omega) = 0 := by
  have hn : 0 < n := by obtain ⟨i, _⟩ := hx; exact i.pos
  have h0 := (autocovariance_zero_pos_iff n x hn).2 hx
  have h := autocovariance_full_sum n x hn
  have hs : ∑ t : Fin (n - 1), normalizedAutocorr n x (t.val + 1) (by omega) =
      (∑ t : Fin (n - 1), autocovariance n x (t.val + 1) (by omega)) /
        autocovariance n x 0 hn := by
    rw [Finset.sum_div]
    rfl
  rw [hs]
  field_simp
  linarith

/-! ## 3. The last window the library admits -/

/-- **Value at the last admissible window.** `intAutocorrTime` requires `W + 1 < n`. At
`W = n - 2` only the lag `n - 1` is missing from the full sum, and for nonconstant data
`τ = -(x 0 - x̄) (x (n-1) - x̄) / C(0)`: the estimate depends only on `C(0)` and on the
deviations of the two end points from the mean. -/
theorem intAutocorrTime_last_window (n : ℕ) (x : Fin n → ℝ) (hn : 2 ≤ n)
    (hx : ∃ i j, x i ≠ x j) :
    intAutocorrTime n x (n - 2) (by omega) =
      -((x ⟨0, by omega⟩ - sampleMean n x) * (x ⟨n - 1, by omega⟩ - sampleMean n x)) /
        autocovariance n x 0 (by omega) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h0 := (autocovariance_zero_pos_iff (m + 2) x (by omega)).2 hx
  have h : autocovariance (m + 2) x 0 (by omega) +
      2 * ∑ t : Fin (m + 1), autocovariance (m + 2) x (t.val + 1) (by omega) = 0 :=
    autocovariance_full_sum (m + 2) x (by omega)
  have hlast : autocovariance (m + 2) x (m + 1) (by omega) =
      (x ⟨0, by omega⟩ - sampleMean (m + 2) x) *
        (x ⟨m + 1, by omega⟩ - sampleMean (m + 2) x) := by
    rw [autocov_eq, show m + 2 - (m + 1) = 1 by omega, Finset.sum_range_one,
      padded_nat _ x 0 (by omega), ← Nat.cast_add, padded_nat _ x (0 + (m + 1)) (by omega)]
    simp
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.val_castSucc, Fin.val_last] at h
  rw [hlast] at h
  have hdef : intAutocorrTime (m + 2) x (m + 2 - 2) (by omega) = 1 / 2 +
      ∑ t : Fin m, autocovariance (m + 2) x (t.val + 1) (by omega) /
        autocovariance (m + 2) x 0 (by omega) := rfl
  rw [hdef, ← Finset.sum_div]
  simp only [show m + 2 - 1 = m + 1 by omega]
  field_simp
  linarith

/-- At the last admissible window the estimate lies in `[-1/2, 1/2]` for any nonconstant data. It
therefore never exceeds `1/2`, the value for uncorrelated data. -/
theorem abs_intAutocorrTime_last_window_le (n : ℕ) (x : Fin n → ℝ) (hn : 2 ≤ n)
    (hx : ∃ i j, x i ≠ x j) :
    |intAutocorrTime n x (n - 2) (by omega)| ≤ 1 / 2 := by
  have h0 := (autocovariance_zero_pos_iff n x (by omega)).2 hx
  have hsum : autocovariance n x 0 (by omega) = ∑ i : Fin n, (x i - sampleMean n x) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    simp only [ne_eq, Fin.mk.injEq]
    omega
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ {(⟨0, by omega⟩ : Fin n), ⟨n - 1, by omega⟩})
    (f := fun i => (x i - sampleMean n x) ^ 2) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_pair hne, ← hsum] at h2
  rw [intAutocorrTime_last_window n x hn hx, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_neg,
    abs_le]
  constructor
  · nlinarith [sq_nonneg (x ⟨0, by omega⟩ - sampleMean n x +
      (x ⟨n - 1, by omega⟩ - sampleMean n x))]
  · nlinarith [sq_nonneg (x ⟨0, by omega⟩ - sampleMean n x -
      (x ⟨n - 1, by omega⟩ - sampleMean n x))]

/-! ## 4. The sign hypothesis of the library's lower bound -/

/-- **Some lag sum is strictly negative.** For nonconstant data `C(t) < 0` for at least one lag
`1 ≤ t ≤ n - 1`. The hypothesis `C(t) ≥ 0` of `intAutocorrTime_ge_half` and
`effectiveSampleSize_le_n` can thus hold on a window, but never at all lags. -/
theorem exists_autocovariance_neg (n : ℕ) (x : Fin n → ℝ) (hx : ∃ i j, x i ≠ x j) :
    ∃ t : Fin (n - 1), autocovariance n x (t.val + 1) (by omega) < 0 := by
  have hn : 0 < n := by obtain ⟨i, _⟩ := hx; exact i.pos
  have h0 := (autocovariance_zero_pos_iff n x hn).2 hx
  by_contra hc
  push Not at hc
  linarith [autocovariance_full_sum n x hn, Finset.sum_nonneg fun t (_ : t ∈ univ) => hc t]

/-- **The sign hypothesis at the last admissible window forces all its lag sums to vanish.** If the
data are nonconstant and `C(t) ≥ 0` for every `1 ≤ t ≤ n - 2`, then `C(t) = 0` for all these
lags. There `intAutocorrTime_ge_half` only ever gives the equality `τ = 1/2`. -/
theorem autocovariance_eq_zero_of_nonneg_last_window (n : ℕ) (x : Fin n → ℝ) (hn : 2 ≤ n)
    (hx : ∃ i j, x i ≠ x j)
    (hpos : ∀ t : Fin (n - 2), autocovariance n x (t.val + 1) (by omega) ≥ 0)
    (t : Fin (n - 2)) : autocovariance n x (t.val + 1) (by omega) = 0 := by
  have h0 := (autocovariance_zero_pos_iff n x (by omega)).2 hx
  have h1 := (abs_le.1 (abs_intAutocorrTime_last_window_le n x hn hx)).2
  have hdef : intAutocorrTime n x (n - 2) (by omega) = 1 / 2 +
      ∑ t : Fin (n - 2), autocovariance n x (t.val + 1) (by omega) /
        autocovariance n x 0 (by omega) := rfl
  rw [hdef] at h1
  have hnn : ∀ s ∈ (univ : Finset (Fin (n - 2))), 0 ≤ autocovariance n x (s.val + 1) (by omega) /
      autocovariance n x 0 (by omega) := fun s _ => div_nonneg (hpos s) h0.le
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
    (le_antisymm (by linarith) (Finset.sum_nonneg hnn)) t (mem_univ _)
  exact (div_eq_zero_iff.1 hz).resolve_right h0.ne'

/-- **A negative estimate at an allowed window.** For the data `(1, -2, 1)` and `W = 1` the
estimated integrated autocorrelation time is `-1/6`. -/
theorem intAutocorrTime_three_point :
    intAutocorrTime 3 ![1, -2, 1] 1 (by omega) = -1 / 6 := by
  have h := intAutocorrTime_last_window 3 ![1, -2, 1] (by omega) ⟨0, 1, by norm_num⟩
  have h0 : autocovariance 3 ![1, -2, 1] 0 (by omega) = 6 := by
    rw [autocovariance, sampleMean]
    simp [Fin.sum_univ_three]
    norm_num
  rw [h0] at h
  refine h.trans ?_
  simp [sampleMean, Fin.sum_univ_three]
  norm_num

/-- For the same data and window the "effective sample size" is `-9`. -/
theorem effectiveSampleSize_three_point :
    effectiveSampleSize 3 ![1, -2, 1] 1 (by omega) = -9 := by
  rw [effectiveSampleSize, intAutocorrTime_three_point]
  norm_num

/-- The data `(1, 0, -1)` attain the upper bound `1/2` at the last admissible window. -/
theorem intAutocorrTime_three_point_half :
    intAutocorrTime 3 ![1, 0, -1] 1 (by omega) = 1 / 2 := by
  have h := intAutocorrTime_last_window 3 ![1, 0, -1] (by omega) ⟨0, 1, by norm_num⟩
  have h0 : autocovariance 3 ![1, 0, -1] 0 (by omega) = 2 := by
    rw [autocovariance, sampleMean]
    simp [Fin.sum_univ_three]
    norm_num
  rw [h0] at h
  refine h.trans ?_
  simp [sampleMean, Fin.sum_univ_three]

/-! ## 5. The triangular window -/

private theorem shifted_sum (n : ℕ) (x : Fin n → ℝ) (W j t : ℕ) (hj : j ≤ W) :
    ∑ k ∈ Finset.Ico (-(W : ℤ)) n,
        paddedDeviation n x (k + j) * paddedDeviation n x (k + (j + t : ℕ)) =
      ∑ i ∈ range (n - t), paddedDeviation n x (i : ℤ) * paddedDeviation n x ((i : ℤ) + t) := by
  symm
  refine Finset.sum_of_injOn (fun i : ℕ => (i : ℤ) - j) ?_ ?_ ?_ ?_
  · intro a _ b _ hab
    simp only at hab
    omega
  · intro i hi
    simp only [coe_range, Set.mem_Iio, coe_Ico, Set.mem_Ico] at hi ⊢
    omega
  · intro k _ hk
    by_cases h1 : k + j < 0
    · rw [padded_out n x _ (Or.inl h1), zero_mul]
    · by_cases h2 : k + j < (n - t : ℕ)
      · exact absurd ⟨(k + j).toNat, by simp only [coe_range, Set.mem_Iio]; omega,
          by simp only; omega⟩ hk
      · rw [padded_out n x (k + (j + t : ℕ)) (Or.inr (by omega)), mul_zero]
  · intro i _
    simp only [Nat.cast_add]
    congr 2 <;> ring

/-- **The triangular window gives a sum of squares.** With the deviations `y` extended by zero
outside the data, `C(0) + 2 ∑_{t=1}^{W} (1 - t/(W+1)) C(t) = (1/(W+1)) ∑_k (∑_{j=0}^{W} y_{k+j})²`.
Every window `W ≤ n - 1` is allowed. -/
theorem bartlett_sum_eq_sum_sq (n : ℕ) (x : Fin n → ℝ) (W : ℕ) (hW : W < n) :
    autocovariance n x 0 (by omega) + 2 * ∑ t : Fin W,
        (1 - ((t.val : ℝ) + 1) / (W + 1)) * autocovariance n x (t.val + 1) (by omega) =
      1 / ((W : ℝ) + 1) * ∑ k ∈ Finset.Ico (-(W : ℤ)) n,
        (∑ j ∈ range (W + 1), paddedDeviation n x (k + j)) ^ 2 := by
  have hW0 : (W : ℝ) + 1 ≠ 0 := by positivity
  have key := sum_sum_symm (fun j l => ∑ k ∈ Finset.Ico (-(W : ℤ)) n,
    paddedDeviation n x (k + j) * paddedDeviation n x (k + l))
    (fun i j => Finset.sum_congr rfl fun k _ => mul_comm _ _) (W + 1)
  have hsq : ∑ k ∈ Finset.Ico (-(W : ℤ)) n,
      (∑ j ∈ range (W + 1), paddedDeviation n x (k + j)) ^ 2 =
      ∑ j ∈ range (W + 1), ∑ l ∈ range (W + 1), ∑ k ∈ Finset.Ico (-(W : ℤ)) n,
        paddedDeviation n x (k + j) * paddedDeviation n x (k + l) := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hdiag : ∑ j ∈ range (W + 1), ∑ k ∈ Finset.Ico (-(W : ℤ)) n,
      paddedDeviation n x (k + j) * paddedDeviation n x (k + j) =
      (W + 1) * autocovariance n x 0 (by omega) := by
    have h : ∀ j ∈ range (W + 1), ∑ k ∈ Finset.Ico (-(W : ℤ)) n,
        paddedDeviation n x (k + j) * paddedDeviation n x (k + j) =
        autocovariance n x 0 (by omega) := fun j hj => by
      rw [autocov_eq]
      exact shifted_sum n x W j 0 (by have := mem_range.1 hj; omega)
    rw [Finset.sum_congr rfl h]
    simp
  have hoff : ∑ t ∈ range (W + 1), ∑ j ∈ range (W + 1 - (t + 1)),
      ∑ k ∈ Finset.Ico (-(W : ℤ)) n,
        paddedDeviation n x (k + j) * paddedDeviation n x (k + (j + (t + 1) : ℕ)) =
      ∑ t : Fin W, ((W : ℝ) - t.val) * autocovariance n x (t.val + 1) (by omega) := by
    rw [Finset.sum_range_succ, Nat.sub_self, range_zero, sum_empty, add_zero, Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht := t.isLt
    rw [Finset.sum_congr rfl fun j hj =>
      shifted_sum n x W j (t + 1) (by have := mem_range.1 hj; omega),
      ← autocov_eq n x (t + 1) (by omega), Finset.sum_const, card_range, nsmul_eq_mul,
      Nat.add_sub_add_right, Nat.cast_sub ht.le]
  rw [hsq, key, hdiag, hoff, mul_add, ← mul_assoc, one_div_mul_cancel hW0, one_mul,
    mul_left_comm, Finset.mul_sum (a := 1 / ((W : ℝ) + 1))]
  congr 2
  refine Finset.sum_congr rfl fun t _ => ?_
  field_simp
  ring

/-- Integrated autocorrelation time estimated with the triangular (Bartlett) window,
`1/2 + ∑_{t=1}^{W} (1 - t/(W+1)) C(t)/C(0)`, for any `W ≤ n - 1`. -/
noncomputable def bartlettAutocorrTime (n : ℕ) (x : Fin n → ℝ) (W : ℕ) (hW : W < n) : ℝ :=
  1 / 2 + ∑ t : Fin W,
    (1 - ((t.val : ℝ) + 1) / (W + 1)) * normalizedAutocorr n x (t.val + 1) (by omega)

/-- **The triangular window gives a positive estimate.** For nonconstant data its estimate of the
integrated autocorrelation time is strictly positive at every window `W ≤ n - 1`, in contrast to
`intAutocorrTime_three_point`. Nothing is claimed about the bias of this estimate. -/
theorem bartlettAutocorrTime_pos (n : ℕ) (x : Fin n → ℝ) (W : ℕ) (hW : W < n)
    (hx : ∃ i j, x i ≠ x j) : 0 < bartlettAutocorrTime n x W hW := by
  classical
  have h0 := (autocovariance_zero_pos_iff n x (by omega)).2 hx
  have hex : ∃ i : ℕ, paddedDeviation n x (i : ℤ) ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [autocov_eq] at h0
    simp [hc] at h0
  have hmin := Nat.find_spec hex
  have hlt : Nat.find hex < n := by
    by_contra hc
    exact hmin (padded_out n x _ (Or.inr (by omega)))
  have hwin : ∑ j ∈ range (W + 1), paddedDeviation n x ((Nat.find hex : ℤ) - W + j) =
      paddedDeviation n x (Nat.find hex : ℤ) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, sub_add_cancel]
    intro j hj
    have hj := mem_range.1 hj
    by_cases hneg : (Nat.find hex : ℤ) - W + j < 0
    · exact padded_out n x _ (Or.inl hneg)
    · have := not_not.1 (Nat.find_min hex (m := ((Nat.find hex : ℤ) - W + j).toNat) (by omega))
      rwa [Int.toNat_of_nonneg (by omega)] at this
  have hpos : 0 < ∑ k ∈ Finset.Ico (-(W : ℤ)) n,
      (∑ j ∈ range (W + 1), paddedDeviation n x (k + j)) ^ 2 := by
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨(Nat.find hex : ℤ) - W, ?_, ?_⟩
    · rw [Finset.mem_Ico]
      omega
    · rw [hwin]
      positivity
  have hB := bartlett_sum_eq_sum_sq n x W hW
  have hr : 0 < 1 / ((W : ℝ) + 1) * ∑ k ∈ Finset.Ico (-(W : ℤ)) n,
      (∑ j ∈ range (W + 1), paddedDeviation n x (k + j)) ^ 2 := by positivity
  rw [← hB] at hr
  have heq : bartlettAutocorrTime n x W hW = (autocovariance n x 0 (by omega) + 2 * ∑ t : Fin W,
      (1 - ((t.val : ℝ) + 1) / (W + 1)) * autocovariance n x (t.val + 1) (by omega)) /
        (2 * autocovariance n x 0 (by omega)) := by
    have hs : ∑ t : Fin W, (1 - ((t.val : ℝ) + 1) / (W + 1)) *
        normalizedAutocorr n x (t.val + 1) (by omega) = (∑ t : Fin W,
          (1 - ((t.val : ℝ) + 1) / (W + 1)) * autocovariance n x (t.val + 1) (by omega)) /
            autocovariance n x 0 (by omega) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => (mul_div_assoc _ _ _).symm
    rw [bartlettAutocorrTime, hs]
    field_simp
  rw [heq]
  positivity

end SKEFTHawking.AutocorrelationWindow
