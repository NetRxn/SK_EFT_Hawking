import SKEFTHawking.VerifiedStatistics
import Mathlib

/-!
# Variance of a sample mean for correlated data

Square-integrable real random variables `x 0, …, x (n-1)` with a common mean. The module computes
the variance of their sample mean and the expectation of the delete-one jackknife estimate of it.
`jackknife_mean_case` of `VerifiedStatistics` identifies that estimate with `s² / n`, so the
expectation follows from that of the sample variance.

* For arbitrary covariances the jackknife misses the mean off-diagonal covariance exactly.
* For `cov(x i, x j) = v ρ(|i - j|)` the variance of the mean is `(v / n) 2τ_n`, where
  `2τ_n = 1 + 2 ∑_{t=1}^{n-1} (1 - t/n) ρ(t)`, and the jackknife has the right expectation iff
  `2τ_n = 1`.
* For `ρ(t) = a ^ t`, realised by a Gaussian autoregressive sequence, the ratio of the expected
  jackknife to the variance tends to `(1 - a) / (1 + a)`.
* Averages over blocks of length `B` form a sequence of the same kind when `twoTau B ρ ≠ 0`. For
  `ρ(t) = a ^ t` the relative bias of the jackknife over blocks is explicit, and it vanishes like
  `1 / B`.

These are textbook facts. They concern expectations of the variance estimate of a mean only.

## References

- Priestley, "Spectral Analysis and Time Series" (Academic Press, 1981)
- Efron, "The Jackknife, the Bootstrap" (SIAM, 1982)
-/

open Finset BigOperators MeasureTheory ProbabilityTheory Filter Topology

namespace SKEFTHawking.CorrelatedMean

open SKEFTHawking.VerifiedStatistics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ## 1. Arbitrary covariances -/

/-- Delete-one jackknife estimate of the variance of the sample mean. -/
noncomputable def jackknifeOfMean (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  jackknifeVariance n fun i => (∑ j : Fin n, if j = i then 0 else x j) / (n - 1 : ℝ)

private theorem memLp_sampleMean {n : ℕ} {x : Fin n → Ω → ℝ} (hx : ∀ i, MemLp (x i) 2 P) :
    MemLp (fun ω => sampleMean n fun i => x i ω) 2 P := by
  have h := (memLp_finsetSum (μ := P) univ fun i _ => hx i).const_mul (n : ℝ)⁻¹
  simpa only [sampleMean, div_eq_inv_mul] using h

/-- **Variance of a sample mean, arbitrary covariances:** the sum of all covariances over `n²`. -/
theorem variance_sampleMean [IsProbabilityMeasure P] {n : ℕ} {x : Fin n → Ω → ℝ}
    (hx : ∀ i, MemLp (x i) 2 P) :
    Var[fun ω => sampleMean n fun i => x i ω; P] =
      (∑ i, ∑ j, cov[x i, x j; P]) / (n : ℝ) ^ 2 := by
  have h : (fun ω => sampleMean n fun i => x i ω) = fun ω => (n : ℝ)⁻¹ * (∑ i, x i) ω := by
    funext ω
    simp only [sampleMean, div_eq_inv_mul, Finset.sum_apply]
  rw [h, variance_const_mul, variance_sum hx, inv_pow, div_eq_inv_mul]

private theorem integral_sub_sq [IsProbabilityMeasure P] {f : Ω → ℝ} {m : ℝ} (hf : MemLp f 2 P)
    (hm : ∫ ω, f ω ∂P = m) : ∫ ω, (f ω - m) ^ 2 ∂P = Var[f; P] := by
  rw [variance_eq_integral hf.aemeasurable, hm]

/-- **Expectation of the jackknife, arbitrary covariances.** For a common mean,
`E[s² / n] = (∑ᵢ cᵢᵢ - (1/n) ∑ᵢⱼ cᵢⱼ) / (n (n - 1))`, where `c` is the covariance matrix. -/
theorem integral_jackknifeOfMean [IsProbabilityMeasure P] {n : ℕ} {x : Fin n → Ω → ℝ} {m : ℝ}
    (hn : 2 ≤ n) (hx : ∀ i, MemLp (x i) 2 P) (hm : ∀ i, ∫ ω, x i ω ∂P = m) :
    ∫ ω, jackknifeOfMean n (fun i => x i ω) ∂P =
      (∑ i, cov[x i, x i; P] - (∑ i, ∑ j, cov[x i, x j; P]) / n) / (n * (n - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hmean : ∫ ω, sampleMean n (fun i => x i ω) ∂P = m := by
    simp only [sampleMean]
    rw [integral_div, integral_finsetSum _ fun i _ => (hx i).integrable (by norm_num)]
    simp only [hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpt : ∀ ω, jackknifeOfMean n (fun i => x i ω) = (∑ i, (x i ω - m) ^ 2 -
      n * (sampleMean n (fun i => x i ω) - m) ^ 2) / (n * (n - 1)) := by
    intro ω
    have hS : ∑ i, x i ω = n * sampleMean n (fun i => x i ω) := by
      rw [sampleMean]
      field_simp
    have hsq : ∑ i, (x i ω - sampleMean n (fun i => x i ω)) ^ 2 =
        ∑ i, (x i ω - m) ^ 2 - n * (sampleMean n (fun i => x i ω) - m) ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hS,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hj := jackknife_mean_case n (fun i => x i ω) hn
    simp only at hj
    rw [jackknifeOfMean, hj, sampleVariance]
    simp only
    rw [hsq, div_div, mul_comm ((n : ℝ) - 1)]
  have hi : ∀ i, Integrable (fun ω => (x i ω - m) ^ 2) P := fun i =>
    ((hx i).sub (memLp_const m)).integrable_sq
  have hi' : Integrable (fun ω => (sampleMean n (fun i => x i ω) - m) ^ 2) P :=
    ((memLp_sampleMean hx).sub (memLp_const m)).integrable_sq
  simp only [hpt]
  rw [integral_div, integral_sub (integrable_finsetSum _ fun i _ => hi i) (hi'.const_mul _),
    integral_finsetSum _ fun i _ => hi i, integral_const_mul,
    integral_sub_sq (memLp_sampleMean hx) hmean, variance_sampleMean hx]
  simp only [integral_sub_sq (hx _) (hm _), covariance_self (hx _).aemeasurable]
  congr 2
  field_simp

/-- **Bias of the jackknife, arbitrary covariances.** The expected jackknife minus the variance of
the mean is minus the average of the `n (n - 1)` off-diagonal covariances. -/
theorem integral_jackknifeOfMean_sub_variance [IsProbabilityMeasure P] {n : ℕ}
    {x : Fin n → Ω → ℝ} {m : ℝ} (hn : 2 ≤ n) (hx : ∀ i, MemLp (x i) 2 P)
    (hm : ∀ i, ∫ ω, x i ω ∂P = m) :
    ∫ ω, jackknifeOfMean n (fun i => x i ω) ∂P - Var[fun ω => sampleMean n fun i => x i ω; P] =
      -((∑ i, ∑ j, cov[x i, x j; P] - ∑ i, cov[x i, x i; P]) / (n * (n - 1))) := by
  rw [integral_jackknifeOfMean hn hx hm, variance_sampleMean hx]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ## 2. Covariances depending on the separation -/

/-- Square-integrable variables with common mean `m` and covariances `v ρ(|i - j|)`, where
`ρ 0 = 1`, so that `v` is the common variance. -/
structure StationarySequence (P : Measure Ω) {n : ℕ} (x : Fin n → Ω → ℝ) (m v : ℝ)
    (ρ : ℕ → ℝ) : Prop where
  /-- Each variable is square integrable. -/
  memLp : ∀ i, MemLp (x i) 2 P
  /-- The mean is common. -/
  mean_eq : ∀ i, ∫ ω, x i ω ∂P = m
  /-- The covariance depends on the separation only. -/
  cov_eq : ∀ i j, cov[x i, x j; P] = v * ρ ((i.val : ℤ) - j.val).natAbs
  /-- The correlation function is normalised. -/
  corr_zero : ρ 0 = 1

/-- Twice the integrated autocorrelation time at finite sample size,
`2τ_n = 1 + 2 ∑_{t=1}^{n-1} (1 - t/n) ρ(t)`. -/
noncomputable def twoTau (n : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  1 + 2 * ∑ t ∈ range (n - 1), (1 - ((t : ℝ) + 1) / n) * ρ (t + 1)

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

private theorem sum_corr {n : ℕ} (hn : 0 < n) {ρ : ℕ → ℝ} (hρ : ρ 0 = 1) :
    ∑ i ∈ range n, ∑ j ∈ range n, ρ ((i : ℤ) - j).natAbs = n * twoTau n ρ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_sum_symm (fun i j => ρ ((i : ℤ) - j).natAbs) (fun i j => by
    rw [← Int.natAbs_neg, neg_sub])]
  have h1 : ∀ i t : ℕ, ((i : ℤ) - (i + (t + 1) : ℕ)).natAbs = t + 1 := fun i t => by omega
  simp only [h1, sub_self, Int.natAbs_zero, hρ, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, twoTau, mul_add, mul_one,
    Nat.add_sub_cancel, mul_left_comm, Finset.mul_sum (a := ((m + 1 : ℕ) : ℝ))]
  congr 2
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  rw [Nat.cast_sub (by omega)]
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at this ⊢
  field_simp

namespace StationarySequence

variable {n : ℕ} {x : Fin n → Ω → ℝ} {m v : ℝ} {ρ : ℕ → ℝ}

private theorem sum_cov (h : StationarySequence P x m v ρ) (hn : 0 < n) :
    ∑ i, ∑ j, cov[x i, x j; P] = v * (n * twoTau n ρ) := by
  simp only [h.cov_eq, ← Finset.mul_sum]
  rw [← sum_corr hn h.corr_zero, Finset.sum_range]
  simp only [Finset.sum_range]

private theorem sum_cov_self (h : StationarySequence P x m v ρ) :
    ∑ i, cov[x i, x i; P] = n * v := by
  simp [h.cov_eq, h.corr_zero]

/-- **Variance of the mean of correlated data:** `Var(x̄) = (v / n) 2τ_n`, exactly. -/
theorem variance_sampleMean [IsProbabilityMeasure P] (h : StationarySequence P x m v ρ)
    (hn : 0 < n) : Var[fun ω => sampleMean n fun i => x i ω; P] = v / n * twoTau n ρ := by
  rw [CorrelatedMean.variance_sampleMean h.memLp, h.sum_cov hn]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Expected jackknife for correlated data:**
`E[s² / n] = (v / n) (1 - (2τ_n - 1) / (n - 1))`. -/
theorem integral_jackknifeOfMean [IsProbabilityMeasure P] (h : StationarySequence P x m v ρ)
    (hn : 2 ≤ n) : ∫ ω, jackknifeOfMean n (fun i => x i ω) ∂P =
      v / n * (1 - (twoTau n ρ - 1) / (n - 1)) := by
  rw [CorrelatedMean.integral_jackknifeOfMean hn h.memLp h.mean_eq, h.sum_cov (by omega),
    h.sum_cov_self]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The same statement for the Bessel-corrected sample variance of the library. -/
theorem integral_sampleVariance_div [IsProbabilityMeasure P] (h : StationarySequence P x m v ρ)
    (hn : 2 ≤ n) : ∫ ω, sampleVariance n (fun i => x i ω) / n ∂P =
      v / n * (1 - (twoTau n ρ - 1) / (n - 1)) := by
  rw [← h.integral_jackknifeOfMean hn]
  exact integral_congr_ae (.of_forall fun ω => (jackknife_mean_case n (fun i => x i ω) hn).symm)

/-- **Bias of the jackknife for correlated data:** `-v (2τ_n - 1) / (n - 1)`. -/
theorem integral_jackknifeOfMean_sub_variance [IsProbabilityMeasure P]
    (h : StationarySequence P x m v ρ) (hn : 2 ≤ n) :
    ∫ ω, jackknifeOfMean n (fun i => x i ω) ∂P - Var[fun ω => sampleMean n fun i => x i ω; P] =
      -(v * (twoTau n ρ - 1) / (n - 1)) := by
  rw [h.integral_jackknifeOfMean hn, h.variance_sampleMean (by omega)]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **When the jackknife is right.** For positive variance its expectation is the variance of the
mean if and only if `2τ_n = 1`. -/
theorem integral_jackknifeOfMean_eq_variance_iff [IsProbabilityMeasure P]
    (h : StationarySequence P x m v ρ) (hn : 2 ≤ n) (hv : 0 < v) :
    ∫ ω, jackknifeOfMean n (fun i => x i ω) ∂P = Var[fun ω => sampleMean n fun i => x i ω; P] ↔
      twoTau n ρ = 1 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [← sub_eq_zero, h.integral_jackknifeOfMean_sub_variance hn, neg_eq_zero, div_eq_zero_iff,
    mul_eq_zero, sub_eq_zero]
  simp [hv.ne', hn1]

/-- For positive variance the jackknife is too small on average exactly when `2τ_n > 1`. -/
theorem integral_jackknifeOfMean_lt_variance_iff [IsProbabilityMeasure P]
    (h : StationarySequence P x m v ρ) (hn : 2 ≤ n) (hv : 0 < v) :
    ∫ ω, jackknifeOfMean n (fun i => x i ω) ∂P < Var[fun ω => sampleMean n fun i => x i ω; P] ↔
      1 < twoTau n ρ := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  rw [← sub_neg, h.integral_jackknifeOfMean_sub_variance hn, neg_lt_zero, div_pos_iff_of_pos_right
    hn1, mul_pos_iff_of_pos_left hv, sub_pos]

end StationarySequence

/-! ## 3. Geometric correlations and the autoregressive sequence -/

private theorem geom_weighted (q : ℝ) (n : ℕ) :
    (∑ t ∈ range n, ((n : ℝ) - (t + 1)) * q ^ t) * (1 - q) ^ 2 = n * (1 - q) - (1 - q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hg : (∑ t ∈ range n, q ^ t) * (1 - q) = 1 - q ^ n := geom_sum_mul_neg q n
    have hs : ∑ t ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - (t + 1)) * q ^ t =
        ∑ t ∈ range n, ((n : ℝ) - (t + 1)) * q ^ t + ∑ t ∈ range n, q ^ t := by
      rw [sum_range_succ, ← sum_add_distrib]
      push_cast
      rw [sub_self, zero_mul, add_zero]
      exact sum_congr rfl fun t _ => by ring
    rw [hs, add_mul, ih, sq, ← mul_assoc, hg]
    push_cast
    ring

private theorem geom_weighted' {q : ℝ} (hq : q ≠ 1) {n : ℕ} (hn : 0 < n) :
    ∑ t ∈ range (n - 1), (1 - ((t : ℝ) + 1) / n) * q ^ t =
      (n * (1 - q) - (1 - q ^ n)) / (n * (1 - q) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hq' : 1 - q ≠ 0 := sub_ne_zero.2 hq.symm
  rw [← geom_weighted q n, eq_div_iff (by positivity), ← mul_assoc, Finset.sum_mul]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, Nat.add_sub_cancel]
  push_cast at hn0 ⊢
  rw [sub_self, zero_mul, add_zero]
  refine sum_congr rfl fun t _ => ?_
  field_simp

/-- **Closed form for `ρ(t) = a ^ t`:**
`2τ_n = (1 + a) / (1 - a) - 2 a (1 - a ^ n) / (n (1 - a)²)`. -/
theorem twoTau_geometric {a : ℝ} (ha : a ≠ 1) {n : ℕ} (hn : 0 < n) :
    twoTau n (fun t => a ^ t) =
      (1 + a) / (1 - a) - 2 * a * (1 - a ^ n) / (n * (1 - a) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have ha' : 1 - a ≠ 0 := sub_ne_zero.2 ha.symm
  have h : ∑ t ∈ range (n - 1), (1 - ((t : ℝ) + 1) / n) * a ^ (t + 1) =
      a * ((n * (1 - a) - (1 - a ^ n)) / (n * (1 - a) ^ 2)) := by
    rw [← geom_weighted' ha hn, Finset.mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [twoTau, h]
  field_simp
  ring

/-- For `|a| < 1` the factor `2τ_n` of geometric correlations is strictly positive. -/
theorem twoTau_geometric_pos {a : ℝ} (ha : |a| < 1) {n : ℕ} (hn : 0 < n) :
    0 < twoTau n (fun t => a ^ t) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  rcases le_or_gt 0 a with h0 | h0
  · have : 0 ≤ ∑ t ∈ range (n - 1), (1 - ((t : ℝ) + 1) / n) * a ^ (t + 1) := by
      refine sum_nonneg fun t ht => mul_nonneg ?_ (by positivity)
      have ht := mem_range.1 ht
      rw [sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast (by omega : t + 1 ≤ n)
    unfold twoTau
    linarith
  · rw [twoTau_geometric h2.ne hn]
    have hp : a ^ n ≤ 1 := (le_abs_self _).trans (by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a) ha.le)
    have h3 : 0 < (1 + a) / (1 - a) := div_pos (by linarith) (by linarith)
    have h4 : 2 * a * (1 - a ^ n) / (n * (1 - a) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    linarith

/-- For `|a| < 1`, `2τ_n` tends to `(1 + a) / (1 - a)`. -/
theorem tendsto_twoTau_geometric {a : ℝ} (ha : |a| < 1) :
    Tendsto (fun n : ℕ => twoTau n (fun t => a ^ t)) atTop (𝓝 ((1 + a) / (1 - a))) := by
  have h1 : Tendsto (fun n : ℕ => 2 * a * (1 - a ^ n) / (1 - a) ^ 2) atTop
      (𝓝 (2 * a * (1 - 0) / (1 - a) ^ 2)) :=
    (((tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).const_sub 1).const_mul (2 * a)).div_const _
  have h2 := (h1.div_atTop tendsto_natCast_atTop_atTop).const_sub ((1 + a) / (1 - a))
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [twoTau_geometric (abs_lt.1 ha).2.ne hn, div_div, mul_comm ((1 - a) ^ 2)]

/-- **Asymptotic size of the error.** For a sequence with correlations `a ^ t`, `|a| < 1`, the
ratio of the expected jackknife to the variance of the mean tends to `(1 - a) / (1 + a)`. For
`0 < a` the jackknife is asymptotically too small, by the factor `(1 + a) / (1 - a)`. -/
theorem tendsto_jackknife_ratio_geometric [IsProbabilityMeasure P] {x : ℕ → Ω → ℝ} {m v a : ℝ}
    (h : ∀ n, StationarySequence P (fun i : Fin n => x i) m v (fun t => a ^ t)) (hv : 0 < v)
    (ha : |a| < 1) :
    Tendsto (fun n : ℕ => (∫ ω, jackknifeOfMean n (fun i => x i ω) ∂P) /
      Var[fun ω => sampleMean n fun i => x i ω; P]) atTop (𝓝 ((1 - a) / (1 + a))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have hT := tendsto_twoTau_geometric ha
  have hne : (1 + a) / (1 - a) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have hden : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
  have hlim := (((hT.sub_const 1).div_atTop hden).const_sub 1).div hT hne
  rw [sub_zero, one_div_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [(h n).integral_jackknifeOfMean hn, (h n).variance_sampleMean (by omega),
    mul_div_mul_left _ _ (div_pos hv hn0).ne']
  rfl

/-- First-order autoregressive sequence driven by `ε`, started in its stationary state:
`x 0 = ε 0` and `x (i + 1) = a x i + √(1 - a²) ε (i + 1)`. -/
noncomputable def ar1 (a : ℝ) (ε : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => ε 0
  | i + 1 => a • ar1 a ε i + √(1 - a ^ 2) • ε (i + 1)

/-- **The autoregressive sequence has geometric correlations.** Driven by centred, uncorrelated
noise of unit variance, `ar1 a ε` has mean `0`, variance `1` and correlations `a ^ t`. -/
theorem ar1_stationarySequence [IsProbabilityMeasure P] {a : ℝ} (ha : |a| ≤ 1) {ε : ℕ → Ω → ℝ}
    (hL : ∀ k, MemLp (ε k) 2 P) (h0 : ∀ k, ∫ ω, ε k ω ∂P = 0)
    (hc : ∀ j k, cov[ε j, ε k; P] = if j = k then 1 else 0) (n : ℕ) :
    StationarySequence P (fun i : Fin n => ar1 a ε i) 0 1 (fun t => a ^ t) := by
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [abs_le.1 ha, sq_abs a, abs_nonneg a]
  have hmem : ∀ i, MemLp (ar1 a ε i) 2 P := by
    intro i
    induction i with
    | zero => exact hL 0
    | succ i ih => exact (ih.const_smul a).add ((hL (i + 1)).const_smul _)
  have hmean : ∀ i, ∫ ω, ar1 a ε i ω ∂P = 0 := by
    intro i
    induction i with
    | zero => exact h0 0
    | succ i ih =>
      simp only [ar1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (((hmem i).integrable (by norm_num)).const_mul a)
        (((hL (i + 1)).integrable (by norm_num)).const_mul _), integral_const_mul,
        integral_const_mul, ih, h0]
      simp
  have hstep : ∀ i {Y : Ω → ℝ}, MemLp Y 2 P → cov[ar1 a ε (i + 1), Y; P] =
      a * cov[ar1 a ε i, Y; P] + √(1 - a ^ 2) * cov[ε (i + 1), Y; P] := by
    intro i Y hY
    rw [ar1, covariance_add_left ((hmem i).const_smul a) ((hL (i + 1)).const_smul _) hY,
      covariance_smul_left, covariance_smul_left]
  have hnoise : ∀ i k, i < k → cov[ar1 a ε i, ε k; P] = 0 := by
    intro i
    induction i with
    | zero =>
      intro k hk
      rw [ar1, hc, ite_eq_right (by omega)]
    | succ i ih =>
      intro k hk
      rw [hstep i (hL k), ih k (by omega), hc, ite_eq_right (by omega)]
      simp
  have hvar : ∀ i, cov[ar1 a ε i, ar1 a ε i; P] = 1 := by
    intro i
    induction i with
    | zero => rw [ar1, hc, ite_eq_left rfl]
    | succ i ih =>
      rw [hstep i (hmem (i + 1)), covariance_comm (ar1 a ε i), covariance_comm (ε (i + 1)),
        hstep i (hmem i), hstep i (hL (i + 1)), ih, hnoise i (i + 1) (by omega),
        covariance_comm (ε (i + 1)), hnoise i (i + 1) (by omega), hc, ite_eq_left rfl]
      linear_combination Real.mul_self_sqrt ha2
  have hlag : ∀ i t, cov[ar1 a ε (i + t), ar1 a ε i; P] = a ^ t := by
    intro i t
    induction t with
    | zero => simpa using hvar i
    | succ t ih =>
      rw [← add_assoc, hstep (i + t) (hmem i), ih, covariance_comm (ε (i + t + 1)),
        hnoise i (i + t + 1) (by omega)]
      ring
  refine ⟨fun i => hmem i, fun i => hmean i, fun i j => ?_, pow_zero a⟩
  rw [one_mul]
  rcases le_total i.val j.val with hij | hij
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hij
    rw [covariance_comm, ht, hlag, show ((i.val : ℤ) - (i.val + t : ℕ)).natAbs = t by omega]
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hij
    rw [ht, hlag, show (((j.val + t : ℕ) : ℤ) - j.val).natAbs = t by omega]

/-- **The hypotheses are realised.** For every `|a| ≤ 1` there is a probability space carrying
independent standard Gaussian noise whose autoregressive sequence has mean `0`, variance `1` and
correlations `a ^ t`. For `|a| < 1` this is an instance of every theorem of this module on
`a ^ t`. -/
theorem exists_ar1_stationarySequence {a : ℝ} (ha : |a| ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun ε P ∧ (∀ k, HasLaw (ε k) (gaussianReal 0 1) P) ∧
        ∀ n, StationarySequence P (fun i : Fin n => ar1 a ε i) 0 1 (fun t => a ^ t) := by
  obtain ⟨Ω, mΩ, P, ε, hmeas, hlaw, hind, hP⟩ := exists_iid ℕ (gaussianReal 0 1)
  have hL : ∀ k, MemLp (ε k) 2 P := fun k =>
    ((hlaw k).map_eq ▸ memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num) :
      MemLp id 2 (P.map (ε k))).comp_of_map (hmeas k).aemeasurable
  refine ⟨Ω, mΩ, P, ε, hP, hind, hlaw, ar1_stationarySequence ha hL (fun k => ?_) fun j k => ?_⟩
  · rw [(hlaw k).integral_eq, integral_id_gaussianReal]
  · by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, covariance_self (hmeas j).aemeasurable, (hlaw j).variance_eq,
        variance_id_gaussianReal]
      simp
    · rw [ite_eq_right hjk]
      exact (hind.indepFun hjk).covariance_eq_zero (hL j) (hL k)

/-! ## 4. Blocks -/

/-- Mean of the `k`-th of `K` consecutive blocks of length `B`. -/
noncomputable def blockMean (K B : ℕ) (x : Fin (K * B) → ℝ) (k : Fin K) : ℝ :=
  sampleMean B fun j => x (finProdFinEquiv (k, j))

/-- The mean of the block means is the mean of all the data. -/
theorem sampleMean_blockMean (K B : ℕ) (x : Fin (K * B) → ℝ) :
    sampleMean K (blockMean K B x) = sampleMean (K * B) x := by
  simp only [blockMean, sampleMean]
  rw [← Finset.sum_div, div_div, ← Equiv.sum_comp finProdFinEquiv x, Fintype.sum_prod_type,
    Nat.cast_mul, mul_comm (B : ℝ)]

/-- Correlation function of the means of blocks of length `B`. -/
noncomputable def blockCorr (B : ℕ) (ρ : ℕ → ℝ) (s : ℕ) : ℝ :=
  (∑ j ∈ range B, ∑ l ∈ range B, ρ ((s : ℤ) * B + j - l).natAbs) / (B * twoTau B ρ)

/-- **Block means are a sequence of the same kind,** with variance `(v / B) 2τ_B` and correlation
function `blockCorr B ρ`. The hypothesis `2τ_B ≠ 0` excludes block means of zero variance. -/
theorem StationarySequence.blockMean [IsProbabilityMeasure P] {K B : ℕ}
    {x : Fin (K * B) → Ω → ℝ} {m v : ℝ} {ρ : ℕ → ℝ} (h : StationarySequence P x m v ρ)
    (hB : 0 < B) (hT : twoTau B ρ ≠ 0) :
    StationarySequence P (fun k ω => blockMean K B (fun i => x i ω) k) m
      (v / B * twoTau B ρ) (blockCorr B ρ) := by
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hfun : ∀ k : Fin K, (fun ω => CorrelatedMean.blockMean K B (fun i => x i ω) k) =
      fun ω => (B : ℝ)⁻¹ * (∑ j, x (finProdFinEquiv (k, j))) ω := by
    intro k
    funext ω
    simp only [CorrelatedMean.blockMean, sampleMean, div_eq_inv_mul, Finset.sum_apply]
  refine ⟨fun k => memLp_sampleMean fun j => h.memLp _, fun k => ?_, fun k l => ?_, ?_⟩
  · simp only [CorrelatedMean.blockMean, sampleMean]
    rw [integral_div, integral_finsetSum _ fun j _ => (h.memLp _).integrable (by norm_num)]
    simp only [h.mean_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [hfun k, hfun l, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sum_sum (fun _ => h.memLp _) fun _ => h.memLp _]
    have hsum : ∑ i : Fin B, ∑ j : Fin B,
        cov[x (finProdFinEquiv (k, i)), x (finProdFinEquiv (l, j)); P] =
        v * ∑ i ∈ range B, ∑ j ∈ range B,
          ρ ((((k.val : ℤ) - l.val).natAbs : ℤ) * B + i - j).natAbs := by
      simp only [h.cov_eq, ← Finset.mul_sum, finProdFinEquiv_apply_val]
      congr 1
      rcases le_total l.val k.val with hkl | hkl
      · rw [Finset.sum_range]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_range]
        refine sum_congr rfl fun j _ => ?_
        rw [Int.natAbs_of_nonneg (by omega)]
        congr 2
        push_cast
        ring
      · rw [Finset.sum_comm, Finset.sum_range]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_range]
        refine sum_congr rfl fun j _ => ?_
        rw [← Int.natAbs_neg ((k.val : ℤ) - l.val), Int.natAbs_of_nonneg (by omega),
          ← Int.natAbs_neg]
        congr 2
        push_cast
        ring
    rw [hsum, blockCorr]
    field_simp
  · rw [blockCorr]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [sum_corr hB h.corr_zero, div_self (mul_ne_zero hB0 hT)]

/-- **Bias of the jackknife over `K` blocks of length `B`,** as an estimate of the variance of the
mean of all the data: `-(v / B) 2τ_B (2τ_K(blocks) - 1) / (K - 1)`. If `2τ_B = 0`, every block
mean has variance zero and both sides vanish. -/
theorem StationarySequence.integral_blockJackknife_sub_variance [IsProbabilityMeasure P]
    {K B : ℕ} {x : Fin (K * B) → Ω → ℝ} {m v : ℝ} {ρ : ℕ → ℝ}
    (h : StationarySequence P x m v ρ) (hK : 2 ≤ K) (hB : 0 < B) :
    ∫ ω, jackknifeOfMean K (CorrelatedMean.blockMean K B fun i => x i ω) ∂P -
        Var[fun ω => sampleMean (K * B) fun i => x i ω; P] =
      -(v / B * twoTau B ρ * (twoTau K (blockCorr B ρ) - 1) / (K - 1)) := by
  rcases eq_or_ne (twoTau B ρ) 0 with hT | hT
  · have hB0 : (B : ℝ) ≠ 0 := by positivity
    have hblock : ∀ k : Fin K,
        StationarySequence P (fun j : Fin B => x (finProdFinEquiv (k, j))) m v ρ := by
      refine fun k => ⟨fun j => h.memLp _, fun j => h.mean_eq _, fun i j => ?_, h.corr_zero⟩
      have hij : (((finProdFinEquiv (k, i)).val : ℤ) - (finProdFinEquiv (k, j)).val) =
          (i.val : ℤ) - j.val := by
        simp only [finProdFinEquiv_apply_val]
        push_cast
        ring
      rw [h.cov_eq, hij]
    have hmem : ∀ k : Fin K,
        MemLp (fun ω => CorrelatedMean.blockMean K B (fun i => x i ω) k) 2 P :=
      fun k => memLp_sampleMean (hblock k).memLp
    have hmean : ∀ k : Fin K,
        ∫ ω, CorrelatedMean.blockMean K B (fun i => x i ω) k ∂P = m := by
      intro k
      simp only [CorrelatedMean.blockMean, sampleMean]
      rw [integral_div, integral_finsetSum _ fun j _ => (h.memLp _).integrable (by norm_num)]
      simp only [h.mean_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hvar : ∀ k : Fin K,
        Var[fun ω => CorrelatedMean.blockMean K B (fun i => x i ω) k; P] = 0 := by
      intro k
      have hk := (hblock k).variance_sampleMean hB
      rw [hT, mul_zero] at hk
      exact hk
    have hcov : ∀ k l : Fin K, cov[fun ω => CorrelatedMean.blockMean K B (fun i => x i ω) k,
        fun ω => CorrelatedMean.blockMean K B (fun i => x i ω) l; P] = 0 := by
      intro k l
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_eq_integral_of_variance_eq_zero (hmem k) (hvar k)] with ω hω
      exact mul_eq_zero_of_left (sub_eq_zero.mpr hω) _
    have key := CorrelatedMean.integral_jackknifeOfMean_sub_variance hK hmem hmean
    simp only [hcov, sum_const_zero, sub_zero, zero_div, neg_zero] at key
    simp only [hT, mul_zero, zero_mul, zero_div, neg_zero, ← sampleMean_blockMean]
    exact key
  · rw [← (h.blockMean hB hT).integral_jackknifeOfMean_sub_variance hK]
    simp only [← sampleMean_blockMean]

private theorem blockCorr_geometric (a : ℝ) {B : ℕ} (s : ℕ) :
    blockCorr B (fun t => a ^ t) (s + 1) = a * (∑ j ∈ range B, a ^ j) ^ 2 /
      (B * twoTau B fun t => a ^ t) * (a ^ B) ^ s := by
  have h : ∑ j ∈ range B, ∑ l ∈ range B, a ^ (((s + 1 : ℕ) : ℤ) * B + j - l).natAbs =
      a * (a ^ B) ^ s * (∑ j ∈ range B, a ^ j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_range_reflect (fun l => a ^ j * a ^ l), Finset.mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hl := mem_range.1 hl
    have he : (((s + 1 : ℕ) : ℤ) * B + j - l).natAbs = 1 + B * s + (j + (B - 1 - l)) := by
      have h1 : ((s + 1 : ℕ) : ℤ) * B + j - l = ((1 + B * s + (j + (B - 1 - l)) : ℕ) : ℤ) := by
        have h2 : ((B - 1 - l : ℕ) : ℤ) = B - 1 - l := by omega
        push_cast [h2]
        ring
      rw [h1, Int.natAbs_natCast]
    rw [he, pow_add, pow_add, pow_add, pow_mul, pow_one]
  rw [blockCorr, h]
  ring

/-- **Relative bias of the jackknife over blocks, geometric correlations.** For `K` blocks of
length `B` and `ρ(t) = a ^ t`, `|a| < 1`, the expected jackknife over blocks differs from the
variance of the mean by the relative amount
`-2 a (K (1 - a ^ B) - (1 - a ^ (K B))) / ((1 - a)² B (K - 1) 2τ_{KB})`. -/
theorem blockJackknife_relative_bias_geometric [IsProbabilityMeasure P] {K B : ℕ}
    {x : Fin (K * B) → Ω → ℝ} {m v a : ℝ} (h : StationarySequence P x m v fun t => a ^ t)
    (hK : 2 ≤ K) (hB : 0 < B) (hv : 0 < v) (ha : |a| < 1) :
    (∫ ω, jackknifeOfMean K (blockMean K B fun i => x i ω) ∂P -
        Var[fun ω => sampleMean (K * B) fun i => x i ω; P]) /
        Var[fun ω => sampleMean (K * B) fun i => x i ω; P] =
      -(2 * a * (K * (1 - a ^ B) - (1 - a ^ (K * B)))) /
        ((1 - a) ^ 2 * B * (K - 1) * twoTau (K * B) fun t => a ^ t) := by
  have hT := twoTau_geometric_pos ha hB
  have hKB : 0 < K * B := Nat.mul_pos (by omega) hB
  have hT' := twoTau_geometric_pos ha hKB
  rw [h.integral_blockJackknife_sub_variance hK hB, h.variance_sampleMean hKB]
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have ha1 : 1 - a ≠ 0 := by linarith [(abs_lt.1 ha).2]
  have hq : a ^ B ≠ 1 := by
    have : |a ^ B| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg a) ha hB.ne'
    exact (abs_lt.1 this).2.ne
  have hq' : 1 - a ^ B ≠ 0 := sub_ne_zero.2 hq.symm
  have hg : ∑ j ∈ range B, a ^ j = (1 - a ^ B) / (1 - a) := by
    rw [eq_div_iff ha1]
    exact geom_sum_mul_neg a B
  have hmain : twoTau K (blockCorr B fun t => a ^ t) - 1 =
      2 * a * (K * (1 - a ^ B) - (1 - a ^ (K * B))) /
        (K * (1 - a) ^ 2 * B * twoTau B fun t => a ^ t) := by
    have hs : ∑ t ∈ range (K - 1), (1 - ((t : ℝ) + 1) / K) *
        blockCorr B (fun t => a ^ t) (t + 1) = a * (∑ j ∈ range B, a ^ j) ^ 2 /
          (B * twoTau B fun t => a ^ t) *
            ∑ t ∈ range (K - 1), (1 - ((t : ℝ) + 1) / K) * (a ^ B) ^ t := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [blockCorr_geometric]
      ring
    rw [twoTau, hs, geom_weighted' hq (by omega), hg, ← pow_mul, mul_comm B K, add_sub_cancel_left]
    have := hT.ne'
    field_simp
  rw [hmain]
  have h3 := hT.ne'
  have h4 := hT'.ne'
  have h5 := hv.ne'
  push_cast
  field_simp

/-- **Rate at which blocking removes the bias.** For a fixed number `K ≥ 2` of blocks, `B` times
the relative bias tends to `-2 a / (1 - a²)`, whatever `K`. -/
theorem tendsto_mul_blockJackknife_relative_bias [IsProbabilityMeasure P] {x : ℕ → Ω → ℝ}
    {m v a : ℝ} (h : ∀ n, StationarySequence P (fun i : Fin n => x i) m v fun t => a ^ t)
    (hv : 0 < v) (ha : |a| < 1) {K : ℕ} (hK : 2 ≤ K) :
    Tendsto (fun B : ℕ => (B : ℝ) *
      ((∫ ω, jackknifeOfMean K (blockMean K B fun i => x i ω) ∂P -
        Var[fun ω => sampleMean (K * B) fun i => x i ω; P]) /
        Var[fun ω => sampleMean (K * B) fun i => x i ω; P])) atTop
      (𝓝 (-(2 * a) / (1 - a ^ 2))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have ha1 : 1 - a ≠ 0 := by linarith
  have ha2 : 1 + a ≠ 0 := by linarith
  have hKB : Tendsto (fun B : ℕ => K * B) atTop atTop :=
    tendsto_id.const_mul_atTop' (by omega)
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha
  have hnum : Tendsto (fun B : ℕ => -(2 * a * (K * (1 - a ^ B) - (1 - a ^ (K * B))))) atTop
      (𝓝 (-(2 * a * (K * (1 - 0) - (1 - 0))))) :=
    ((((hp.const_sub 1).const_mul (K : ℝ)).sub ((hp.comp hKB).const_sub 1)).const_mul
      (2 * a)).neg
  have hden : Tendsto (fun B : ℕ => (1 - a) ^ 2 * (K - 1) * twoTau (K * B) fun t => a ^ t) atTop
      (𝓝 ((1 - a) ^ 2 * (K - 1) * ((1 + a) / (1 - a)))) :=
    ((tendsto_twoTau_geometric ha).comp hKB).const_mul _
  have hlim := hnum.div hden (by positivity)
  have hval : -(2 * a * (K * (1 - 0) - (1 - 0))) /
      ((1 - a) ^ 2 * (K - 1) * ((1 + a) / (1 - a))) = -(2 * a) / (1 - a ^ 2) := by
    rw [show 1 - a ^ 2 = (1 - a) * (1 + a) by ring]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B hB
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hT := (twoTau_geometric_pos ha (Nat.mul_pos (by omega : 0 < K) hB)).ne'
  rw [blockJackknife_relative_bias_geometric (h (K * B)) hK hB hv ha]
  simp only [Pi.div_apply]
  field_simp

/-- **Long blocks remove the bias.** For a fixed number `K ≥ 2` of blocks the relative bias of the
jackknife over blocks tends to zero as the block length grows. -/
theorem tendsto_blockJackknife_relative_bias [IsProbabilityMeasure P] {x : ℕ → Ω → ℝ}
    {m v a : ℝ} (h : ∀ n, StationarySequence P (fun i : Fin n => x i) m v fun t => a ^ t)
    (hv : 0 < v) (ha : |a| < 1) {K : ℕ} (hK : 2 ≤ K) :
    Tendsto (fun B : ℕ => (∫ ω, jackknifeOfMean K (blockMean K B fun i => x i ω) ∂P -
        Var[fun ω => sampleMean (K * B) fun i => x i ω; P]) /
        Var[fun ω => sampleMean (K * B) fun i => x i ω; P]) atTop (𝓝 0) := by
  refine ((tendsto_mul_blockJackknife_relative_bias h hv ha hK).div_atTop
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B hB
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hB0]

end SKEFTHawking.CorrelatedMean
