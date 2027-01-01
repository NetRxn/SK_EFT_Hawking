import SKEFTHawking.VerifiedJackknife
import Mathlib

/-!
# Sample variance, autocovariance bound and effective sample size

## Overview

Extends VerifiedJackknife with:
1. Bessel-corrected sample variance s², non-negative for n ≥ 2
2. Cauchy-Schwarz bound C(t)² ≤ C(0)² for the autocovariance
3. Jackknife mean-case reduction: σ²_JK = s²/n when f = x̄
4. Normalised autocorrelation ρ(t) = C(t)/C(0), with ρ(t) ≤ 1 when C(t) ≥ 0
5. Effective sample size N_eff ≤ N when C(t) ≥ 0 at the lags 1 to W

All results are pure finite arithmetic — no probability theory.

## References

- Efron, "The Jackknife, the Bootstrap" (SIAM, 1982)
- Wolff, Comput. Phys. Commun. 156, 143 (2004)
- Deep research: Deferred-Background/Formalizing jackknife and autocorrelation in Lean 4.md
-/

open Finset BigOperators

namespace SKEFTHawking.VerifiedStatistics

/-! ## 1. Sample variance (Bessel-corrected) -/

/-- Bessel-corrected sample variance: s² = [1/(n-1)] Σ(x_i - x̄)². -/
noncomputable def sampleVariance (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  let xbar := sampleMean n x
  (∑ i : Fin n, (x i - xbar) ^ 2) / (n - 1 : ℝ)

/-- Sample variance is non-negative for n ≥ 2.

PROVIDED SOLUTION
Sum of squares ≥ 0 by Finset.sum_nonneg + sq_nonneg.
Denominator n-1 > 0 for n ≥ 2. Use div_nonneg.
-/
theorem sampleVariance_nonneg (n : ℕ) (x : Fin n → ℝ) (hn : n ≥ 2) :
    sampleVariance n x ≥ 0 := by
  unfold sampleVariance
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-! ## 2. Cauchy-Schwarz bound for autocovariance -/

/-
**|C(t)| ≤ C(0)** — the autocovariance at any lag is bounded by the variance.

This is the discrete Cauchy-Schwarz inequality applied to the vectors
a_i = (x_i - x̄) and b_i = (x_{i+t} - x̄).

For the unnormalized autocovariance (as defined in VerifiedJackknife),
the bound uses the fact that partial sums of squares are bounded by full sums.
-/
theorem autocovariance_bounded (n : ℕ) (x : Fin n → ℝ) (t : ℕ)
    (ht : t < n) (hn : n ≥ 1) :
    (autocovariance n x t ht) ^ 2 ≤
    (autocovariance n x 0 (by omega)) * (autocovariance n x 0 (by omega)) := by
  unfold autocovariance;
  simp +zetaDelta at *;
  -- Apply the Cauchy-Schwarz inequality to the sums.
  have h_cauchy_schwarz : ∀ (u v : Fin (n - t) → ℝ), (∑ i, u i * v i)^2 ≤ (∑ i, u i^2) * (∑ i, v i^2) :=
    fun u v => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  refine le_trans ( h_cauchy_schwarz _ _ ) ?_;
  gcongr;
  · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _;
  · refine' le_trans _ ( Finset.sum_le_sum_of_subset_of_nonneg _ _ );
    rotate_left;
    exact Finset.univ.image fun i : Fin ( n - t ) => ⟨ i, by omega ⟩;
    · exact Finset.subset_univ _;
    · exact fun _ _ _ => mul_self_nonneg _;
    · rw [ Finset.sum_image ] <;> norm_num [ ← sq ];
      exact fun i j h => by simpa [ Fin.ext_iff ] using h;
  · simp +decide only [← sq];
    have h_subset : Finset.image (fun i : Fin (n - t) => ⟨i.val + t, by omega⟩ : Fin (n - t) → Fin n) Finset.univ ⊆ Finset.univ := by
      exact Finset.subset_univ _;
    have h_sum_le : ∑ i ∈ Finset.image (fun i : Fin (n - t) => ⟨i.val + t, by omega⟩ : Fin (n - t) → Fin n) Finset.univ, (x i - sampleMean n x) ^ 2 ≤ ∑ i ∈ Finset.univ, (x i - sampleMean n x) ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg h_subset fun _ _ _ => sq_nonneg _;
    rwa [ Finset.sum_image <| by intros i hi j hj hij; simpa [ Fin.ext_iff ] using hij ] at h_sum_le

/-! ## 3. Jackknife mean-case reduction -/

/--
**When f = sample mean, jackknife variance = s²/n.**

This is an algebraic identity, valid for any data. It says nothing about the error of the mean by
itself: s²/n has the variance of the mean as its expectation for uncorrelated samples of a common
mean and variance, but not for correlated samples in general. The bias for arbitrary covariances is
`CorrelatedMean.integral_jackknifeOfMean_sub_variance`. For covariances depending on the separation
only, `CorrelatedMean.StationarySequence.integral_jackknifeOfMean_eq_variance_iff` says when it
vanishes.

The delete-one mean x̄_{-i} = (n·x̄ - x_i)/(n-1).
So x̄_{-i} - x̄_JK = (x̄ - x_i)/(n-1).
Substituting: σ²_JK = [(n-1)/n] · Σ [(x̄-x_i)/(n-1)]²
             = [(n-1)/n] · [1/(n-1)²] · Σ(x_i-x̄)²
             = [1/(n(n-1))] · Σ(x_i-x̄)²
             = s²/n  (since s² = Σ(x_i-x̄)²/(n-1)).
-/
theorem jackknife_mean_case (n : ℕ) (x : Fin n → ℝ) (hn : n ≥ 2) :
    let θ : Fin n → ℝ := fun i =>
      (∑ j : Fin n, if j = i then 0 else x j) / (n - 1 : ℝ)
    jackknifeVariance n θ = sampleVariance n x / n := by
  unfold jackknifeVariance sampleVariance;
  unfold jackknifeMeanStat sampleMean;
  norm_num [ Finset.sum_ite, Finset.filter_ne' ];
  norm_num [ ← Finset.sum_div _ _ _ ];
  rcases n with ( _ | _ | n ) <;> norm_num at *;
  field_simp;
  rw [ ← Finset.sum_div _ _ _, ← Finset.sum_div _ _ _ ];
  rw [ mul_div, mul_div_mul_left _ _ ( by positivity ) ] ; congr ; ext ; ring

/-! ## 4. Normalised autocorrelation -/

/-- Normalized autocorrelation ρ(t) = C(t)/C(0).
    Defined only when C(0) > 0 (non-constant data). -/
noncomputable def normalizedAutocorr (n : ℕ) (x : Fin n → ℝ)
    (t : ℕ) (ht : t < n) : ℝ :=
  autocovariance n x t ht / autocovariance n x 0 (by omega)

/-- If C(0) > 0 and C(t) ≥ 0 at the lag t, then ρ(t) ≤ 1. -/
theorem normalizedAutocorr_le_one (n : ℕ) (x : Fin n → ℝ) (t : ℕ) (ht : t < n)
    (hC0 : autocovariance n x 0 (by omega) > 0)
    (hCt : autocovariance n x t ht ≥ 0) :
    normalizedAutocorr n x t ht ≤ 1 := by
  exact div_le_one_of_le₀ ( by have := autocovariance_bounded n x t ht ( by linarith ) ; nlinarith ) hC0.le

/-! ## 5. Effective sample size bounds -/

/--
**Effective sample size N_eff ≤ N.**

Since τ_int ≥ 1/2 (for non-negatively correlated data),
N_eff = N/(2τ_int) ≤ N/(2·1/2) = N.

The sign hypothesis is on the lags 1, ..., W only. For non-constant data it fails at some lag up to
n - 1 (`AutocorrelationWindow.exists_autocovariance_neg`), so it restricts the window.
-/
theorem effectiveSampleSize_le_n (n : ℕ) (x : Fin n → ℝ)
    (W : ℕ) (hW : W + 1 < n)
    (hpos : ∀ t : Fin W, autocovariance n x (t.val + 1) (by omega) ≥ 0)
    (hC0 : autocovariance n x 0 (by omega) > 0) :
    effectiveSampleSize n x W hW ≤ n := by
  refine' div_le_self ( by positivity ) _;
  linarith [ intAutocorrTime_ge_half n x W hW hpos hC0 ]

/-! ## 6. Module summary -/

/-! ## Module summary

VerifiedStatistics module: extending jackknife and autocorrelation.
  - sampleVariance: Bessel-corrected, NON-NEGATIVITY PROVED
  - autocovariance_bounded: |C(t)| ≤ C(0) (Cauchy-Schwarz), PROVED
  - jackknife_mean_case: σ²_JK = s²/n (algebraic identity), PROVED
  - normalizedAutocorr: ρ(t) = C(t)/C(0), ρ ≤ 1 PROVED
  - effectiveSampleSize_le_n: N_eff ≤ N for non-negative lag sums in the window, PROVED
  - Zero project axioms. Pure finite arithmetic.
-/
end SKEFTHawking.VerifiedStatistics
