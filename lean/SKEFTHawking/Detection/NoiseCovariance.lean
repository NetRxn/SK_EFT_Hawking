import SKEFTHawking.Detection.NEPAlgebra
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# When noise variances add

`IsUncorrelatedAt` assumes that the variance of a total output is the sum of the variances of its
sources. Here the sources are random variables, and that additivity is derived.

* `variance_sum_eq_add_offDiag`: the variance of a sum is the sum of variances plus the covariances of
  distinct pairs.
* `isUncorrelatedAt_variance_iff`: variances add for every filter exactly when the covariances of
  distinct pairs sum to zero for every filter.
* `isUncorrelatedAt_of_covariance_eq_zero`: pairwise zero covariance is enough.
-/

namespace SKEFTHawking.Detection

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq ι]

/-- The variance of a sum is the sum of variances plus the covariances of distinct pairs. This is Mathlib's
`variance_sum'` with the diagonal split off. -/
theorem variance_sum_eq_add_offDiag [IsFiniteMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    Var[∑ i ∈ s, X i; μ] =
      ∑ i ∈ s, Var[X i; μ] + ∑ p ∈ s.offDiag, cov[X p.1, X p.2; μ] := by
  rw [variance_sum' hX, ← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag s), Finset.sum_diag]
  congr 1
  exact Finset.sum_congr rfl fun i hi =>
    covariance_self (hX i hi).aestronglyMeasurable.aemeasurable

/-- Variances add for every filter exactly when the covariances of distinct pairs sum to zero. `X i h` is
the output of source `i` after the filter `h`. Pairwise correlated sources can satisfy this, for example
`Z`, `Z` and `-Z/2`. -/
theorem isUncorrelatedAt_variance_iff [IsFiniteMeasure μ] {s : Finset ι}
    {X : ι → (ℝ → ℝ) → Ω → ℝ} (hX : ∀ h, ∀ i ∈ s, MemLp (X i h) 2 μ) :
    IsUncorrelatedAt s (fun h => Var[∑ i ∈ s, X i h; μ]) (fun i h => Var[X i h; μ]) ↔
      ∀ h, ∑ p ∈ s.offDiag, cov[X p.1 h, X p.2 h; μ] = 0 := by
  refine forall_congr' fun h => ?_
  beta_reduce
  rw [variance_sum_eq_add_offDiag (hX h)]
  exact add_eq_left

/-- Sources with pairwise zero covariance add in quadrature. -/
theorem isUncorrelatedAt_of_covariance_eq_zero [IsFiniteMeasure μ] {s : Finset ι}
    {X : ι → (ℝ → ℝ) → Ω → ℝ} (hX : ∀ h, ∀ i ∈ s, MemLp (X i h) 2 μ)
    (hcov : ∀ h, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[X i h, X j h; μ] = 0) :
    IsUncorrelatedAt s (fun h => Var[∑ i ∈ s, X i h; μ]) (fun i h => Var[X i h; μ]) :=
  (isUncorrelatedAt_variance_iff hX).2 fun h => Finset.sum_eq_zero fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
    exact hcov h _ h1 _ h2 h3

end SKEFTHawking.Detection
