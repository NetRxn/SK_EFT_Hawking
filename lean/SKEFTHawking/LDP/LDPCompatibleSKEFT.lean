import SKEFTHawking.LDP.Varadhan
import SKEFTHawking.LDP.Contraction
import SKEFTHawking.LDP.Sanov
import SKEFTHawking.LDP.FluctuationSymmetry

/-!
# The class `LDPCompatibleSKEFT`

`LDPCompatibleSKEFT β I` says that `I`, normalized by `I 0 = 0`, is up to an additive constant the
rate function of probability measures that satisfy the detailed fluctuation relation at `β`: there
are a constant `c` and measures `μ n` with a large deviation principle `HasLDP` at speed `n` whose
rate is `I + c ≥ 0`, and this rate is good (`IsFluctuationFamily`).

The constant is needed. A rate function is nonnegative and vanishes at the typical value, which for
work is not `0`, so for `β ≠ 0` a differentiable `I` with `I 0 = 0` and the symmetry
`I(w) - I(-w) = -β w` is not itself a rate function (`IsLDPRateFunction.not_exists_rate_eq`).

Consequences for members:

* `LDPCompatibleSKEFT.ldpRateFn`: the work-form symmetry `I(w) - I(-w) = -β w`, proved from the
  fluctuation relation on the measures;
* `IsFluctuationFamily.contraction`, `IsFluctuationFamily.varadhan`: the contraction principle along
  every continuous map, and the upper bound of Varadhan's lemma for every continuous function
  bounded above.

Sanov's theorem is about measures on a finite alphabet. It has no counterpart for a function of a
real variable, and the class has no field for it: see `SKEFTHawking.LDP.Sanov`.

The instance is `linearResponseRateFunctionCentered β σ²` for `σ² > 0`, with the means of
independent Gaussian works of mean `β σ² / 2` and variance `σ²`. For `σ² < 0` this function is not a
member (`ldpCompatibleSKEFT_centered_iff`).

## Sources

* G. E. Crooks, Phys. Rev. E 60, 2721 (1999); J. L. Lebowitz and H. Spohn, J. Stat. Phys. 95, 333
  (1999).
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer 1998.

The citations are from memory.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SKEFTHawking.LDP

open SKEFTHawking.CrooksAnalogHawking

/-- The centered linear-response Gaussian function is continuous. -/
theorem linearResponseRateFunctionCentered_continuous
    (β σ_sq : ℝ) : Continuous (linearResponseRateFunctionCentered β σ_sq) := by
  unfold linearResponseRateFunctionCentered linearResponseRateFunction
  fun_prop

/-- The probability measures `μ n` satisfy the detailed fluctuation relation at `β` and speed `n`,
for large `n`, and the large deviation principle at speed `n` with the good rate `I + c`. -/
structure IsFluctuationFamily (β : ℝ) (I : ℝ → ℝ) (c : ℝ) (μ : ℕ → Measure ℝ) : Prop where
  isProbabilityMeasure : ∀ n, IsProbabilityMeasure (μ n)
  detailedFluctuation : ∀ᶠ n : ℕ in atTop, DetailedFluctuation β (n : ℝ≥0)⁻¹ (μ n)
  nonneg : ∀ w, 0 ≤ I w + c
  hasLDP : HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) μ fun w => ENNReal.ofReal (I w + c)
  isGoodRate : IsGoodRate fun w => ENNReal.ofReal (I w + c)

/-- `I` vanishes at `0` and is, up to an additive constant, the good rate function of probability
measures on `ℝ` that satisfy the detailed fluctuation relation at `β`. Here `I` is real-valued, so
families whose rate is infinite somewhere, such as bounded works, are not covered. -/
class LDPCompatibleSKEFT (β : ℝ) (I : ℝ → ℝ) : Prop where
  zero_at_zero : I 0 = 0
  exists_family : ∃ (c : ℝ) (μ : ℕ → Measure ℝ), IsFluctuationFamily β I c μ

section consequences
variable {β c : ℝ} {I : ℝ → ℝ} {μ : ℕ → Measure ℝ}

/-- **Members have the work-form symmetry** `I(w) - I(-w) = -β w`. It is not assumed: it follows
from the fluctuation relation on the measures by `HasLDP.gallavottiCohen`. -/
theorem LDPCompatibleSKEFT.ldpRateFn (h : LDPCompatibleSKEFT β I) : IsLDPRateFunction β I where
  zero_at_zero := h.zero_at_zero
  wForm_gc w := by
    obtain ⟨c, μ, hμ⟩ := h.exists_family
    have h1 := HasLDP.wFormGallavottiCohen hμ.nonneg hμ.hasLDP hμ.detailedFluctuation w
    linarith

/-- The contraction principle for the measures of a member, along every continuous map. -/
theorem IsFluctuationFamily.contraction (h : IsFluctuationFamily β I c μ) {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → Y}
    (hf : Continuous f) :
    IsContractionPrinciple atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) μ
      (fun w => ENNReal.ofReal (I w + c)) f :=
  wave_3b_ldp_alpha_3_contraction_closure h.hasLDP h.isGoodRate hf

/-- The upper bound of Varadhan's lemma for the measures of a member, for every continuous function
bounded above. -/
theorem IsFluctuationFamily.varadhan (h : IsFluctuationFamily β I c μ) {F : ℝ → ℝ}
    (hF : Continuous F) (hb : BddAbove (range F)) :
    IsVaradhanUpperBound atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) μ
      (fun w => ENNReal.ofReal (I w + c)) F :=
  wave_3b_ldp_beta_2_varadhan_closure h.hasLDP tendsto_inv_atTop_nhds_zero_nat hF hb

end consequences

/-- The means of independent Gaussian works of mean `β v / 2` and variance `v > 0` form a family for
the centered linear-response function, and the constant is the value `I(0)` of the uncentered
one. -/
theorem exists_isFluctuationFamily_centered (β : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ μ : ℕ → Measure ℝ, IsFluctuationFamily β (linearResponseRateFunctionCentered β v)
      (linearResponseRateFunction β v 0) μ := by
  obtain ⟨Ω, mΩ, P, W, hind, -, hW⟩ := exists_linearResponse_works β v
  have hP := hind.isProbabilityMeasure
  have e (w : ℝ) : linearResponseRateFunctionCentered β v w + linearResponseRateFunction β v 0 =
      linearResponseRateFunction β v w := by
    simp [linearResponseRateFunctionCentered]
  refine ⟨fun n => P.map fun ω => (∑ i ∈ Finset.range n, W i ω) / n, fun n => inferInstance, ?_,
    fun w => ?_, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact detailedFluctuation_mean hv hind hW hn
  · rw [e, linearResponseRateFunction]
    positivity
  · simp only [e]
    exact hasLDP_linearResponse hv hind hW
  · simp only [e]
    have hexp (t : ℝ) : Integrable (fun ω => Real.exp (t * W 0 ω)) P := by
      have h1 := integrable_exp_mul_gaussianReal (μ := β * v / 2) (v := v) t
      rw [← (hW 0).map_eq] at h1
      exact h1.comp_aemeasurable (hW 0).aemeasurable
    have h2 := isGoodRate_cramerRate (X := W 0) (μ := P) (by simpa using hexp 1)
      (by simpa using hexp (-1))
    simp only [cramerRate_gaussian hv (hW 0)] at h2
    exact h2

/-- **The centered linear-response Gaussian function is a member** for every `β` and every positive
variance. -/
instance linearResponseRateFunctionCentered_isLDPCompatibleSKEFT
    (β σ_sq : ℝ) [hσ : Fact (0 < σ_sq)] :
    LDPCompatibleSKEFT β (linearResponseRateFunctionCentered β σ_sq) where
  zero_at_zero := linearResponseRateFunctionCentered_zero β σ_sq
  exists_family := by
    have h := exists_isFluctuationFamily_centered β (v := ⟨σ_sq, hσ.out.le⟩)
      fun h => hσ.out.ne' (congr_arg NNReal.toReal h)
    exact ⟨_, h⟩

/-- The same membership as a theorem. -/
theorem wave_3b_ldp_overall_closure (β σ_sq : ℝ) [Fact (0 < σ_sq)] :
    LDPCompatibleSKEFT β (linearResponseRateFunctionCentered β σ_sq) :=
  inferInstance

/-- **Positivity of the variance is necessary.** For `σ² < 0` the function has the symmetry and
vanishes at `0`, but it is unbounded below, so no constant makes it a rate function. -/
theorem ldpCompatibleSKEFT_centered_iff (β : ℝ) {σ_sq : ℝ} (hσ : σ_sq ≠ 0) :
    LDPCompatibleSKEFT β (linearResponseRateFunctionCentered β σ_sq) ↔ 0 < σ_sq := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    have hneg : σ_sq < 0 := lt_of_le_of_ne (not_lt.1 hc) hσ
    obtain ⟨c, μ, hμ⟩ := h.exists_family
    set K := -(2 * σ_sq) * (c - linearResponseRateFunction β σ_sq 0) with hK
    have h1 := hμ.nonneg (β * σ_sq / 2 + (K + 1))
    have h2 : linearResponseRateFunction β σ_sq (β * σ_sq / 2 + (K + 1)) =
        (K + 1) ^ 2 / (2 * σ_sq) := by
      rw [linearResponseRateFunction]; congr 1; ring
    rw [linearResponseRateFunctionCentered, h2] at h1
    have h3 := mul_le_mul_of_nonpos_left h1 (show 2 * σ_sq ≤ 0 by linarith)
    have h4 : 2 * σ_sq * ((K + 1) ^ 2 / (2 * σ_sq)) = (K + 1) ^ 2 := by field_simp
    nlinarith [sq_nonneg (K + 1 / 2)]
  · have : Fact (0 < σ_sq) := ⟨h⟩
    infer_instance

end SKEFTHawking.LDP
