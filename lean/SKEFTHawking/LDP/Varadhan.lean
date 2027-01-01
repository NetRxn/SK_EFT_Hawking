import SKEFTHawking.LDP.VaradhanLemma
import SKEFTHawking.LDP.CramerLowerBound

/-!
# Varadhan's lemma: the upper bound as a predicate, and the fair coin

`IsVaradhanUpperBound l ε μ I F` is the upper bound of Varadhan's lemma,

    limsup ε i * log ∫ exp (F / ε i) dμ i ≤ sup_x (F x - I x) ,

for the measures `μ i`, the inverse speed `ε i`, the rate `I` and the function `F`. It holds for
every large deviation principle with `ε i → 0` and every continuous `F` bounded above
(`wave_3b_ldp_beta_2_varadhan_closure`). Under the same hypotheses the integrals converge to the
right side on this scale (`HasLDP.varadhan`).

The proofs are in `SKEFTHawking.LDP.VaradhanLemma`.

## Sources

* S. R. S. Varadhan, Comm. Pure Appl. Math. 19, 261 (1966).
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer 1998,
  Theorem 4.3.1.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SKEFTHawking.LDP

section predicate
variable {ι X : Type*} [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X}
  {I : X → ℝ≥0∞} {F : X → ℝ}

/-- The upper bound of Varadhan's lemma for the measures `μ i`, the inverse speed `ε i`, the rate
`I` and the function `F`. -/
def IsVaradhanUpperBound (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞)
    (F : X → ℝ) : Prop :=
  limsup (fun i => logLaplace (ε i) (μ i) F) l ≤ ⨆ x, ((F x : EReal) - I x)

/-- **The upper bound of Varadhan's lemma** holds for every large deviation principle with inverse
speed tending to `0` and every continuous function bounded above. -/
theorem wave_3b_ldp_beta_2_varadhan_closure [TopologicalSpace X] [OpensMeasurableSpace X]
    (h : HasLDP l ε μ I) (hε : Tendsto ε l (𝓝 0)) (hF : Continuous F) (hb : BddAbove (range F)) :
    IsVaradhanUpperBound l ε μ I F :=
  h.varadhan_upper hε hF hb

end predicate

section coin

/-- The supremum in Varadhan's lemma for a fair coin and `F x = min x 1`: it is attained at
`x = e / (1 + e)` and equals `log ((1 + e) / 2)`, the cumulant generating function of the coin
at `1`. -/
theorem iSup_sub_rate_fair_coin :
    ⨆ x : ℝ, (((min x 1 : ℝ) : EReal) - ((if x ∈ Icc (0 : ℝ) 1 then
      ENNReal.ofReal (Real.log 2 - Real.binEntropy x) else ∞ : ℝ≥0∞) : EReal)) =
    ((Real.log ((1 + Real.exp 1) / 2) : ℝ) : EReal) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hnn (x : ℝ) : 0 ≤ Real.log 2 - Real.binEntropy x := by
    linarith [Real.binEntropy_le_log_two (p := x)]
  apply le_antisymm
  · refine iSup_le fun x => ?_
    split_ifs with hx
    · rw [EReal.coe_ennreal_ofReal, max_eq_left (hnn x), ← EReal.coe_sub, EReal.coe_le_coe_iff,
        min_eq_left hx.2]
      rcases hx.1.eq_or_lt with rfl | h0
      · have h1 : 0 ≤ Real.log ((1 + Real.exp 1) / 2) :=
          Real.log_nonneg (by linarith [Real.add_one_le_exp 1])
        rw [Real.binEntropy_zero]
        linarith [Real.log_pos one_lt_two]
      rcases hx.2.eq_or_lt with rfl | h1
      · have h2 : Real.log (Real.exp 1 / 2) ≤ Real.log ((1 + Real.exp 1) / 2) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_div he.ne' two_ne_zero, Real.log_exp] at h2
        simpa using h2
      have hx' : 0 < 1 - x := sub_pos.2 h1
      have hc := strictConcaveOn_log_Ioi.concaveOn.2
        (show Real.exp 1 / x ∈ Ioi 0 from div_pos he h0)
        (show 1 / (1 - x) ∈ Ioi 0 from div_pos one_pos hx') h0.le hx'.le (by ring)
      simp only [smul_eq_mul] at hc
      rw [mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ hx'.ne', Real.log_div he.ne' h0.ne',
        Real.log_exp, one_div, Real.log_inv, add_comm (Real.exp 1)] at hc
      rw [Real.log_div (by positivity) two_ne_zero, Real.binEntropy, Real.log_inv, Real.log_inv]
      linarith
    · simp
  · set y := Real.exp 1 / (1 + Real.exp 1) with hy
    have hy0 : 0 < y := by positivity
    have hy' : 1 - y = 1 / (1 + Real.exp 1) := by rw [hy]; field_simp; ring
    have hy1 : y ≤ 1 := by
      have : 0 < 1 - y := by rw [hy']; positivity
      linarith
    refine le_trans (le_of_eq ?_) (le_iSup _ y)
    rw [ite_eq_left ⟨hy0.le, hy1⟩, EReal.coe_ennreal_ofReal, max_eq_left (hnn y), ← EReal.coe_sub,
      min_eq_left hy1, EReal.coe_eq_coe_iff, Real.binEntropy, hy', Real.log_inv, Real.log_inv,
      one_div, Real.log_inv, Real.log_div (by positivity) two_ne_zero, hy,
      Real.log_div he.ne' (by positivity), Real.log_exp]
    field_simp
    ring

/-- **Example**: the upper bound of Varadhan's lemma for the frequency of heads of a fair coin and
`F x = min x 1`. The right side is `log ((1 + e) / 2)` by `iSup_sub_rate_fair_coin`. -/
theorem isVaradhanUpperBound_witness :
    IsVaradhanUpperBound atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) (meanLaw (coinLaw (1 / 2)))
      (fun x => if x ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (Real.log 2 - Real.binEntropy x) else ∞)
      (fun x => min x 1) :=
  wave_3b_ldp_beta_2_varadhan_closure hasLDP_fair_coin tendsto_inv_atTop_nhds_zero_nat
    (by fun_prop) ⟨1, by rintro _ ⟨x, rfl⟩; exact min_le_right _ _⟩

/-- **The limit in Varadhan's lemma for a fair coin**: with `S` the number of heads in `n` tosses,
`n⁻¹ * log E[exp (n * min (S / n) 1)]` tends to `log ((1 + e) / 2)`. -/
theorem tendsto_logLaplace_fair_coin :
    Tendsto (fun n : ℕ => logLaplace (n : ℝ≥0)⁻¹ (meanLaw (coinLaw (1 / 2)) n) fun x => min x 1)
      atTop (𝓝 ((Real.log ((1 + Real.exp 1) / 2) : ℝ) : EReal)) := by
  rw [← iSup_sub_rate_fair_coin]
  exact hasLDP_fair_coin.varadhan tendsto_inv_atTop_nhds_zero_nat (by fun_prop)
    ⟨1, by rintro _ ⟨x, rfl⟩; exact min_le_right _ _⟩

end coin

end SKEFTHawking.LDP
