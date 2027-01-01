import SKEFTHawking.Detection.PoissonFalseAlarm
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A relative-entropy detection limit for any test and a fixed number of adaptive rounds

`P₀` is the null (background) law and `P₁` the signal law of the whole record. A test accepts the
signal (`true`) or rejects it (`false`). Its false-alarm probability is `α = P₀(accept)` and its
miss probability is `β = P₁(reject)`. With `D = klDiv P₀ P₁`, null first, and `h` the binary
entropy in nats,

  `α log (α / (1 - β)) + (1 - α) log ((1 - α) / β) ≤ D`, and so `β ≥ exp (-(D + h(α)) / (1 - α))`.

* `binary_le_of_klDiv_le`, `binary_le_of_klDiv_le_set`: the first inequality, for randomized tests
  (Markov kernels to `Bool`) and for measurable acceptance regions. `edge_of_klDiv_ne_top` covers
  `β = 0` and `β = 1`.
* `miss_ge_of_klDiv`, `miss_ge_of_klDiv_set`: the second inequality, derived from the first.
* `gaussian_miss_ge`, `bernoulli_miss_ge`, `poisson_count_miss_ge`: three pairs of laws, with the
  divergences computed in `klDiv_gaussian`, `klDiv_bernoulli` and `klDiv_poisson`. The Poisson
  background may be zero.
* `klDiv_compProd_right_eq_lintegral`, `klDiv_recordLaw_eq_sum`: the conditional term of the chain
  rule as an average, and the divergence of a record of several rounds as a sum of averages.
* `adaptive_miss_ge`, `adaptive_miss_ge_average`: a fixed number `n` of rounds in which the law of
  each round may depend on all earlier outcomes. If the conditional divergence is at most `d` for
  every history, the bound holds with `n d` in place of `D`. A bound on the averages suffices.
* `bernoulli_control`, `bernoulli_control_binary_eq`, `singular_control`: a pair where the
  exponential bound is close to the true miss probability and the binary bound is attained, and a
  mutually singular pair where `D = ∞` and a perfect test exists.
* `swap_adaptive_miss_ge`, `swap_flipTest`, `rare_adaptive_miss_ge`: rounds whose law depends on the
  previous outcome.

This is standard: data processing for the relative entropy, applied to the two-outcome law of the
test. The order of the arguments is that of Stein's lemma with the false-alarm probability held
fixed. For `n` independent rounds with divergence `d` each, the bound says the miss exponent per
round is at most `d / (1 - α)` in the limit `n → ∞`; this approaches Stein's `d` as `α → 0`. This
limit is not proved here. For few shots the exponential bound is loose. If `D = ∞` nothing is said.
No novelty is claimed. The number of rounds is fixed in advance, so stopping times are not covered,
and nothing is said about feedback within one pulse or about physical detectors.
-/

namespace SKEFTHawking.Detection

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-! ## The bound for one record -/

section Test

variable {X : Type*} [MeasurableSpace X]

/-- On a countable space the log-likelihood ratio is the logarithm of the ratio of point masses. -/
theorem llr_ae_eq_of_countable [Countable X] [MeasurableSingletonClass X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν) :
    llr μ ν =ᵐ[μ] fun x => Real.log (μ.real {x} / ν.real {x}) := by
  rw [Filter.EventuallyEq, ae_iff_of_countable]
  intro x hx
  have hν : ν {x} ≠ 0 := fun h0 => hx (h h0)
  have h1 := Measure.setLIntegral_rnDeriv h {x}
  rw [lintegral_singleton] at h1
  rw [llr, measureReal_def, measureReal_def, ← h1, ENNReal.toReal_mul, mul_div_cancel_right₀]
  exact (ENNReal.toReal_pos hν (measure_ne_top _ _)).ne'

/-- The divergence of two laws on `Bool`, when it is finite. -/
theorem toReal_klDiv_bool {P Q : Measure Bool} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : P ≪ Q) : (klDiv P Q).toReal =
      P.real {true} * Real.log (P.real {true} / Q.real {true}) +
        P.real {false} * Real.log (P.real {false} / Q.real {false}) := by
  rw [toReal_klDiv_of_measure_eq h (by rw [measure_univ, measure_univ]),
    integral_congr_ae (llr_ae_eq_of_countable h),
    integral_fintype Integrable.of_finite]
  simp

/-- The two outcome probabilities add to one. -/
theorem real_true_add_real_false (P : Measure Bool) [IsProbabilityMeasure P] :
    P.real {true} + P.real {false} = 1 := by
  have h := probReal_compl_eq_one_sub (μ := P) (measurableSet_singleton true)
  rw [show ({true} : Set Bool)ᶜ = {false} by ext b; cases b <;> simp] at h
  linarith

/-- The binary relative entropy of a two-outcome law, written with `a = P(true)` and
`b = Q(false)`, is at most any finite bound on the divergence. -/
theorem bool_binary_le {P Q : Measure Bool} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : ℝ≥0∞} (hle : klDiv P Q ≤ D) (hD : D ≠ ∞) :
    P.real {true} * Real.log (P.real {true} / (1 - Q.real {false})) +
      (1 - P.real {true}) * Real.log ((1 - P.real {true}) / Q.real {false}) ≤ D.toReal := by
  have h := ENNReal.toReal_mono hD hle
  rw [toReal_klDiv_bool (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top hD hle)).1] at h
  rwa [show 1 - Q.real {false} = Q.real {true} by linarith [real_true_add_real_false Q],
    show 1 - P.real {true} = P.real {false} by linarith [real_true_add_real_false P]]

/-- The edge values of a two-outcome law with finite divergence. -/
theorem bool_edge {P Q : Measure Bool} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : klDiv P Q ≠ ∞) :
    (Q.real {false} = 0 → P.real {true} = 1) ∧ (Q.real {false} = 1 → P.real {true} = 0) := by
  have hac := (klDiv_ne_top_iff.1 h).1
  have key : ∀ b : Bool, Q.real {b} = 0 → P.real {b} = 0 := fun b hb => by
    rw [measureReal_eq_zero_iff] at hb ⊢; exact hac hb
  have hP := real_true_add_real_false P
  have hQ := real_true_add_real_false Q
  exact ⟨fun hb => by linarith [key false hb], fun hb => key true (by linarith)⟩

/-- The step from the binary relative entropy to the exponential bound, for real numbers. The
hypotheses `h0` and `h1` are the edge conditions of `bool_edge`. They exclude the two cases in which
the true binary relative entropy is infinite but Lean's `x / 0 = 0` and `log 0 = 0` make the left
side of `h` finite. -/
theorem exp_neg_div_le_of_binary_le {a b D : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (h0 : b = 0 → a = 1) (h1 : b = 1 → a = 0)
    (h : a * Real.log (a / (1 - b)) + (1 - a) * Real.log ((1 - a) / b) ≤ D) :
    Real.exp (-(D + Real.binEntropy a) / (1 - a)) ≤ b := by
  have hW : 0 < 1 - a := by linarith
  have hb : 0 < b := hb0.lt_of_ne fun hb => by linarith [h0 hb.symm]
  rw [← Real.le_log_iff_exp_le hb, div_le_iff₀ hW,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [Real.log_div hW.ne' hb.ne'] at h
  have h3 : a * Real.log a ≤ a * Real.log (a / (1 - b)) := by
    rcases ha0.eq_or_lt with ha | ha
    · simp [← ha]
    · have hq : 0 < 1 - b := by
        rcases hb1.eq_or_lt with h' | h'
        · linarith [h1 h']
        · linarith
      refine mul_le_mul_of_nonneg_left (Real.log_le_log ha ?_) ha0
      rw [le_div_iff₀ hq]; nlinarith
  nlinarith

/-- The exponential bound for a two-outcome law, from `bool_binary_le`. -/
theorem bool_miss_ge {P Q : Measure Bool} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : ℝ≥0∞} (hle : klDiv P Q ≤ D) (hD : D ≠ ∞) (hα : P.real {true} < 1) :
    Real.exp (-(D.toReal + Real.binEntropy (P.real {true})) / (1 - P.real {true})) ≤
      Q.real {false} :=
  have he := bool_edge (ne_top_of_le_ne_top hD hle)
  exp_neg_div_le_of_binary_le measureReal_nonneg hα measureReal_nonneg measureReal_le_one
    he.1 he.2 (bool_binary_le hle hD)

/-- **Binary form of the detection limit, randomized tests.** With `α = P₀(accept)`,
`β = P₁(reject)` and a finite bound `D` on `klDiv P₀ P₁`,
`α log (α / (1 - β)) + (1 - α) log ((1 - α) / β) ≤ D`. It is stronger than the exponential form
`miss_ge_of_klDiv_le`, which is derived from it, and it holds at `α = 1` too. The terms with `α = 0`
or `α = 1` have their usual value `0 log 0 = 0`. At `β = 0` with `α < 1`, and at `β = 1` with
`0 < α`, the true left side is infinite; these cases do not occur, by `edge_of_klDiv_ne_top`. -/
theorem binary_le_of_klDiv_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (δ : Kernel X Bool) [IsMarkovKernel δ] {D : ℝ≥0∞}
    (hle : klDiv P₀ P₁ ≤ D) (hD : D ≠ ∞) :
    (δ ∘ₘ P₀).real {true} *
        Real.log ((δ ∘ₘ P₀).real {true} / (1 - (δ ∘ₘ P₁).real {false})) +
      (1 - (δ ∘ₘ P₀).real {true}) *
        Real.log ((1 - (δ ∘ₘ P₀).real {true}) / (δ ∘ₘ P₁).real {false}) ≤ D.toReal :=
  bool_binary_le ((klDiv_comp_right_le P₀ P₁ δ).trans hle) hD

/-- **Edge values of the error probabilities.** If `klDiv P₀ P₁` is finite, a test that never misses
always raises a false alarm, and a test that always misses never raises one. -/
theorem edge_of_klDiv_ne_top {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (δ : Kernel X Bool) [IsMarkovKernel δ] (hD : klDiv P₀ P₁ ≠ ∞) :
    ((δ ∘ₘ P₁).real {false} = 0 → (δ ∘ₘ P₀).real {true} = 1) ∧
      ((δ ∘ₘ P₁).real {false} = 1 → (δ ∘ₘ P₀).real {true} = 0) :=
  bool_edge (ne_top_of_le_ne_top hD (klDiv_comp_right_le P₀ P₁ δ))

/-- **Detection limit, randomized tests, with an upper bound on the divergence.** `P₀` is the null
law, `δ` a Markov kernel to `Bool` with `true` meaning "signal". -/
theorem miss_ge_of_klDiv_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (δ : Kernel X Bool) [IsMarkovKernel δ] {D : ℝ≥0∞} (hle : klDiv P₀ P₁ ≤ D) (hD : D ≠ ∞)
    (hα : (δ ∘ₘ P₀).real {true} < 1) :
    Real.exp (-(D.toReal + Real.binEntropy ((δ ∘ₘ P₀).real {true})) /
      (1 - (δ ∘ₘ P₀).real {true})) ≤ (δ ∘ₘ P₁).real {false} :=
  bool_miss_ge ((klDiv_comp_right_le P₀ P₁ δ).trans hle) hD hα

/-- **Detection limit for every randomized test.** With `α = P₀(accept) < 1`, `β = P₁(reject)` and
`D = klDiv P₀ P₁` finite, `β ≥ exp (-(D + h(α)) / (1 - α))`. The null law is the first argument of
the divergence. For `D = ∞` the bound reads `β ≥ 0` and has no content. The hypothesis is needed in
Lean only because `∞.toReal = 0`, which would turn an infinite divergence into the value `0`;
`singular_control` shows that the formal inequality is then false. -/
theorem miss_ge_of_klDiv {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (δ : Kernel X Bool) [IsMarkovKernel δ] (hD : klDiv P₀ P₁ ≠ ∞)
    (hα : (δ ∘ₘ P₀).real {true} < 1) :
    Real.exp (-((klDiv P₀ P₁).toReal + Real.binEntropy ((δ ∘ₘ P₀).real {true})) /
      (1 - (δ ∘ₘ P₀).real {true})) ≤ (δ ∘ₘ P₁).real {false} :=
  miss_ge_of_klDiv_le δ le_rfl hD hα

/-- A measurable acceptance region as a two-outcome statistic. -/
theorem exists_regionTest {A : Set X} (hA : MeasurableSet A) :
    ∃ g : X → Bool, Measurable g ∧ ∀ P : Measure X,
      (P.map g).real {true} = P.real A ∧ (P.map g).real {false} = P.real Aᶜ := by
  classical
  have hg : Measurable fun x => decide (x ∈ A) := measurable_to_bool (by
    convert hA using 1; ext x; simp)
  refine ⟨_, hg, fun P => ⟨?_, ?_⟩⟩ <;>
    rw [map_measureReal_apply hg (measurableSet_singleton _)] <;> congr 1 <;> ext x <;> simp

/-- Binary form of the detection limit for a measurable acceptance region. -/
theorem binary_le_of_klDiv_le_set {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {A : Set X} (hA : MeasurableSet A) {D : ℝ≥0∞}
    (hle : klDiv P₀ P₁ ≤ D) (hD : D ≠ ∞) :
    P₀.real A * Real.log (P₀.real A / (1 - P₁.real Aᶜ)) +
      (1 - P₀.real A) * Real.log ((1 - P₀.real A) / P₁.real Aᶜ) ≤ D.toReal := by
  obtain ⟨g, hg, hr⟩ := exists_regionTest hA
  have h := bool_binary_le ((klDiv_map_le P₀ P₁ hg).trans hle) hD
  rwa [(hr P₀).1, (hr P₁).2] at h

/-- Detection limit for a measurable acceptance region, with an upper bound on the divergence. -/
theorem miss_ge_of_klDiv_le_set {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {A : Set X} (hA : MeasurableSet A) {D : ℝ≥0∞}
    (hle : klDiv P₀ P₁ ≤ D) (hD : D ≠ ∞) (hα : P₀.real A < 1) :
    Real.exp (-(D.toReal + Real.binEntropy (P₀.real A)) / (1 - P₀.real A)) ≤ P₁.real Aᶜ := by
  obtain ⟨g, hg, hr⟩ := exists_regionTest hA
  have h := bool_miss_ge ((klDiv_map_le P₀ P₁ hg).trans hle) hD (by rwa [(hr P₀).1])
  rwa [(hr P₀).1, (hr P₁).2] at h

/-- **Detection limit for every measurable acceptance region** `A`. -/
theorem miss_ge_of_klDiv_set {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {A : Set X} (hA : MeasurableSet A) (hD : klDiv P₀ P₁ ≠ ∞)
    (hα : P₀.real A < 1) :
    Real.exp (-((klDiv P₀ P₁).toReal + Real.binEntropy (P₀.real A)) / (1 - P₀.real A)) ≤
      P₁.real Aᶜ :=
  miss_ge_of_klDiv_le_set hA le_rfl hD hα

end Test

/-! ## Poisson, Gaussian and Bernoulli laws -/

/-- The divergence of two Poisson laws, background first. The background may be zero, and then the
divergence is the signal mean `Na`. -/
theorem klDiv_poisson (Nb : ℝ≥0) {Na : ℝ≥0} (ha : 0 < Na) :
    klDiv (poissonMeasure Nb) (poissonMeasure Na) =
      ENNReal.ofReal ((Na : ℝ) - Nb - Nb * Real.log (Na / Nb)) := by
  have ha' : (0 : ℝ) < Na := NNReal.coe_pos.2 ha
  have hac : poissonMeasure Nb ≪ poissonMeasure Na := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have : s = ∅ := Set.eq_empty_of_forall_notMem fun n hn => by
      have h0 : (poissonMeasure Na).real {n} = 0 :=
        (measureReal_eq_zero_iff).2 (measure_mono_null (Set.singleton_subset_iff.2 hn) hs)
      rw [poissonMeasure_real_singleton] at h0
      have : 0 < Real.exp (-(Na : ℝ)) * (Na : ℝ) ^ n / n.factorial := by positivity
      linarith
    simp [this]
  have hllr : llr (poissonMeasure Nb) (poissonMeasure Na) =ᵐ[poissonMeasure Nb]
      fun n : ℕ => ((Na : ℝ) - Nb) - n * Real.log (Na / Nb) := by
    rcases eq_or_ne Nb 0 with rfl | hb
    · have h0 : ∀ᵐ n ∂poissonMeasure 0, n = 0 := by
        rw [ae_iff_of_countable]
        intro n hn
        by_contra h
        refine hn ((measureReal_eq_zero_iff).1 ?_)
        rw [poissonMeasure_real_singleton]
        simp [h]
      filter_upwards [llr_ae_eq_of_countable hac, h0] with n hn hz
      rw [hn, hz, poissonMeasure_real_singleton, poissonMeasure_real_singleton]
      simp
    · have hb' : (0 : ℝ) < Nb := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb)
      have hpos : ∀ n, 0 < (poissonMeasure Nb).real {n} := fun n => by
        rw [poissonMeasure_real_singleton]; positivity
      filter_upwards [llr_ae_eq_of_countable hac] with n hn
      rw [hn, poisson_ratio (Na := Na) (pos_iff_ne_zero.2 hb),
        div_mul_cancel_left₀ (hpos n).ne', Real.log_inv,
        Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
      ring
  have hsum := hasSum_poisson_mean Nb
  have hint : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure Nb) := by
    rw [integrable_poissonMeasure_iff]
    simpa [poissonMeasure_real_singleton] using hsum.summable
  have hmean : ∫ n : ℕ, (n : ℝ) ∂poissonMeasure Nb = Nb := by
    rw [integral_countable hint]
    simpa using hsum.tsum_eq
  have hint' : Integrable (fun n : ℕ => ((Na : ℝ) - Nb) - n * Real.log (Na / Nb))
      (poissonMeasure Nb) := (integrable_const _).sub (hint.mul_const _)
  rw [klDiv_of_ac_of_integrable hac ((integrable_congr hllr).2 hint'), integral_congr_ae hllr,
    integral_sub (integrable_const _) (hint.mul_const _), integral_mul_const, hmean]
  simp

/-- **The opposite order is infinite without background.** For a signal mean `Na > 0` and zero
background the divergence with the signal law first is `∞`, because counts that the background never
gives have positive probability under the signal. With the null law first it is `Na`
(`klDiv_poisson`), which is why the null law comes first in this file. -/
theorem klDiv_poisson_zero_right {Na : ℝ≥0} (ha : 0 < Na) :
    klDiv (poissonMeasure Na) (poissonMeasure 0) = ∞ := by
  refine klDiv_of_not_ac fun h => ?_
  have h0 : poissonMeasure 0 {1} = 0 := by
    rw [← measureReal_eq_zero_iff, poissonMeasure_real_singleton]
    simp
  have h1 := (measureReal_eq_zero_iff).2 (h h0)
  rw [poissonMeasure_real_singleton] at h1
  have ha' : (0 : ℝ) < Na := NNReal.coe_pos.2 ha
  have : 0 < Real.exp (-(Na : ℝ)) * (Na : ℝ) ^ 1 / (1).factorial := by positivity
  exact this.ne' h1

/-- The divergence of two Gaussian laws with the same variance `v ≠ 0` is `(m₀ - m₁)² / (2 v)`. -/
theorem klDiv_gaussian (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianReal m₀ v) (gaussianReal m₁ v) = ENNReal.ofReal ((m₀ - m₁) ^ 2 / (2 * v)) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have h0 := gaussianReal_absolutelyContinuous m₀ hv
  have h1 := gaussianReal_absolutelyContinuous m₁ hv
  have hac : gaussianReal m₀ v ≪ gaussianReal m₁ v :=
    h0.trans (gaussianReal_absolutelyContinuous' m₁ hv)
  have hllr : llr (gaussianReal m₀ v) (gaussianReal m₁ v) =ᵐ[gaussianReal m₀ v]
      fun x => (m₀ - m₁) / v * x - (m₀ - m₁) * (m₀ + m₁) / (2 * v) := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_eq_div h0 h1), h0.ae_le (rnDeriv_gaussianReal m₀ v),
      h0.ae_le (rnDeriv_gaussianReal m₁ v)] with x hx hx0 hx1
    rw [llr, hx, hx0, hx1, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
      gaussianPDFReal, gaussianPDFReal, mul_div_mul_left _ _ (by positivity), ← Real.exp_sub,
      Real.log_exp]
    field_simp
    ring
  have hid : Integrable (fun x : ℝ => x) (gaussianReal m₀ v) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  have hint : Integrable (fun x => (m₀ - m₁) / v * x - (m₀ - m₁) * (m₀ + m₁) / (2 * v))
      (gaussianReal m₀ v) := (hid.const_mul _).sub (integrable_const _)
  rw [klDiv_of_ac_of_integrable hac ((integrable_congr hllr).2 hint), integral_congr_ae hllr,
    integral_sub (hid.const_mul _) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, add_sub_cancel_right]
  congr 1
  field_simp
  ring

/-- **Equal-variance Gaussian case.** For a mean shift `s` and variance `v` the divergence is
`s² / (2 v)`, which is `s² / 2` at unit variance. -/
theorem gaussian_miss_ge (m s : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : Kernel ℝ Bool) [IsMarkovKernel δ]
    (hα : (δ ∘ₘ gaussianReal m v).real {true} < 1) :
    Real.exp (-(s ^ 2 / (2 * v) + Real.binEntropy ((δ ∘ₘ gaussianReal m v).real {true})) /
      (1 - (δ ∘ₘ gaussianReal m v).real {true})) ≤ (δ ∘ₘ gaussianReal (m + s) v).real {false} := by
  have hk := klDiv_gaussian m (m + s) hv
  have h := miss_ge_of_klDiv (P₁ := gaussianReal (m + s) v) δ (by rw [hk]; simp) hα
  rwa [hk, ENNReal.toReal_ofReal (by positivity), show (m - (m + s)) ^ 2 = s ^ 2 by ring] at h

/-- The divergence of two Bernoulli laws on `Bool`, with `q` strictly between `0` and `1`. -/
theorem klDiv_bernoulli (p : unitInterval) {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal (p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))) := by
  have hac : bernoulliMeasure true false p ≪ bernoulliMeasure true false q := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have : s = ∅ := Set.eq_empty_of_forall_notMem fun b hb => by
      have h0 : (bernoulliMeasure true false q).real {b} = 0 :=
        (measureReal_eq_zero_iff).2 (measure_mono_null (Set.singleton_subset_iff.2 hb) hs)
      cases b
      · rw [bernoulliMeasure_real_apply_singleton_right _ (by decide)] at h0; linarith [hq.2]
      · rw [bernoulliMeasure_real_apply_singleton_left _ (by decide)] at h0; linarith [hq.1]
    simp [this]
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top hac Integrable.of_finite), toReal_klDiv_bool hac]
  simp

/-- **Bernoulli case**, background probability `p` and signal probability `q`. -/
theorem bernoulli_miss_ge (p : unitInterval) {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (δ : Kernel Bool Bool) [IsMarkovKernel δ]
    (hα : (δ ∘ₘ bernoulliMeasure true false p).real {true} < 1) :
    Real.exp (-((p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))) +
      Real.binEntropy ((δ ∘ₘ bernoulliMeasure true false p).real {true})) /
        (1 - (δ ∘ₘ bernoulliMeasure true false p).real {true})) ≤
      (δ ∘ₘ bernoulliMeasure true false q).real {false} := by
  have hk := klDiv_bernoulli p hq
  have hac := (klDiv_ne_top_iff.1 (hk ▸ ENNReal.ofReal_ne_top)).1
  have h := miss_ge_of_klDiv (P₁ := bernoulliMeasure true false q) δ (by rw [hk]; simp) hα
  rw [toReal_klDiv_bool hac] at h
  simpa only [bernoulliMeasure_real_apply_singleton_left _ (show true ≠ false by decide),
    bernoulliMeasure_real_apply_singleton_right _ (show true ≠ false by decide)] using h

/-- A randomized count rule as a Markov kernel to `Bool`: the count `n` is accepted with
probability `δ n`. -/
noncomputable def countKernel {δ : ℕ → ℝ} (hδ : IsCountRule δ) : Kernel ℕ Bool :=
  Kernel.ofFunOfCountable fun n => bernoulliMeasure true false ⟨δ n, hδ n⟩

instance {δ : ℕ → ℝ} (hδ : IsCountRule δ) : IsMarkovKernel (countKernel hδ) :=
  ⟨fun n => inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false ⟨δ n, hδ n⟩))⟩

theorem countKernel_true {r : ℝ≥0} {δ : ℕ → ℝ} (hδ : IsCountRule δ) :
    (countKernel hδ ∘ₘ poissonMeasure r).real {true} = falseAlarm r δ := by
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
    lintegral_countable', ENNReal.tsum_toReal_eq (fun n =>
      ENNReal.mul_ne_top (measure_ne_top (countKernel hδ n) _) (measure_ne_top _ _))]
  refine tsum_congr fun n => ?_
  rw [ENNReal.toReal_mul, mul_comm]
  exact congrArg _ (bernoulliMeasure_real_apply_singleton_left ⟨δ n, hδ n⟩ (by decide))

theorem countKernel_false {r : ℝ≥0} {δ : ℕ → ℝ} (hδ : IsCountRule δ) :
    (countKernel hδ ∘ₘ poissonMeasure r).real {false} = missProb r δ := by
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
    lintegral_countable', ENNReal.tsum_toReal_eq (fun n =>
      ENNReal.mul_ne_top (measure_ne_top (countKernel hδ n) _) (measure_ne_top _ _))]
  refine tsum_congr fun n => ?_
  rw [ENNReal.toReal_mul, mul_comm]
  exact congrArg _ (bernoulliMeasure_real_apply_singleton_right ⟨δ n, hδ n⟩ (by decide))

/-- **Poisson case**, every background mean `Nb ≥ 0` and signal mean `Na > 0`. For `Nb > 0` this is
the statement of `poisson_miss_ge_relEntropy`, obtained again from the general bound and
`klDiv_poisson`. At `Nb = 0` the unit-threshold counter attains it
(`poisson_count_miss_dark_eq`). -/
theorem poisson_count_miss_ge {Nb Na : ℝ≥0} (ha : 0 < Na) {δ : ℕ → ℝ}
    (hδ : IsCountRule δ) (hα : falseAlarm Nb δ < 1) :
    Real.exp (-(((Na : ℝ) - Nb - Nb * Real.log (Na / Nb)) + Real.binEntropy (falseAlarm Nb δ)) /
      (1 - falseAlarm Nb δ)) ≤ missProb Na δ := by
  have hk := klDiv_poisson Nb ha
  have hD : (0 : ℝ) ≤ (Na : ℝ) - Nb - Nb * Real.log (Na / Nb) := by
    rcases eq_or_ne Nb 0 with rfl | hb
    · simp
    have hb' : (0 : ℝ) < Nb := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb)
    have ha' : (0 : ℝ) < Na := NNReal.coe_pos.2 ha
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos ha' hb')) hb'.le
    rw [mul_sub, mul_div_cancel₀ _ hb'.ne'] at h
    linarith
  have h := miss_ge_of_klDiv (P₀ := poissonMeasure Nb) (P₁ := poissonMeasure Na) (countKernel hδ)
    (by rw [hk]; simp) (by rwa [countKernel_true hδ])
  rwa [hk, ENNReal.toReal_ofReal hD, countKernel_true hδ, countKernel_false hδ] at h

/-- **Without background the Poisson bound is attained.** For `Nb = 0` the unit-threshold counter
has equality in `poisson_count_miss_ge`, at every signal mean. -/
theorem poisson_count_miss_dark_eq (Na : ℝ≥0) :
    missProb Na (thresholdRule 1) =
      Real.exp (-(((Na : ℝ) - (0 : ℝ≥0) - (0 : ℝ≥0) * Real.log (Na / (0 : ℝ≥0))) +
        Real.binEntropy (falseAlarm 0 (thresholdRule 1))) /
          (1 - falseAlarm 0 (thresholdRule 1))) := by
  rw [(poisson_darkBaseline_miss_optimum Na).1, (poisson_darkBaseline_miss_optimum Na).2]
  simp

/-! ## Adaptive readout with a fixed number of rounds -/

section Adaptive

/-- **The conditional term of the chain rule is an average.** The divergence of two composition
products with the same first marginal is the average of the conditional divergences. Both sides are
`∞` if absolute continuity fails on a set of positive measure. The countability hypothesis holds if
`Y` is countably generated, as every standard Borel space is, or if `X` is countable. -/
theorem klDiv_compProd_right_eq_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] (μ : Measure X) [IsFiniteMeasure μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  by_cases hx : ∀ᵐ x ∂μ, κ x ≪ η x
  swap
  · rw [klDiv_of_not_ac (mt Measure.absolutelyContinuous_compProd_right_iff.1 hx)]
    have hs : MeasurableSet {x | ¬ κ x ≪ η x} :=
      (Kernel.measurableSet_absolutelyContinuous κ η).compl
    refine (top_le_iff.1 ?_).symm
    calc (∞ : ℝ≥0∞) = ∫⁻ _ in {x | ¬ κ x ≪ η x}, ∞ ∂μ := by
          rw [setLIntegral_const, ENNReal.top_mul (by rwa [ae_iff] at hx)]
      _ = ∫⁻ x in {x | ¬ κ x ≪ η x}, klDiv (κ x) (η x) ∂μ :=
          setLIntegral_congr_fun hs fun x hx' => (klDiv_of_not_ac hx').symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hac : μ ⊗ₘ κ ≪ μ ⊗ₘ η := Measure.AbsolutelyContinuous.compProd_right hx
  have hm : Measurable fun p : X × Y => ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) := by
    have := Kernel.measurable_rnDeriv κ η
    fun_prop
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc ∫⁻ p, ENNReal.ofReal (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η)
      = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp using by rw [hp]
    _ = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
        rw [Measure.lintegral_compProd hm]
        refine lintegral_congr_ae ?_
        filter_upwards [hx] with x hx'
        rw [klDiv_eq_lintegral_klFun_of_ac hx']
        refine lintegral_congr_ae ?_
        filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
        rw [hy]

/-- If the conditional divergence is at most `d` for every value of the first coordinate, so is the
conditional term of the chain rule. -/
theorem klDiv_compProd_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] {d : ℝ≥0∞}
    (h : ∀ x, klDiv (κ x) (η x) ≤ d) : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ d := by
  rw [klDiv_compProd_right_eq_lintegral]
  exact (lintegral_mono h).trans (by simp)

variable (Y : ℕ → Type*)

/-- The record of the first `n` rounds; round `k` has outcomes in `Y k`. -/
def Record : ℕ → Type _
  | 0 => PUnit
  | n + 1 => Record n × Y n

variable [∀ k, MeasurableSpace (Y k)]

instance instMeasurableSpaceRecord : ∀ n, MeasurableSpace (Record Y n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceRecord n) _

variable {Y}

/-- The law of the record. In round `k` the outcome is drawn from `κ k`, which sees the whole
earlier record; a readout setting chosen from earlier outcomes is part of `κ k`. -/
noncomputable def recordLaw (κ : ∀ k, Kernel (Record Y k) (Y k)) : ∀ n, Measure (Record Y n)
  | 0 => (Measure.dirac PUnit.unit : Measure PUnit)
  | n + 1 => (recordLaw κ n ⊗ₘ κ n : Measure (Record Y n × Y n))

instance isProbabilityMeasure_recordLaw (κ : ∀ k, Kernel (Record Y k) (Y k))
    [∀ k, IsMarkovKernel (κ k)] : ∀ n, IsProbabilityMeasure (recordLaw κ n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit : Measure PUnit))
  | n + 1 => by
    have := isProbabilityMeasure_recordLaw κ n
    exact inferInstanceAs (IsProbabilityMeasure (recordLaw κ n ⊗ₘ κ n))

variable [∀ k, MeasurableSpace.CountablyGenerated (Y k)]

/-- **Chain rule for an adaptive record.** The divergence of the record is the sum over the rounds
of the conditional divergences, each averaged over the earlier outcomes under the null law. -/
theorem klDiv_recordLaw_eq_sum (κ₀ κ₁ : ∀ k, Kernel (Record Y k) (Y k))
    [∀ k, IsMarkovKernel (κ₀ k)] [∀ k, IsMarkovKernel (κ₁ k)] (n : ℕ) :
    klDiv (recordLaw κ₀ n) (recordLaw κ₁ n) =
      ∑ k ∈ Finset.range n, ∫⁻ r, klDiv (κ₀ k r) (κ₁ k r) ∂recordLaw κ₀ k := by
  induction n with
  | zero => exact klDiv_self (recordLaw κ₀ 0)
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← klDiv_compProd_right_eq_lintegral]
    exact klDiv_compProd_eq_add (recordLaw κ₀ n) (recordLaw κ₁ n) (κ₀ n) (κ₁ n)

/-- **Divergence of an adaptive record**, with a separate budget `d k` for each round. -/
theorem klDiv_recordLaw_le_sum (κ₀ κ₁ : ∀ k, Kernel (Record Y k) (Y k)) [∀ k, IsMarkovKernel (κ₀ k)]
    [∀ k, IsMarkovKernel (κ₁ k)] {d : ℕ → ℝ≥0∞} (n : ℕ)
    (h : ∀ k < n, ∀ r, klDiv (κ₀ k r) (κ₁ k r) ≤ d k) :
    klDiv (recordLaw κ₀ n) (recordLaw κ₁ n) ≤ ∑ k ∈ Finset.range n, d k := by
  rw [klDiv_recordLaw_eq_sum]
  exact Finset.sum_le_sum fun k hk =>
    (lintegral_mono (h k (Finset.mem_range.1 hk))).trans (by simp)

/-- **Divergence of an adaptive record.** If in each of `n` rounds the conditional divergence is at
most `d` for every history, the divergence of the whole record is at most `n d`. -/
theorem klDiv_recordLaw_le (κ₀ κ₁ : ∀ k, Kernel (Record Y k) (Y k)) [∀ k, IsMarkovKernel (κ₀ k)]
    [∀ k, IsMarkovKernel (κ₁ k)] {d : ℝ≥0} (n : ℕ)
    (h : ∀ k < n, ∀ r, klDiv (κ₀ k r) (κ₁ k r) ≤ d) :
    klDiv (recordLaw κ₀ n) (recordLaw κ₁ n) ≤ n * d := by
  simpa using klDiv_recordLaw_le_sum κ₀ κ₁ (d := fun _ => d) n h

/-- **Detection limit for adaptive readout, average form.** It suffices that the conditional
divergences, averaged over the earlier outcomes under the null law and summed over the `n` rounds,
are at most `D`. A single history may have a larger conditional divergence. -/
theorem adaptive_miss_ge_average (κ₀ κ₁ : ∀ k, Kernel (Record Y k) (Y k))
    [∀ k, IsMarkovKernel (κ₀ k)] [∀ k, IsMarkovKernel (κ₁ k)] {D : ℝ≥0} (n : ℕ)
    (h : ∑ k ∈ Finset.range n, ∫⁻ r, klDiv (κ₀ k r) (κ₁ k r) ∂recordLaw κ₀ k ≤ D)
    (δ : Kernel (Record Y n) Bool) [IsMarkovKernel δ]
    (hα : (δ ∘ₘ recordLaw κ₀ n).real {true} < 1) :
    Real.exp (-(D + Real.binEntropy ((δ ∘ₘ recordLaw κ₀ n).real {true})) /
      (1 - (δ ∘ₘ recordLaw κ₀ n).real {true})) ≤ (δ ∘ₘ recordLaw κ₁ n).real {false} := by
  simpa using miss_ge_of_klDiv_le δ ((klDiv_recordLaw_eq_sum κ₀ κ₁ n).trans_le h)
    ENNReal.coe_ne_top hα

/-- **Detection limit for adaptive readout.** `n` is fixed in advance; the law of round `k` may
depend on all earlier outcomes, and the final decision `δ` may use the whole record and extra
randomness. If the conditional divergence, null first, is at most `d` for every history, then
`β ≥ exp (-(n d + h(α)) / (1 - α))`. The bound `d` is asked for every history, including histories
of probability zero; `adaptive_miss_ge_average` asks only for an average. For `κ₀` and `κ₁` to
describe the same experiment, both should contain the same choice of settings as a function of the
earlier outcomes; this is not checked by the statement. Stopping times are not covered. -/
theorem adaptive_miss_ge (κ₀ κ₁ : ∀ k, Kernel (Record Y k) (Y k)) [∀ k, IsMarkovKernel (κ₀ k)]
    [∀ k, IsMarkovKernel (κ₁ k)] {d : ℝ≥0} (n : ℕ)
    (h : ∀ k < n, ∀ r, klDiv (κ₀ k r) (κ₁ k r) ≤ d) (δ : Kernel (Record Y n) Bool)
    [IsMarkovKernel δ] (hα : (δ ∘ₘ recordLaw κ₀ n).real {true} < 1) :
    Real.exp (-(n * d + Real.binEntropy ((δ ∘ₘ recordLaw κ₀ n).real {true})) /
      (1 - (δ ∘ₘ recordLaw κ₀ n).real {true})) ≤ (δ ∘ₘ recordLaw κ₁ n).real {false} := by
  simpa using miss_ge_of_klDiv_le δ (klDiv_recordLaw_le κ₀ κ₁ n h)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.coe_ne_top) hα

end Adaptive

/-! ## Controls -/

/-- **The bound is not vacuous.** Background probability `1/4`, signal probability `3/4`, accept on
`true`: the false-alarm and miss probabilities are both `1/4`, and the bound exceeds `0.22`. -/
theorem bernoulli_control {P₀ P₁ : Measure Bool}
    (h₀ : P₀ = bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩)
    (h₁ : P₁ = bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩) :
    P₀.real {true} = 1 / 4 ∧ P₁.real {true}ᶜ = 1 / 4 ∧
      0.22 < Real.exp (-((klDiv P₀ P₁).toReal + Real.binEntropy (P₀.real {true})) /
        (1 - P₀.real {true})) := by
  have : IsProbabilityMeasure P₀ := by rw [h₀]; infer_instance
  have : IsProbabilityMeasure P₁ := by rw [h₁]; infer_instance
  have hpt : P₀.real {true} = 1 / 4 := by rw [h₀]; simp
  have hpf : P₀.real {false} = 1 - 1 / 4 := by linarith [real_true_add_real_false P₀]
  have hqt : P₁.real {true} = 3 / 4 := by rw [h₁]; simp
  have hqf : P₁.real {false} = 1 - 3 / 4 := by linarith [real_true_add_real_false P₁]
  have hac : P₀ ≪ P₁ := by
    have hk := klDiv_bernoulli ⟨1 / 4, by norm_num, by norm_num⟩
      (q := ⟨3 / 4, by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num⟩
    rw [h₀, h₁]
    exact (klDiv_ne_top_iff.1 (hk ▸ ENNReal.ofReal_ne_top)).1
  refine ⟨hpt, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub (measurableSet_singleton _), hqt]; norm_num
  · rw [toReal_klDiv_bool hac, hpt, hqt, hpf, hqf,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      ← Real.log_lt_iff_lt_exp (by norm_num)]
    have h3 : (0 : ℝ) < 3 := by norm_num
    have e1 : Real.log (1 / 4 / (3 / 4)) = -Real.log 3 := by rw [← Real.log_inv]; norm_num
    have e2 : Real.log ((1 - 1 / 4) / (1 - 3 / 4)) = Real.log 3 := by norm_num
    have e3 : Real.log (1 - 1 / 4) = Real.log 3 - Real.log 4 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have e4 : Real.log (1 / 4) = -Real.log 4 := by rw [← Real.log_inv]; norm_num
    have key : 3 * Real.log 0.22 < Real.log 3 - 4 * Real.log 4 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 0.22 ^ 3)
        (by norm_num : (0.22 : ℝ) ^ 3 < 3 / 4 ^ 4)
      rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
      push_cast at h
      exact h
    rw [e1, e2, e3, e4, lt_div_iff₀ (by norm_num)]
    linarith

/-- The Bernoulli parameter `1/4`. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The Bernoulli parameter `3/4`. -/
noncomputable def threeQuarters : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

/-- The divergence between the Bernoulli laws `1/4` and `3/4` is `(1/2) log 3`, in both orders. -/
theorem klDiv_quarter :
    klDiv (bernoulliMeasure true false quarter) (bernoulliMeasure true false threeQuarters) =
        ENNReal.ofReal (1 / 2 * Real.log 3) ∧
      klDiv (bernoulliMeasure true false threeQuarters) (bernoulliMeasure true false quarter) =
        ENNReal.ofReal (1 / 2 * Real.log 3) := by
  have e1 : Real.log (1 / 4 / (3 / 4)) = -Real.log 3 := by rw [← Real.log_inv]; norm_num
  have e2 : Real.log ((1 - 1 / 4) / (1 - 3 / 4)) = Real.log 3 := by norm_num
  have e3 : Real.log (3 / 4 / (1 / 4)) = Real.log 3 := by norm_num
  have e4 : Real.log ((1 - 3 / 4) / (1 - 1 / 4)) = -Real.log 3 := by
    rw [← Real.log_inv]; norm_num
  constructor
  · rw [klDiv_bernoulli _ (by constructor <;> norm_num [threeQuarters])]
    simp only [quarter, threeQuarters, e1, e2]
    congr 1; ring
  · rw [klDiv_bernoulli _ (by constructor <;> norm_num [quarter])]
    simp only [quarter, threeQuarters, e3, e4]
    congr 1; ring

/-- **The binary bound is attained.** For the Bernoulli pair `1/4`, `3/4` and the test that accepts
on `true`, both sides of `binary_le_of_klDiv_le_set` are `(1/2) log 3`. -/
theorem bernoulli_control_binary_eq {P₀ P₁ : Measure Bool}
    (h₀ : P₀ = bernoulliMeasure true false quarter)
    (h₁ : P₁ = bernoulliMeasure true false threeQuarters) :
    P₀.real {true} * Real.log (P₀.real {true} / (1 - P₁.real {true}ᶜ)) +
        (1 - P₀.real {true}) * Real.log ((1 - P₀.real {true}) / P₁.real {true}ᶜ) =
      1 / 2 * Real.log 3 ∧ (klDiv P₀ P₁).toReal = 1 / 2 * Real.log 3 := by
  have : IsProbabilityMeasure P₁ := by rw [h₁]; infer_instance
  have hp : P₀.real {true} = 1 / 4 := by rw [h₀]; simp [quarter]
  have hq : P₁.real {true}ᶜ = 1 / 4 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _), h₁]
    norm_num [threeQuarters]
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨?_, by rw [h₀, h₁, klDiv_quarter.1, ENNReal.toReal_ofReal (by positivity)]⟩
  have e1 : Real.log (1 / 4 / (1 - 1 / 4)) = -Real.log 3 := by rw [← Real.log_inv]; norm_num
  have e2 : Real.log ((1 - 1 / 4) / (1 / 4)) = Real.log 3 := by norm_num
  rw [hp, hq, e1, e2]
  ring

/-! ### Rounds whose law depends on the previous outcome -/

/-- The previous outcome in a record of `Bool` outcomes; `false` before the first round. -/
def prevOutcome : ∀ k, Record (fun _ => Bool) k → Bool
  | 0, _ => false
  | _ + 1, r => r.2

theorem measurable_prevOutcome : ∀ k, Measurable (prevOutcome k)
  | 0 => measurable_const
  | _ + 1 => measurable_snd

/-- A round with outcome `true` with probability `p` after a `true` and `q` after a `false`. -/
noncomputable def historyKernel (p q : unitInterval) (k : ℕ) :
    Kernel (Record (fun _ => Bool) k) Bool :=
  (Kernel.ofFunOfCountable fun b : Bool => bernoulliMeasure true false (if b then p else q)).comap
    (prevOutcome k) (measurable_prevOutcome k)

theorem historyKernel_apply (p q : unitInterval) (k : ℕ) (r : Record (fun _ => Bool) k) :
    historyKernel p q k r = bernoulliMeasure true false (if prevOutcome k r then p else q) := rfl

instance (p q : unitInterval) (k : ℕ) : IsMarkovKernel (historyKernel p q k) :=
  ⟨fun r => by rw [historyKernel_apply]; infer_instance⟩

/-- The rounds do depend on the history when `p ≠ q`: the laws after a `true` and after a `false`
differ. -/
theorem historyKernel_ne {p q : unitInterval} (h : p ≠ q) (k : ℕ)
    (r : Record (fun _ => Bool) k) :
    historyKernel p q (k + 1) (r, true) ≠ historyKernel p q (k + 1) (r, false) := by
  intro he
  have h1 : (bernoulliMeasure true false p).real {true} =
      (bernoulliMeasure true false q).real {true} :=
    congrArg (fun μ : Measure Bool => μ.real {true}) he
  rw [bernoulliMeasure_real_apply_singleton_left _ (by decide),
    bernoulliMeasure_real_apply_singleton_left _ (by decide)] at h1
  exact h (Subtype.ext h1)

/-- Null law of the swap experiment: `true` with probability `3/4` after a `true` and `1/4`
otherwise. -/
noncomputable abbrev swapNull := historyKernel threeQuarters quarter

/-- Signal law of the swap experiment: the two choices of `swapNull` exchanged. -/
noncomputable abbrev swapSignal := historyKernel quarter threeQuarters

/-- In the swap experiment every conditional divergence is `(1/2) log 3`. -/
theorem klDiv_swap (k : ℕ) (r : Record (fun _ => Bool) k) :
    klDiv (swapNull k r) (swapSignal k r) = ENNReal.ofReal (1 / 2 * Real.log 3) := by
  rw [historyKernel_apply, historyKernel_apply]
  cases prevOutcome k r
  · exact klDiv_quarter.1
  · exact klDiv_quarter.2

/-- **A history-dependent instance of `adaptive_miss_ge`.** For `n` rounds of the swap experiment
every test obeys the bound with `n (1/2) log 3` in place of the divergence. -/
theorem swap_adaptive_miss_ge (n : ℕ) (δ : Kernel (Record (fun _ => Bool) n) Bool)
    [IsMarkovKernel δ] (hα : (δ ∘ₘ recordLaw swapNull n).real {true} < 1) :
    Real.exp (-(n * (1 / 2 * Real.log 3) +
        Real.binEntropy ((δ ∘ₘ recordLaw swapNull n).real {true})) /
      (1 - (δ ∘ₘ recordLaw swapNull n).real {true})) ≤
        (δ ∘ₘ recordLaw swapSignal n).real {false} := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := adaptive_miss_ge swapNull swapSignal (d := (1 / 2 * Real.log 3).toNNReal) n
    (fun k _ r => (klDiv_swap k r).le) δ hα
  rwa [Real.coe_toNNReal _ (by positivity)] at h

/-- The test that accepts when the last outcome differs from the one before. -/
noncomputable def flipTest (n : ℕ) : Kernel (Record (fun _ => Bool) (n + 1)) Bool :=
  Kernel.deterministic (fun r : Record (fun _ => Bool) n × Bool => r.2 != prevOutcome n r.1)
    ((Measurable.of_discrete (f := fun q : Bool × Bool => q.1 != q.2)).comp
      (measurable_snd.prodMk ((measurable_prevOutcome n).comp measurable_fst)))

instance (n : ℕ) : IsMarkovKernel (flipTest n) :=
  Kernel.isMarkovKernel_deterministic _

/-- The outcome law of `flipTest` when each conditional law gives the same probability. -/
theorem flipTest_real (p q : unitInterval) (n : ℕ) (b : Bool) {c : ℝ≥0∞}
    (h : ∀ a : Bool, bernoulliMeasure true false (if a then p else q) {y | (y != a) = b} = c) :
    (flipTest n ∘ₘ recordLaw (historyKernel p q) (n + 1)).real {b} = c.toReal := by
  have hm : Measurable fun r : Record (fun _ => Bool) n × Bool => r.2 != prevOutcome n r.1 :=
    (Measurable.of_discrete (f := fun q : Bool × Bool => q.1 != q.2)).comp
      (measurable_snd.prodMk ((measurable_prevOutcome n).comp measurable_fst))
  have e : flipTest n ∘ₘ recordLaw (historyKernel p q) (n + 1) =
      (recordLaw (historyKernel p q) n ⊗ₘ historyKernel p q n).map
        fun r => r.2 != prevOutcome n r.1 := Measure.deterministic_comp_eq_map hm
  rw [e, measureReal_def, Measure.map_apply hm (measurableSet_singleton _),
    Measure.compProd_apply (hm (measurableSet_singleton _))]
  congr 1
  exact (lintegral_congr fun r => h (prevOutcome n r)).trans (by simp)

/-- **The instance is not vacuous.** After any number `n + 1 ≥ 1` of rounds of the swap experiment
`flipTest` has false-alarm and miss probability `1/4`. -/
theorem swap_flipTest (n : ℕ) :
    (flipTest n ∘ₘ recordLaw swapNull (n + 1)).real {true} = 1 / 4 ∧
      (flipTest n ∘ₘ recordLaw swapSignal (n + 1)).real {false} = 1 / 4 := by
  have e1 : {y : Bool | (y != true) = true} = {false} := by ext y; cases y <;> simp
  have e2 : {y : Bool | (y != false) = true} = {true} := by ext y; cases y <;> simp
  have e3 : {y : Bool | (y != true) = false} = {true} := by ext y; cases y <;> simp
  have e4 : {y : Bool | (y != false) = false} = {false} := by ext y; cases y <;> simp
  have hr : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (s : Set Bool), μ.real s = 1 / 4 →
      μ s = ENNReal.ofReal (1 / 4) := fun μ _ s h => by
    rw [← h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  constructor
  · rw [flipTest_real (c := ENNReal.ofReal (1 / 4)), ENNReal.toReal_ofReal (by norm_num)]
    intro a
    refine hr _ _ ?_
    cases a
    · rw [e2]; simp [quarter]
    · rw [e1]; norm_num [threeQuarters]
  · rw [flipTest_real (c := ENNReal.ofReal (1 / 4)), ENNReal.toReal_ofReal (by norm_num)]
    intro a
    refine hr _ _ ?_
    cases a
    · rw [e4]; norm_num [threeQuarters]
    · rw [e3]; simp [quarter]

/-- Signal law of the rare experiment: `true` with probability `3/4` after a `true` and `1/4`
otherwise. Its null law `historyKernel quarter quarter` has probability `1/4` in every round. -/
noncomputable abbrev rareSignal := historyKernel threeQuarters quarter

/-- In the rare experiment the conditional divergence is `(1/2) log 3` after a `true` and zero
otherwise. Its average over the null record is `(1/8) log 3` in every round but the first. -/
theorem sum_lintegral_klDiv_rare (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ∫⁻ r, klDiv (historyKernel quarter quarter k r) (rareSignal k r)
        ∂recordLaw (historyKernel quarter quarter) k =
      ((n * (1 / 8 * Real.log 3)).toNNReal : ℝ≥0) := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk : ∀ (k : ℕ) (r : Record (fun _ => Bool) k),
      klDiv (historyKernel quarter quarter k r) (rareSignal k r) =
        if prevOutcome k r then ENNReal.ofReal (1 / 2 * Real.log 3) else 0 := by
    intro k r
    rw [historyKernel_apply, historyKernel_apply]
    cases prevOutcome k r
    · exact klDiv_self _
    · exact klDiv_quarter.1
  have h0 : ∫⁻ r, klDiv (historyKernel quarter quarter 0 r) (rareSignal 0 r)
      ∂recordLaw (historyKernel quarter quarter) 0 = 0 :=
    (lintegral_congr (hk 0)).trans (by simp [prevOutcome])
  have hs : ∀ k : ℕ, ∫⁻ r, klDiv (historyKernel quarter quarter (k + 1) r) (rareSignal (k + 1) r)
      ∂recordLaw (historyKernel quarter quarter) (k + 1) =
        ENNReal.ofReal (1 / 8 * Real.log 3) := by
    intro k
    refine (lintegral_congr (hk (k + 1))).trans ?_
    have hg : Measurable fun r : Record (fun _ => Bool) k × Bool =>
        if r.2 then ENNReal.ofReal (1 / 2 * Real.log 3) else 0 :=
      (Measurable.of_discrete
        (f := fun b : Bool => if b then ENNReal.ofReal (1 / 2 * Real.log 3) else 0)).comp
          measurable_snd
    refine (Measure.lintegral_compProd (μ := recordLaw (historyKernel quarter quarter) k)
      (κ := historyKernel quarter quarter k) hg).trans ?_
    have hb : ∀ r : Record (fun _ => Bool) k,
        ∫⁻ b, (if b then ENNReal.ofReal (1 / 2 * Real.log 3) else 0)
          ∂historyKernel quarter quarter k r = ENNReal.ofReal (1 / 8 * Real.log 3) := by
      intro r
      have hq : historyKernel quarter quarter k r {true} = ENNReal.ofReal (1 / 4) := by
        rw [historyKernel_apply, ite_self, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
          ← measureReal_def, bernoulliMeasure_real_apply_singleton_left _ (by decide)]
        rfl
      rw [lintegral_fintype]
      simp only [Fintype.sum_bool, hq]
      simp only [↓reduceIte, Bool.false_eq_true, zero_mul, add_zero]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    exact (lintegral_congr hb).trans (by simp)
  rw [Finset.sum_range_succ', h0, add_zero, Finset.sum_congr rfl fun k _ => hs k]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal,
    ENNReal.ofReal_mul (p := (n : ℝ)) n.cast_nonneg, ENNReal.ofReal_natCast]

/-- **An instance of `adaptive_miss_ge_average` where the average is smaller than the largest
conditional divergence.** In `n + 1` rounds of the rare experiment the bound holds with
`n (1/8) log 3`. For `n ≥ 1` a bound for every history needs at least `(1/2) log 3` in each round,
so `adaptive_miss_ge` gives only `(n + 1) (1/2) log 3`. -/
theorem rare_adaptive_miss_ge (n : ℕ) (δ : Kernel (Record (fun _ => Bool) (n + 1)) Bool)
    [IsMarkovKernel δ]
    (hα : (δ ∘ₘ recordLaw (historyKernel quarter quarter) (n + 1)).real {true} < 1) :
    Real.exp (-(n * (1 / 8 * Real.log 3) + Real.binEntropy
        ((δ ∘ₘ recordLaw (historyKernel quarter quarter) (n + 1)).real {true})) /
      (1 - (δ ∘ₘ recordLaw (historyKernel quarter quarter) (n + 1)).real {true})) ≤
        (δ ∘ₘ recordLaw rareSignal (n + 1)).real {false} := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := adaptive_miss_ge_average (historyKernel quarter quarter) rareSignal (n + 1)
    (sum_lintegral_klDiv_rare n).le δ hα
  rwa [Real.coe_toNNReal _ (by positivity)] at h

/-- The test that accepts when the last outcome is `true`. -/
noncomputable def lastTest (n : ℕ) : Kernel (Record (fun _ => Bool) (n + 1)) Bool :=
  Kernel.deterministic (fun r : Record (fun _ => Bool) n × Bool => r.2) measurable_snd

instance (n : ℕ) : IsMarkovKernel (lastTest n) :=
  Kernel.isMarkovKernel_deterministic _

/-- **The hypothesis of `rare_adaptive_miss_ge` is not vacuous.** After any number `n + 1 ≥ 1` of
rounds of the rare experiment `lastTest` has false-alarm probability `1/4`. -/
theorem rare_lastTest (n : ℕ) :
    (lastTest n ∘ₘ recordLaw (historyKernel quarter quarter) (n + 1)).real {true} = 1 / 4 := by
  have e : lastTest n ∘ₘ recordLaw (historyKernel quarter quarter) (n + 1) =
      (recordLaw (historyKernel quarter quarter) n ⊗ₘ historyKernel quarter quarter n).map
        Prod.snd := Measure.deterministic_comp_eq_map measurable_snd
  have hq : ∀ r : Record (fun _ => Bool) n,
      historyKernel quarter quarter n r {true} = ENNReal.ofReal (1 / 4) := fun r => by
    rw [historyKernel_apply, ite_self, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← measureReal_def, bernoulliMeasure_real_apply_singleton_left _ (by decide)]
    rfl
  rw [e, measureReal_def, Measure.map_apply measurable_snd (measurableSet_singleton _),
    Measure.compProd_apply (measurable_snd (measurableSet_singleton _))]
  refine (congrArg ENNReal.toReal ((lintegral_congr hq).trans (by simp))).trans
    (ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4))

/-- The bound of `rare_adaptive_miss_ge` for `lastTest`. -/
example (n : ℕ) :
    Real.exp (-(n * (1 / 8 * Real.log 3) + Real.binEntropy (1 / 4)) / (1 - 1 / 4)) ≤
      (lastTest n ∘ₘ recordLaw rareSignal (n + 1)).real {false} := by
  have h := rare_adaptive_miss_ge n (lastTest n) (by rw [rare_lastTest]; norm_num)
  rwa [rare_lastTest] at h

/-- **Finiteness of the divergence cannot be dropped.** For the two point masses on `Bool` the laws
are mutually singular, the divergence is `∞`, and accepting on `true` never errs. The inequality
with `∞` read as the real number `0` is false for this test. -/
theorem singular_control :
    Measure.dirac false ⟂ₘ (Measure.dirac true : Measure Bool) ∧
      klDiv (Measure.dirac false) (Measure.dirac true : Measure Bool) = ∞ ∧
      (Measure.dirac false : Measure Bool).real {true} = 0 ∧
      (Measure.dirac true : Measure Bool).real {true}ᶜ = 0 ∧
      ¬ Real.exp (-((klDiv (Measure.dirac false) (Measure.dirac true : Measure Bool)).toReal +
        Real.binEntropy ((Measure.dirac false : Measure Bool).real {true})) /
          (1 - (Measure.dirac false : Measure Bool).real {true})) ≤
        (Measure.dirac true : Measure Bool).real {true}ᶜ := by
  have h1 : (Measure.dirac false : Measure Bool).real {true} = 0 := by simp [measureReal_def]
  have h2 : (Measure.dirac true : Measure Bool).real {true}ᶜ = 0 := by simp [measureReal_def]
  have h3 : klDiv (Measure.dirac false) (Measure.dirac true : Measure Bool) = ∞ :=
    klDiv_of_not_ac fun h => by
      have := h (show (Measure.dirac true : Measure Bool) {false} = 0 by simp)
      simp at this
  refine ⟨⟨{true}, measurableSet_singleton _, by simp, by simp⟩, h3, h1, h2, ?_⟩
  rw [h1, h2, h3]
  simp

end SKEFTHawking.Detection
