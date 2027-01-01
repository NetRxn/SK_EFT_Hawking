import SKEFTHawking.Detection.PoissonFalseAlarm
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A relative-entropy detection limit for any test and a fixed number of adaptive rounds

`P₀` is the null (background) law and `P₁` the signal law of the whole record. A test accepts the
signal (`true`) or rejects it (`false`). Its false-alarm probability is `α = P₀(accept)` and its miss
probability is `β = P₁(reject)`. With `D = klDiv P₀ P₁`, null first, and `h` the binary entropy in nats,

  `β ≥ exp (-(D + h(α)) / (1 - α))`.

* `miss_ge_of_klDiv` (randomized tests, as Markov kernels to `Bool`) and `miss_ge_of_klDiv_set`
  (measurable acceptance regions).
* `gaussian_miss_ge`, `bernoulli_miss_ge`: two laws, with the divergences computed in `klDiv_gaussian`
  and `klDiv_bernoulli`. For Poisson counts, `klDiv_poisson` and the general bound give
  `poisson_miss_ge_relEntropy` again (an `example` below).
* `klDiv_recordLaw_le`, `adaptive_miss_ge`: a fixed number `n` of rounds in which the law of each round
  may depend on all earlier outcomes. If the conditional divergence is at most `d` for every history,
  the bound holds with `n d` in place of `D`.
* `bernoulli_control`, `singular_control`: a pair where the bound is close to the true miss
  probability, and a mutually singular pair where `D = ∞` and a perfect test exists.

This is standard: data processing for the relative entropy, applied to the two-outcome law of the test.
The order of the arguments is that of Stein's lemma with the false-alarm probability held fixed.
For `n` independent rounds with divergence `d` each, the bound says the miss exponent per round is at
most `d / (1 - α)` in the limit `n → ∞`; this approaches Stein's `d` as `α → 0`. This limit is not
proved here. For few shots the bound is loose. If `D = ∞` it says nothing. No novelty is claimed. The
number of rounds is fixed in advance, so stopping times are not covered, and nothing is said about
feedback within one pulse or about physical detectors.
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

/-- The bound for a two-outcome law. -/
theorem bool_miss_ge {P Q : Measure Bool} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : ℝ≥0∞} (hle : klDiv P Q ≤ D) (hD : D ≠ ∞) (hα : P.real {true} < 1) :
    Real.exp (-(D.toReal + Real.binEntropy (P.real {true})) / (1 - P.real {true})) ≤
      Q.real {false} := by
  have hfin : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top hD hle
  have hac := (klDiv_ne_top_iff.1 hfin).1
  have hD' := ENNReal.toReal_mono hD hle
  rw [toReal_klDiv_bool hac] at hD'
  have hP := real_true_add_real_false P
  have hQ := real_true_add_real_false Q
  have key : ∀ b : Bool, Q.real {b} = 0 → P.real {b} = 0 := fun b hb => by
    rw [measureReal_eq_zero_iff] at hb ⊢; exact hac hb
  have h1 := key true
  have h2 := key false
  have ha0 : 0 ≤ P.real {true} := measureReal_nonneg
  have hq0 : 0 ≤ Q.real {true} := measureReal_nonneg
  have hb0 : 0 ≤ Q.real {false} := measureReal_nonneg
  generalize P.real {true} = a at *
  generalize Q.real {false} = b at *
  generalize Q.real {true} = q at *
  generalize P.real {false} = c at *
  obtain rfl : c = 1 - a := by linarith
  have hW : 0 < 1 - a := by linarith
  have hb : 0 < b := hb0.lt_of_ne fun h => by linarith [h2 h.symm]
  rw [← Real.le_log_iff_exp_le hb, div_le_iff₀ hW,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [Real.log_div hW.ne' hb.ne'] at hD'
  have h3 : a * Real.log a ≤ a * Real.log (a / q) := by
    rcases ha0.eq_or_lt with h | h
    · simp [← h]
    · have hq : 0 < q := hq0.lt_of_ne fun h' => by linarith [h1 h'.symm]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log h ?_) ha0
      rw [le_div_iff₀ hq]; nlinarith
  nlinarith

/-- **Detection limit, randomized tests, with an upper bound on the divergence.** `P₀` is the null law,
`δ` a Markov kernel to `Bool` with `true` meaning "signal". -/
theorem miss_ge_of_klDiv_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (δ : Kernel X Bool) [IsMarkovKernel δ] {D : ℝ≥0∞} (hle : klDiv P₀ P₁ ≤ D) (hD : D ≠ ∞)
    (hα : (δ ∘ₘ P₀).real {true} < 1) :
    Real.exp (-(D.toReal + Real.binEntropy ((δ ∘ₘ P₀).real {true})) /
      (1 - (δ ∘ₘ P₀).real {true})) ≤ (δ ∘ₘ P₁).real {false} :=
  bool_miss_ge ((klDiv_comp_right_le P₀ P₁ δ).trans hle) hD hα

/-- **Detection limit for every randomized test.** With `α = P₀(accept) < 1`, `β = P₁(reject)` and
`D = klDiv P₀ P₁` finite, `β ≥ exp (-(D + h(α)) / (1 - α))`. The null law is the first argument of the
divergence. If `D = ∞` nothing is claimed; `singular_control` shows that the hypothesis
cannot be dropped. -/
theorem miss_ge_of_klDiv {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (δ : Kernel X Bool) [IsMarkovKernel δ] (hD : klDiv P₀ P₁ ≠ ∞)
    (hα : (δ ∘ₘ P₀).real {true} < 1) :
    Real.exp (-((klDiv P₀ P₁).toReal + Real.binEntropy ((δ ∘ₘ P₀).real {true})) /
      (1 - (δ ∘ₘ P₀).real {true})) ≤ (δ ∘ₘ P₁).real {false} :=
  miss_ge_of_klDiv_le δ le_rfl hD hα

/-- Detection limit for a measurable acceptance region, with an upper bound on the divergence. -/
theorem miss_ge_of_klDiv_le_set {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {A : Set X} (hA : MeasurableSet A) {D : ℝ≥0∞}
    (hle : klDiv P₀ P₁ ≤ D) (hD : D ≠ ∞) (hα : P₀.real A < 1) :
    Real.exp (-(D.toReal + Real.binEntropy (P₀.real A)) / (1 - P₀.real A)) ≤ P₁.real Aᶜ := by
  classical
  have hg : Measurable fun x => decide (x ∈ A) := measurable_to_bool (by
    convert hA using 1; ext x; simp)
  have ht : ∀ P : Measure X, (P.map fun x => decide (x ∈ A)).real {true} = P.real A := fun P => by
    rw [map_measureReal_apply hg (measurableSet_singleton _)]; congr 1; ext x; simp
  have hf : ∀ P : Measure X, (P.map fun x => decide (x ∈ A)).real {false} = P.real Aᶜ := fun P => by
    rw [map_measureReal_apply hg (measurableSet_singleton _)]; congr 1; ext x; simp
  have h := bool_miss_ge ((klDiv_map_le P₀ P₁ hg).trans hle) hD (by rwa [ht])
  rwa [ht, hf] at h

/-- **Detection limit for every measurable acceptance region** `A`. -/
theorem miss_ge_of_klDiv_set {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {A : Set X} (hA : MeasurableSet A) (hD : klDiv P₀ P₁ ≠ ∞)
    (hα : P₀.real A < 1) :
    Real.exp (-((klDiv P₀ P₁).toReal + Real.binEntropy (P₀.real A)) / (1 - P₀.real A)) ≤
      P₁.real Aᶜ :=
  miss_ge_of_klDiv_le_set hA le_rfl hD hα

end Test

/-! ## Poisson, Gaussian and Bernoulli laws -/

/-- The divergence of two Poisson laws, background first. -/
theorem klDiv_poisson {Nb Na : ℝ≥0} (hb : 0 < Nb) (ha : 0 < Na) :
    klDiv (poissonMeasure Nb) (poissonMeasure Na) =
      ENNReal.ofReal ((Na : ℝ) - Nb - Nb * Real.log (Na / Nb)) := by
  have hb' : (0 : ℝ) < Nb := NNReal.coe_pos.2 hb
  have ha' : (0 : ℝ) < Na := NNReal.coe_pos.2 ha
  have hpos : ∀ n, 0 < (poissonMeasure Nb).real {n} := fun n => by
    rw [poissonMeasure_real_singleton]; positivity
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
    filter_upwards [llr_ae_eq_of_countable hac] with n hn
    rw [hn, poisson_ratio (Na := Na) hb, div_mul_cancel_left₀ (hpos n).ne', Real.log_inv,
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
    integral_sub (hid.const_mul _) (integrable_const _), integral_const_mul, integral_id_gaussianReal]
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

/-- The statement of `poisson_miss_ge_relEntropy`, obtained again from the general bound and
`klDiv_poisson`. -/
example {Nb Na : ℝ≥0} (hb : 0 < Nb) (ha : 0 < Na) {δ : ℕ → ℝ}
    (hδ : IsCountRule δ) (hα : falseAlarm Nb δ < 1) :
    Real.exp (-(((Na : ℝ) - Nb - Nb * Real.log (Na / Nb)) + Real.binEntropy (falseAlarm Nb δ)) /
      (1 - falseAlarm Nb δ)) ≤ missProb Na δ := by
  have hk := klDiv_poisson hb ha
  have hD : (0 : ℝ) ≤ (Na : ℝ) - Nb - Nb * Real.log (Na / Nb) := by
    have hb' : (0 : ℝ) < Nb := NNReal.coe_pos.2 hb
    have ha' : (0 : ℝ) < Na := NNReal.coe_pos.2 ha
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos ha' hb')) hb'.le
    rw [mul_sub, mul_div_cancel₀ _ hb'.ne'] at h
    linarith
  have h := miss_ge_of_klDiv (P₀ := poissonMeasure Nb) (P₁ := poissonMeasure Na) (countKernel hδ)
    (by rw [hk]; simp) (by rwa [countKernel_true hδ])
  rwa [hk, ENNReal.toReal_ofReal hD, countKernel_true hδ, countKernel_false hδ] at h

/-! ## Adaptive readout with a fixed number of rounds -/

section Adaptive

/-- If the conditional divergence is at most `d` for every value of the first coordinate, so is the
conditional term of the chain rule. The outcome space is countably generated, as every standard Borel
space is. -/
theorem klDiv_compProd_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] {d : ℝ≥0∞}
    (h : ∀ x, klDiv (κ x) (η x) ≤ d) : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ d := by
  rcases eq_or_ne d ∞ with rfl | hd
  · exact le_top
  have hx : ∀ x, κ x ≪ η x := fun x => (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top hd (h x))).1
  have hac : μ ⊗ₘ κ ≪ μ ⊗ₘ η := Measure.AbsolutelyContinuous.compProd_right (ae_of_all _ hx)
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
        refine lintegral_congr fun x => ?_
        rw [klDiv_eq_lintegral_klFun_of_ac (hx x)]
        refine lintegral_congr_ae ?_
        filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
        rw [hy]
    _ ≤ ∫⁻ _, d ∂μ := lintegral_mono h
    _ = d := by simp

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

/-- The law of the record. In round `k` the outcome is drawn from `κ k`, which sees the whole earlier
record; a readout setting chosen from earlier outcomes is part of `κ k`. -/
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

/-- **Divergence of an adaptive record**, with a separate budget `d k` for each round. -/
theorem klDiv_recordLaw_le_sum (κ₀ κ₁ : ∀ k, Kernel (Record Y k) (Y k)) [∀ k, IsMarkovKernel (κ₀ k)]
    [∀ k, IsMarkovKernel (κ₁ k)] {d : ℕ → ℝ≥0∞} (n : ℕ)
    (h : ∀ k < n, ∀ r, klDiv (κ₀ k r) (κ₁ k r) ≤ d k) :
    klDiv (recordLaw κ₀ n) (recordLaw κ₁ n) ≤ ∑ k ∈ Finset.range n, d k := by
  induction n with
  | zero => exact (klDiv_self (recordLaw κ₀ 0)).le.trans zero_le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (klDiv_compProd_eq_add (recordLaw κ₀ n) (recordLaw κ₁ n) (κ₀ n) (κ₁ n)).le.trans ?_
    exact add_le_add (ih fun k hk => h k (hk.trans n.lt_succ_self))
      (klDiv_compProd_right_le _ _ _ (h n n.lt_succ_self))

/-- **Divergence of an adaptive record.** If in each of `n` rounds the conditional divergence is at
most `d` for every history, the divergence of the whole record is at most `n d`. -/
theorem klDiv_recordLaw_le (κ₀ κ₁ : ∀ k, Kernel (Record Y k) (Y k)) [∀ k, IsMarkovKernel (κ₀ k)]
    [∀ k, IsMarkovKernel (κ₁ k)] {d : ℝ≥0} (n : ℕ)
    (h : ∀ k < n, ∀ r, klDiv (κ₀ k r) (κ₁ k r) ≤ d) :
    klDiv (recordLaw κ₀ n) (recordLaw κ₁ n) ≤ n * d := by
  simpa using klDiv_recordLaw_le_sum κ₀ κ₁ (d := fun _ => d) n h

/-- **Detection limit for adaptive readout.** `n` is fixed in advance; the law of round `k` may depend
on all earlier outcomes, and the final decision `δ` may use the whole record and extra randomness. If the
conditional divergence, null first, is at most `d` for every history, then
`β ≥ exp (-(n d + h(α)) / (1 - α))`. The bound `d` is asked for every history, including histories of
probability zero. For `κ₀` and `κ₁` to describe the same experiment, both should contain the same
choice of settings as a function of the earlier outcomes; this is not checked by the statement.
Stopping times are not covered. -/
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

/-- **Finiteness of the divergence cannot be dropped.** For the two point masses on `Bool` the laws are
mutually singular, the divergence is `∞`, and accepting on `true` never errs. The inequality with
`∞` read as the real number `0` is false for this test. -/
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
