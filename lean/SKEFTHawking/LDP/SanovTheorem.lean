/-
Copyright (c) 2027 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in docs/references/lattice-gauge-dobrushin/LICENSE.
-/
import SKEFTHawking.LDP.Contraction

/-!
# Sanov's theorem on a finite alphabet

Let `P` be a probability measure on a finite type `A` of letters. The frequencies of the letters in
a word of `n` independent letters of law `P` form a random point of `A → ℝ`, of law
`empiricalLaw P n`. These laws satisfy the large deviation principle at speed `n`, and the rate is
the relative entropy `∑ a, q a * log (q a / P {a})` at probability vectors `q` that vanish where `P`
does, and `∞` at all other points.

## Main results

* `relEntropyRate`: the rate; `relEntropyRate_eq_klDiv`: on probability vectors it is the
  Kullback-Leibler divergence `InformationTheory.klDiv` of Mathlib; `isGoodRate_relEntropyRate`.
* `pi_freq_eq_le`: the words with given frequencies `q` have probability at most
  `exp (-n D(q | P))`, for every `n ≥ 1`; `empiricalLaw_closed_le`: a set on which the rate is at
  least `a` has probability at most `(n + 1) ^ |A| * exp (-n a)`.
* `hasLDP_empiricalLaw`, `hasLDP_sanov`: **Sanov's theorem**, for the product measures and for an
  independent sequence of letters.
* `contractedRate_relEntropyRate`: for `f : A → ℝ`, the Cramér rate of `f` at `x` is the least
  relative entropy of a probability vector under which `f` has mean `x`.

## Proof

The upper bound is the method of types: there are at most `(n + 1) ^ |A|` vectors of frequencies,
and on the words with frequencies `q` the product measures of `P` and of `q` have ratio
`exp (-n D(q | P))`. For the lower bound near `q`, the same ratio is used on the words with
frequencies close to `q`, which have probability near `1` for the product measure of `q` by the law
of large numbers.

## Sources

* I. N. Sanov, Mat. Sbornik 42 (84), 11 (1957).
* I. Csiszár, The method of types, IEEE Trans. Inform. Theory 44, 2505 (1998).
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer 1998,
  Theorem 2.1.10. The lower bound there uses a lower bound on the probability of a type instead.

The result is classical. The citations are from memory.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SKEFTHawking.LDP

variable {A : Type*}

/-- The probability vectors on `A`: nonnegative weights with sum `1`. -/
def probVectors (A : Type*) [Fintype A] : Set (A → ℝ) := {q | (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1}

/-- The probability vectors form a compact set. -/
theorem isCompact_probVectors (A : Type*) [Fintype A] : IsCompact (probVectors A) := by
  refine (isCompact_Icc (a := (0 : A → ℝ)) (b := 1)).of_isClosed_subset ?_ fun q hq => ⟨hq.1, ?_⟩
  · exact (isClosed_Ici (a := (0 : A → ℝ))).inter
      (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)
  · intro a
    exact (Finset.single_le_sum (fun b _ => hq.1 b) (Finset.mem_univ a)).trans_eq hq.2

section freq

/-- The frequency of each letter in a word of length `n` (and `0` if `n = 0`). -/
def empiricalFreq {n : ℕ} (w : Fin n → A) (a : A) : ℝ :=
  (∑ i, ({a} : Set A).indicator (fun _ => (1 : ℝ)) (w i)) / n

/-- The mean of `g` under the frequencies of a word is the mean of `g` over its letters. -/
theorem sum_empiricalFreq_mul [Fintype A] {n : ℕ} (w : Fin n → A) (g : A → ℝ) :
    ∑ a, empiricalFreq w a * g a = (∑ i, g (w i)) / n := by
  classical
  simp only [empiricalFreq, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [indicator_apply]

/-- The frequencies are nonnegative. -/
theorem empiricalFreq_nonneg {n : ℕ} (w : Fin n → A) (a : A) : 0 ≤ empiricalFreq w a :=
  div_nonneg (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    n.cast_nonneg

/-- The frequencies of a nonempty word form a probability vector. -/
theorem empiricalFreq_mem_probVectors [Fintype A] {n : ℕ} (hn : 0 < n) (w : Fin n → A) :
    empiricalFreq w ∈ probVectors A := by
  refine ⟨empiricalFreq_nonneg w, ?_⟩
  have h := sum_empiricalFreq_mul w fun _ => 1
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simpa [hn'] using h

/-- Each letter of a word has positive frequency. -/
theorem empiricalFreq_apply_pos {n : ℕ} (w : Fin n → A) (i : Fin n) :
    0 < empiricalFreq w (w i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  refine div_pos (lt_of_lt_of_le one_pos ?_) hn
  refine le_trans (by simp) (Finset.single_le_sum (f := fun j =>
    ({w i} : Set A).indicator (fun _ => (1 : ℝ)) (w j))
    (fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ i))

/-- Each frequency is one of `0, 1/n, …, n/n`. -/
theorem exists_empiricalFreq_eq {n : ℕ} (w : Fin n → A) (a : A) :
    ∃ k ∈ Finset.range (n + 1), empiricalFreq w a = k / n := by
  classical
  refine ⟨(Finset.univ.filter fun i => w i = a).card, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_filter_le _ _).trans (by simp)
  · simp [empiricalFreq, indicator_apply]

end freq

variable [Fintype A] [MeasurableSpace A]

/-- The law of the frequencies of the letters in a word of `n` independent letters of law `P`. For
`n = 0` and a probability measure `P` it is the point mass at the zero vector. -/
def empiricalLaw (P : Measure A) (n : ℕ) : Measure (A → ℝ) :=
  (Measure.pi fun _ : Fin n => P).map empiricalFreq

/-- **The rate in Sanov's theorem**: the relative entropy `∑ a, q a * log (q a / P {a})` at a
probability vector `q` that vanishes at the letters of probability `0`, and `∞` elsewhere. -/
def relEntropyRate (P : Measure A) (q : A → ℝ) : ℝ≥0∞ :=
  open Classical in
  if q ∈ probVectors A ∧ ∀ a, P.real {a} = 0 → q a = 0 then
    ENNReal.ofReal (∑ a, q a * Real.log (q a / P.real {a})) else ∞

/-- The measure on the letters with weights `q`. -/
def weightMeasure (q : A → ℝ) : Measure A := ∑ a, ENNReal.ofReal (q a) • Measure.dirac a

section rate
variable [MeasurableSingletonClass A] {P : Measure A} {q : A → ℝ}

/-- The letter `a` has measure `q a`. -/
theorem weightMeasure_singleton (q : A → ℝ) (a : A) :
    weightMeasure q {a} = ENNReal.ofReal (q a) := by
  classical
  simp [weightMeasure, Measure.dirac_apply' _ (measurableSet_singleton a), indicator_apply]

/-- The letter `a` has measure `q a`, as a real number. -/
theorem weightMeasure_real_singleton (hq : q ∈ probVectors A) (a : A) :
    (weightMeasure q).real {a} = q a := by
  rw [measureReal_def, weightMeasure_singleton, ENNReal.toReal_ofReal (hq.1 a)]

omit [MeasurableSingletonClass A] in
/-- The measure of a probability vector is a probability measure. -/
theorem isProbabilityMeasure_weightMeasure (hq : q ∈ probVectors A) :
    IsProbabilityMeasure (weightMeasure q) :=
  ⟨by simp [weightMeasure, ← ENNReal.ofReal_sum_of_nonneg fun a _ => hq.1 a, hq.2]⟩

/-- The weights of a probability measure on the letters have sum `1`. -/
theorem sum_measureReal_singleton_eq_one [IsProbabilityMeasure P] : ∑ a, P.real {a} = 1 := by
  simp

/-- Gibbs' inequality: the relative entropy of two probability vectors is nonnegative. -/
theorem sum_mul_log_div_nonneg [IsProbabilityMeasure P] (hq : q ∈ probVectors A)
    (hac : ∀ a, P.real {a} = 0 → q a = 0) : 0 ≤ ∑ a, q a * Real.log (q a / P.real {a}) := by
  have h : ∑ a, (q a - P.real {a}) ≤ ∑ a, q a * Real.log (q a / P.real {a}) := by
    refine Finset.sum_le_sum fun a _ => ?_
    rcases (hq.1 a).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have hp : 0 < P.real {a} := measureReal_nonneg.lt_of_ne fun h => h0.ne' (hac a h.symm)
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h0 hp)
    have h2 := mul_le_mul_of_nonneg_left h1 h0.le
    refine le_trans (le_of_eq ?_) h2
    field_simp
  rwa [Finset.sum_sub_distrib, hq.2, sum_measureReal_singleton_eq_one, sub_self] at h

omit [MeasurableSingletonClass A] in
/-- The value of the rate at a probability vector that vanishes where `P` does. -/
theorem relEntropyRate_of_mem (hq : q ∈ probVectors A) (hac : ∀ a, P.real {a} = 0 → q a = 0) :
    relEntropyRate P q = ENNReal.ofReal (∑ a, q a * Real.log (q a / P.real {a})) :=
  ite_eq_left ⟨hq, hac⟩

/-- **On probability vectors the rate is the Kullback-Leibler divergence** of Mathlib. -/
theorem relEntropyRate_eq_klDiv [IsProbabilityMeasure P] (hq : q ∈ probVectors A) :
    relEntropyRate P q = InformationTheory.klDiv (weightMeasure q) P := by
  have hQ := isProbabilityMeasure_weightMeasure hq
  by_cases hac : ∀ a, P.real {a} = 0 → q a = 0
  · have hac' : weightMeasure q ≪ P := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
      have hs' : ∀ a ∈ s, weightMeasure q {a} = 0 := fun a ha => by
        rw [weightMeasure_singleton, hac a ((measureReal_eq_zero_iff).2
          (measure_mono_null (singleton_subset_iff.2 ha) hs)), ENNReal.ofReal_zero]
      rw [← biUnion_of_singleton s]
      exact (measure_biUnion_null_iff s.to_countable).2 hs'
    rw [relEntropyRate_of_mem hq hac,
      InformationTheory.klDiv_of_ac_of_integrable hac' .of_finite, integral_fintype .of_finite]
    simp only [probReal_univ, add_sub_cancel_right, weightMeasure_real_singleton hq, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp : P.real {a} = 0
    · simp [hac a hp]
    have h1 : (weightMeasure q).rnDeriv P a * P {a} = ENNReal.ofReal (q a) := by
      rw [← weightMeasure_singleton, ← lintegral_singleton, ← withDensity_apply _
        (measurableSet_singleton a), Measure.withDensity_rnDeriv_eq _ _ hac']
    have h2 := congr_arg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hq.1 a)] at h2
    rw [llr, ← h2, ← measureReal_def, mul_div_cancel_right₀ _ hp]
  · rw [relEntropyRate, ite_eq_right fun h => hac h.2, InformationTheory.klDiv_of_not_ac]
    intro h
    push Not at hac
    obtain ⟨a, h1, h2⟩ := hac
    have h3 := h ((measureReal_eq_zero_iff).1 h1)
    rw [weightMeasure_singleton, ENNReal.ofReal_eq_zero] at h3
    exact h2 (le_antisymm h3 (hq.1 a))

omit [MeasurableSingletonClass A] in
/-- The relative entropy rate is good: its level sets are compact. -/
theorem isGoodRate_relEntropyRate (P : Measure A) : IsGoodRate (relEntropyRate P) := by
  intro c
  have hcont : Continuous fun q : A → ℝ =>
      ENNReal.ofReal (∑ a, q a * Real.log (q a / P.real {a})) := by
    refine ENNReal.continuous_ofReal.comp (continuous_finsetSum _ fun a _ => ?_)
    have h1 : (fun q : A → ℝ => q a * Real.log (q a / P.real {a})) =
        fun q => P.real {a} * (q a / P.real {a} * Real.log (q a / P.real {a})) := by
      ext q
      rcases eq_or_ne (P.real {a}) 0 with h | h
      · simp [h]
      · field_simp
    rw [h1]
    exact continuous_const.mul (Real.continuous_mul_log.comp ((continuous_apply a).div_const _))
  have hac : IsClosed {q : A → ℝ | ∀ a, P.real {a} = 0 → q a = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply a) continuous_const
  have e : {q | relEntropyRate P q ≤ c} = probVectors A ∩
      ({q | ∀ a, P.real {a} = 0 → q a = 0} ∩
        {q | ENNReal.ofReal (∑ a, q a * Real.log (q a / P.real {a})) ≤ c}) := by
    ext q
    simp only [relEntropyRate, mem_ofPred_eq, mem_inter_iff]
    split_ifs with h
    · exact ⟨fun h1 => ⟨h.1, h.2, h1⟩, fun h1 => h1.2.2⟩
    · exact ⟨fun h1 => absurd h1 (by simp), fun h1 => absurd ⟨h1.1, h1.2.1⟩ h⟩
  rw [e]
  exact (isCompact_probVectors A).inter_right
    (hac.inter (isClosed_le hcont continuous_const))

end rate

section words
variable [MeasurableSingletonClass A] {P : Measure A} {q : A → ℝ}

/-- Two measures on a finite type compare on a set if they compare at its points. -/
theorem measure_le_mul_of_singleton {W : Type*} [Finite W] [MeasurableSpace W]
    [MeasurableSingletonClass W] {μ ν : Measure W} {c d : ℝ≥0∞} {S : Set W}
    (h : ∀ w ∈ S, c * μ {w} ≤ d * ν {w}) : c * μ S ≤ d * ν S := by
  have e (ρ : Measure W) : ρ S = ∑ w ∈ S.toFinite.toFinset, ρ {w} := by
    rw [sum_measure_singleton, S.toFinite.coe_toFinset]
  rw [e, e, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun w hw => h w (by simpa using hw)

/-- The probabilities of a word under the product measures of `P` and of `q`, when all its letters
have positive weight in `q`. -/
theorem pi_singleton_eq_exp_mul [IsFiniteMeasure P] (hac : ∀ a, P.real {a} = 0 → q a = 0) {n : ℕ}
    (w : Fin n → A) (hw : ∀ i, 0 < q (w i)) :
    (Measure.pi fun _ => P) {w} =
      ENNReal.ofReal (Real.exp (-∑ i, Real.log (q (w i) / P.real {w i}))) *
        ∏ i, weightMeasure q {w i} := by
  rw [Measure.pi_singleton, ← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp : 0 < P.real {w i} :=
    measureReal_nonneg.lt_of_ne fun h => (hw i).ne' (hac _ h.symm)
  rw [weightMeasure_singleton, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_neg,
    Real.exp_log (div_pos (hw i) hp), inv_div, div_mul_cancel₀ _ (hw i).ne', ofReal_measureReal]

/-- **The probability of a type** (method of types), for every `n ≥ 1`: if the relative entropy of
`q` is at least `a`, the words of length `n` with frequencies `q` have probability at most
`exp (-n a)`. -/
theorem pi_freq_eq_le [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : (a : EReal) ≤ relEntropyRate P q) :
    (Measure.pi fun _ : Fin n => P) {w | empiricalFreq w = q} ≤
      ENNReal.ofReal (Real.exp (-(n * a))) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rcases {w : Fin n → A | empiricalFreq w = q}.eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
  · simp [h0]
  have hq : q ∈ probVectors A := hw₀ ▸ empiricalFreq_mem_probVectors hn w₀
  have hQ := isProbabilityMeasure_weightMeasure hq
  have hpos (w : Fin n → A) (hw : empiricalFreq w = q) (i : Fin n) : 0 < q (w i) :=
    hw ▸ empiricalFreq_apply_pos w i
  by_cases hac : ∀ a, P.real {a} = 0 → q a = 0
  · rw [relEntropyRate_of_mem hq hac, EReal.coe_ennreal_ofReal,
      max_eq_left (sum_mul_log_div_nonneg hq hac), EReal.coe_le_coe_iff] at ha
    have h := measure_le_mul_of_singleton (μ := Measure.pi fun _ : Fin n => P)
      (ν := Measure.pi fun _ : Fin n => weightMeasure q) (c := 1)
      (d := ENNReal.ofReal (Real.exp (-(n * a)))) (S := {w | empiricalFreq w = q}) fun w hw => by
        rw [one_mul, pi_singleton_eq_exp_mul hac w (hpos w hw), Measure.pi_singleton]
        gcongr
        have h1 := sum_empiricalFreq_mul w fun a => Real.log (q a / P.real {a})
        rw [show empiricalFreq w = q from hw, eq_div_iff hn', mul_comm] at h1
        rw [← h1]
        gcongr
    rw [one_mul] at h
    exact h.trans (mul_le_of_le_one_right' prob_le_one)
  · push Not at hac
    obtain ⟨b, hb, hqb⟩ := hac
    refine le_of_eq_of_le (measure_mono_null (t := {w : Fin n → A | empiricalFreq w = q}) subset_rfl
      ?_) zero_le
    have hnull (w : Fin n → A) (hw : empiricalFreq w = q) :
        (Measure.pi fun _ : Fin n => P) {w} = 0 := by
      obtain ⟨i, hi⟩ : ∃ i, w i = b := by
        by_contra! h
        refine hqb ?_
        rw [← hw, empiricalFreq]
        simp [h]
      rw [Measure.pi_singleton]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hi ▸ (measureReal_eq_zero_iff).1 hb)
    rw [← biUnion_of_singleton {w : Fin n → A | empiricalFreq w = q}]
    exact (measure_biUnion_null_iff (to_countable _)).2 hnull

/-- The frequencies are a measurable function of the word. -/
theorem measurable_empiricalFreq {n : ℕ} : Measurable (empiricalFreq (A := A) (n := n)) :=
  measurable_of_finite _

/-- **Upper bound at every `n ≥ 1`**: if the relative entropy is at least `a` on `F`, the vector of
frequencies lies in `F` with probability at most `(n + 1) ^ |A| * exp (-n a)`. -/
theorem empiricalLaw_closed_le [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {F : Set (A → ℝ)}
    (hF : MeasurableSet F) {a : ℝ} (ha : ∀ q ∈ F, (a : EReal) ≤ relEntropyRate P q) :
    empiricalLaw P n F ≤
      ((n : ℝ≥0∞) + 1) ^ Fintype.card A * ENNReal.ofReal (Real.exp (-(n * a))) := by
  classical
  rw [empiricalLaw, Measure.map_apply measurable_empiricalFreq hF]
  set T : Finset (A → ℕ) := Fintype.piFinset fun _ => Finset.range (n + 1) with hT
  have hsub : (empiricalFreq ⁻¹' F : Set (Fin n → A)) ⊆
      ⋃ k ∈ T, {w | empiricalFreq w ∈ F ∧ empiricalFreq w = fun b => (k b : ℝ) / n} := by
    intro w hw
    choose k hk1 hk2 using exists_empiricalFreq_eq w
    exact mem_iUnion₂.2 ⟨k, Fintype.mem_piFinset.2 hk1, hw, funext hk2⟩
  have hcard : (T.card : ℝ≥0∞) = ((n : ℝ≥0∞) + 1) ^ Fintype.card A := by
    rw [hT, Fintype.card_piFinset]
    simp
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [← hcard, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
  by_cases hk : (fun b => (k b : ℝ) / n) ∈ F
  · have h1 : {w : Fin n → A | empiricalFreq w ∈ F ∧ empiricalFreq w = fun b => (k b : ℝ) / n} ⊆
        {w | empiricalFreq w = fun b => (k b : ℝ) / n} := fun w hw => hw.2
    exact (measure_mono h1).trans (pi_freq_eq_le hn (ha _ hk))
  · rw [show {w : Fin n → A | empiricalFreq w ∈ F ∧ empiricalFreq w = fun b => (k b : ℝ) / n} = ∅
      from eq_empty_of_forall_notMem fun w hw => hk (hw.2 ▸ hw.1), measure_empty]
    exact zero_le

end words

section limsup

/-- Bounds `ν n F ≤ (n + 1) ^ k * exp (-n a)` for all real `a ≤ I` on `F` give the closed-set upper
bound. -/
theorem limsup_le_of_pow_mul_exp {X : Type*} [MeasurableSpace X] {ν : ℕ → Measure X}
    {I : X → ℝ≥0∞} {F : Set X} {k : ℕ}
    (h : ∀ n : ℕ, 0 < n → ∀ a : ℝ, (∀ x ∈ F, (a : EReal) ≤ I x) →
      ν n F ≤ ((n : ℝ≥0∞) + 1) ^ k * ENNReal.ofReal (Real.exp (-(n * a)))) :
    limsup (fun n : ℕ => ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (ν n F)) atTop ≤
      -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) := by
  rw [EReal.le_neg]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  rw [EReal.le_neg]
  have hzF : ∀ x ∈ F, (z : EReal) ≤ I x := fun x hx =>
    hz.le.trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hx))
  have hlog : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 := h1.mul ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1)
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have hlim : Tendsto (fun n : ℕ => ((k * ((n : ℝ)⁻¹ * Real.log (n + 1)) - z : ℝ) : EReal)) atTop
      (𝓝 ((-z : ℝ) : EReal)) := by
    have h1 := (hlog.const_mul (k : ℝ)).sub_const z
    rw [mul_zero, zero_sub] at h1
    exact (continuous_coe_real_ereal.tendsto _).comp h1
  rw [← EReal.coe_neg, ← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (mul_log_mono _ (h n hn z hzF)).trans (le_of_eq ?_)
  have e : ((n : ℝ≥0∞) + 1) ^ k * ENNReal.ofReal (Real.exp (-(n * z))) =
      ENNReal.ofReal (((n : ℝ) + 1) ^ k * Real.exp (-(n * z))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add hn'.le zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [e, ENNReal.log_ofReal_of_pos (by positivity), ← EReal.coe_mul, EReal.coe_eq_coe_iff,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    NNReal.coe_inv, NNReal.coe_natCast]
  field_simp
  ring

end limsup

section sanov
variable [MeasurableSingletonClass A] {P : Measure A} {q : A → ℝ}

/-- The frequencies of an independent sequence of letters of law `P` have law `empiricalLaw P`. -/
theorem map_freq_eq_empiricalLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ℕ → Ω → A} (hind : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) (n : ℕ) :
    μ.map (fun ω a =>
      (∑ i ∈ Finset.range n, ({a} : Set A).indicator (fun _ => (1 : ℝ)) (X i ω)) / n) =
      empiricalLaw P n := by
  have hP := hind.isProbabilityMeasure
  have h1 : μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P := by
    rw [iIndepFun.map_fun_eq_pi_map (fun i : Fin n => (hX i).aemeasurable)
      (hind.precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective)]
    simp only [(hX _).map_eq]
  rw [empiricalLaw, ← h1, AEMeasurable.map_map_of_aemeasurable
    (f := fun ω (i : Fin n) => X i ω) measurable_empiricalFreq.aemeasurable
    (AEMeasurable.of_eval fun i => (hX i).aemeasurable)]
  congr 1
  ext ω a
  simp [empiricalFreq, Finset.sum_range]

/-- The law of large numbers for the frequencies: they are within `δ` of the weights of `P` with
probability at least `1/2` for large `n`. -/
theorem eventually_half_le_empiricalLaw [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ≥0∞) ≤ empiricalLaw P n (Metric.ball (fun a => P.real {a}) δ) := by
  obtain ⟨Ω, mΩ, μ, X, hme, hX, hind, hμ⟩ := exists_iid ℕ P
  set g : A → A → ℝ := fun a => ({a} : Set A).indicator fun _ => 1 with hg
  have hgm (a : A) : Measurable (g a) := measurable_of_finite _
  set f : ℕ → Ω → A → ℝ := fun n ω a => (∑ i ∈ Finset.range n, g a (X i ω)) / n with hf
  have hfm (n : ℕ) : Measurable (f n) := .of_eval fun a =>
    (Finset.measurable_fun_sum _ fun i _ => (hgm a).comp (hme i)).div_const _
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 fun a => P.real {a}) := by
    have h1 (a : A) : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω a) atTop (𝓝 (P.real {a})) := by
      have h2 := strong_law_ae_real (μ := μ) (fun i ω => g a (X i ω))
        (by
          refine Integrable.comp_measurable (g := g a) ?_ (hme 0)
          rw [(hX 0).map_eq]
          exact .of_finite)
        (fun i j hij => (hind.indepFun hij).comp (hgm a) (hgm a))
        (fun i => (show IdentDistrib (X i) (X 0) μ μ from ⟨(hX i).aemeasurable,
          (hX 0).aemeasurable, (hX i).map_eq.trans (hX 0).map_eq.symm⟩).comp (hgm a))
      have h3 : ∫ ω, g a (X 0 ω) ∂μ = P.real {a} := by
        rw [← (hX 0).map_eq, ← integral_map (hme 0).aemeasurable (hgm a).aestronglyMeasurable, hg]
        simp [integral_indicator_const]
      rw [h3] at h2
      exact h2
    filter_upwards [ae_all_iff.2 h1] with ω hω
    exact tendsto_pi_nhds.2 hω
  have hmeas := (tendstoInMeasure_iff_dist.1
    (tendstoInMeasure_of_tendsto_ae (fun n => (hfm n).aestronglyMeasurable) hae)) δ hδ
  filter_upwards [hmeas.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 / 2 by simp))] with n hn
  rw [← map_freq_eq_empiricalLaw hind hX n]
  change (1 / 2 : ℝ≥0∞) ≤ μ.map (f n) _
  rw [Measure.map_apply (hfm n) Metric.isOpen_ball.measurableSet]
  have hc : (f n ⁻¹' Metric.ball (fun a => P.real {a}) δ)ᶜ =
      {ω | δ ≤ dist (f n ω) fun a => P.real {a}} := by
    ext ω; simp
  have h4 := prob_add_prob_compl (μ := μ) ((hfm n) (Metric.isOpen_ball (x := fun a => P.real {a})
    (ε := δ)).measurableSet)
  rw [hc] at h4
  by_contra! h5
  have h6 := ENNReal.add_lt_add h5 hn
  rw [h4, ENNReal.add_halves] at h6
  exact lt_irrefl _ h6

/-- **Change of measure near a probability vector** `q` with finite relative entropy `D`, at every
`n`: the frequencies are within `δ` of `q` with probability at least `exp (-n (D + δ C))` times the
same probability for letters of law `q`, where `C = ∑ a, |log (q a / P {a})|`. -/
theorem empiricalLaw_ball_ge [IsProbabilityMeasure P] (hq : q ∈ probVectors A)
    (hac : ∀ a, P.real {a} = 0 → q a = 0) (δ : ℝ) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(n * (∑ a, q a * Real.log (q a / P.real {a}) +
        δ * ∑ a, |Real.log (q a / P.real {a})|)))) *
      empiricalLaw (weightMeasure q) n (Metric.ball q δ) ≤ empiricalLaw P n (Metric.ball q δ) := by
  have hQ := isProbabilityMeasure_weightMeasure hq
  rw [empiricalLaw, empiricalLaw,
    Measure.map_apply measurable_empiricalFreq Metric.isOpen_ball.measurableSet,
    Measure.map_apply measurable_empiricalFreq Metric.isOpen_ball.measurableSet]
  rw [← one_mul ((Measure.pi fun _ : Fin n => P) _)]
  refine measure_le_mul_of_singleton fun w hw => ?_
  rw [one_mul]
  by_cases hpos : ∀ i, 0 < q (w i)
  · rw [pi_singleton_eq_exp_mul hac w hpos, Measure.pi_singleton]
    gcongr
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h1 := sum_empiricalFreq_mul w fun a => Real.log (q a / P.real {a})
    rw [eq_div_iff hn', mul_comm] at h1
    rw [← h1]
    gcongr
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have h2 : |empiricalFreq w a - q a| ≤ δ := by
      have := (dist_le_pi_dist (empiricalFreq w) q a).trans (le_of_lt (Metric.mem_ball.1 hw))
      rwa [Real.dist_eq] at this
    have h3 : (empiricalFreq w a - q a) * Real.log (q a / P.real {a}) ≤
        δ * |Real.log (q a / P.real {a})| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    linarith
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have h0 : (Measure.pi fun _ : Fin n => weightMeasure q) {w} = 0 := by
      rw [Measure.pi_singleton]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [weightMeasure_singleton, ENNReal.ofReal_eq_zero.2 hi])
    rw [h0, mul_zero]
    exact zero_le

/-- **Local lower bound**: around every point `q`, the frequencies have asymptotic exponential rate
of decay at most the relative entropy of `q`. -/
theorem sanov_local [IsProbabilityMeasure P] {G : Set (A → ℝ)} (hG : IsOpen G) (hqG : q ∈ G) :
    -(relEntropyRate P q : EReal) ≤ liminf (fun n : ℕ =>
      ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (empiricalLaw P n G)) atTop := by
  by_cases h : q ∈ probVectors A ∧ ∀ a, P.real {a} = 0 → q a = 0
  swap
  · rw [relEntropyRate, ite_eq_right h]; simp
  obtain ⟨hq, hac⟩ := h
  have hQ := isProbabilityMeasure_weightMeasure hq
  rw [relEntropyRate_of_mem hq hac, EReal.coe_ennreal_ofReal,
    max_eq_left (sum_mul_log_div_nonneg hq hac), ← EReal.coe_neg]
  set D := ∑ a, q a * Real.log (q a / P.real {a}) with hD
  set C := ∑ a, |Real.log (q a / P.real {a})| with hC
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (hG.mem_nhds hqG)
  have hlim : Tendsto (fun δ : ℝ => ((-(D + δ * C) : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((-D : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have : Continuous fun δ : ℝ => -(D + δ * C) := by fun_prop
    simpa using this.tendsto 0
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  set b := D + δ * C with hb
  have hlim2 : Tendsto (fun n : ℕ => ((-b - (n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal)) atTop
      (𝓝 ((-b : ℝ) : EReal)) := by
    have h1 := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log 2)).const_sub (-b)
    rw [zero_mul, sub_zero] at h1
    exact (continuous_coe_real_ereal.tendsto _).comp h1
  rw [← hlim2.liminf_eq]
  refine liminf_le_liminf ?_
  have hhalf := eventually_half_le_empiricalLaw (P := weightMeasure q) hδ.1
  simp only [weightMeasure_real_singleton hq] at hhalf
  filter_upwards [eventually_gt_atTop 0, hhalf] with n hn hnh
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : ENNReal.ofReal (Real.exp (-(n * b)) * (1 / 2)) ≤ empiricalLaw P n G := by
    refine le_trans ?_ ((empiricalLaw_ball_ge hq hac δ n).trans (measure_mono
      ((Metric.ball_subset_ball hδ.2.le).trans hball)))
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    refine le_trans (le_of_eq ?_) hnh
    rw [ENNReal.ofReal_div_of_pos two_pos]
    simp
  refine le_trans (le_of_eq ?_) (mul_log_mono _ h1)
  rw [ENNReal.log_ofReal_of_pos (by positivity), ← EReal.coe_mul, EReal.coe_eq_coe_iff,
    Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp, NNReal.coe_inv,
    NNReal.coe_natCast, one_div, Real.log_inv]
  field_simp
  ring

/-- **Sanov's theorem** for the product measures of a probability measure on a finite alphabet: the
frequencies of the letters satisfy the large deviation principle at speed `n`, with rate the
relative entropy. By `HasLDP.unique` it is the only rate. -/
theorem hasLDP_empiricalLaw (P : Measure A) [IsProbabilityMeasure P] :
    HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) (empiricalLaw P) (relEntropyRate P) where
  lowerSemicontinuous := (isGoodRate_relEntropyRate P).lowerSemicontinuous
  lower_bound G hG := by
    rw [EReal.neg_le]
    refine coe_le_biInf' fun q hq => ?_
    rw [EReal.neg_le]
    exact sanov_local hG hq
  upper_bound F hF := limsup_le_of_pow_mul_exp fun _ hn _ ha =>
    empiricalLaw_closed_le hn hF.measurableSet ha

/-- **Sanov's theorem** (Sanov 1957; Dembo and Zeitouni, Theorem 2.1.10) for an independent sequence
of letters of law `P`. -/
theorem hasLDP_sanov {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → A}
    (hind : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) :
    HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹)
      (fun n => μ.map fun ω a =>
        (∑ i ∈ Finset.range n, ({a} : Set A).indicator (fun _ => (1 : ℝ)) (X i ω)) / n)
      (relEntropyRate P) := by
  have hμ := hind.isProbabilityMeasure
  have hP : IsProbabilityMeasure P := (hX 0).map_eq ▸ inferInstance
  simp only [map_freq_eq_empiricalLaw hind hX]
  exact hasLDP_empiricalLaw P

/-- The mean of `f` under the frequencies of a word has the law of the mean of independent copies of
`f`. -/
theorem map_sum_mul_empiricalLaw [IsProbabilityMeasure P] (f : A → ℝ) (n : ℕ) :
    (empiricalLaw P n).map (fun q => ∑ a, q a * f a) = meanLaw (P.map f) n := by
  have hf : Measurable f := measurable_of_finite _
  rw [empiricalLaw, Measure.map_map (by fun_prop) measurable_empiricalFreq, meanLaw]
  have h1 : (Measure.pi fun _ : Fin n => P.map f) =
      (Measure.pi fun _ : Fin n => P).map fun w i => f (w i) :=
    (Measure.pi_map_pi fun _ => hf.aemeasurable).symm
  rw [h1, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext w
  exact sum_empiricalFreq_mul w f

/-- **Cramér's rate from Sanov's theorem**: the Cramér rate of `f : A → ℝ` at `x` is the least
relative entropy, with respect to `P`, of a probability vector under which `f` has mean `x`. It
follows from the contraction principle and the uniqueness of the rate. -/
theorem contractedRate_relEntropyRate [IsProbabilityMeasure P] (f : A → ℝ) (x : ℝ) :
    contractedRate (fun q : A → ℝ => ∑ a, q a * f a) (relEntropyRate P) x =
      (cramerRate f P x).toENNReal := by
  have hf : Measurable f := measurable_of_finite _
  have h1 := (hasLDP_empiricalLaw P).map (isGoodRate_relEntropyRate P)
    (f := fun q : A → ℝ => ∑ a, q a * f a) (by fun_prop)
  simp only [map_sum_mul_empiricalLaw] at h1
  have h2 := hasLDP_meanLaw (ν := P.map f) fun t =>
    (integrable_map_measure (by fun_prop) hf.aemeasurable).2 .of_finite
  rw [congr_fun (h1.unique h2) x, cramerRate_of_hasLaw (X := f) (ν := P.map f)
    ⟨hf.aemeasurable, rfl⟩]

end sanov

end SKEFTHawking.LDP
