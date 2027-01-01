/-
Copyright (c) 2027 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in docs/references/lattice-gauge-dobrushin/LICENSE.
-/
import SKEFTHawking.LDP.Principle

/-!
# Cramér's theorem on the real line

For independent copies of a real random variable all of whose exponential moments are finite, the
means satisfy the full large deviation principle `HasLDP` at speed `n`, with rate the Legendre
transform `cramerRate` of the cumulant generating function. The closed-set half is `cramer_limsup`
of `SKEFTHawking.LDP.Principle`; the open-set half is proved here.

## Main results

* `cramer_liminf`, `hasLDP_cramer`: the open-set half, and the full principle, for an independent
  sequence; `hasLDP_meanLaw`: the same for a law `ν` on `ℝ` and its product measures.
* `cramer_ball_ge`: the change of measure behind it, with explicit constants, at every `n ≥ 1`.
* `exists_deriv_cgf_eq`: the tilt with prescribed mean exists at every point that the variable
  exceeds, and stays below, with positive probability.
* `cramerRate_eq_neg_log_of_le`, `cramerRate_eq_neg_log_of_ge`: at an end point of the support, and
  beyond it, the rate is `-log P(X = x)`.
* `cramerRate_coinLaw`, `hasLDP_fair_coin`: the rate of a coin, finite on `[0, 1]` and `∞`
  elsewhere.

## Proof

For a point with mass on both sides, `cgf t - t x` tends to `∞` at both ends, so it has a minimum
`t`, where `cgf' t = x`. The sum `S` of the `n` copies is tilted by `exp (t S)` on the original
probability space; the first two derivatives of its cumulant generating function give mean and
variance, and Chebyshev's inequality applies. For a point with no mass on one side, the rate is
`-log P(X = x)` by dominated convergence, and `P(X = x) ^ n` is the probability that all copies
equal `x`. This covers constant variables, half lines and missing end point atoms.

## Sources

* H. Cramér, Actualités Sci. Indust. 736, 5 (1938); H. Chernoff, Ann. Math. Statist. 23, 493 (1952).
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer 1998,
  Theorem 2.2.3. The theorem there has no assumption on exponential moments. Here they are all
  assumed finite, which makes truncation unnecessary.

The result is classical. `HasLDP` and its source are described in `SKEFTHawking.LDP.Principle`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

noncomputable section

namespace SKEFTHawking.LDP

section single
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- If every exponential moment is finite, every real number is interior to the exponential
integrability set. -/
theorem mem_interior_integrableExpSet (hexp : ∀ t, Integrable (fun ω => exp (t * X ω)) μ) (t : ℝ) :
    t ∈ interior (integrableExpSet X μ) := by
  have h : integrableExpSet X μ = univ := eq_univ_of_forall hexp
  simp [h]

/-- A variable exceeding `x` with positive probability exceeds some `x + η`, `η > 0`, with positive
probability. -/
theorem exists_pos_measureReal_add_le [IsFiniteMeasure μ] {x : ℝ} (h : μ {ω | x < X ω} ≠ 0) :
    ∃ η > 0, 0 < μ.real {ω | x + η ≤ X ω} := by
  by_contra! hc
  refine h (measure_mono_null (fun ω hω => ?_)
    (measure_iUnion_null (s := fun k : ℕ => {ω | x + 1 / ((k : ℝ) + 1) ≤ X ω}) fun k => ?_))
  · have hω' : (0 : ℝ) < X ω - x := sub_pos.2 hω
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hω'
    exact mem_iUnion.2 ⟨k, by simp only [mem_ofPred_eq]; linarith⟩
  · exact (measureReal_eq_zero_iff).1 (le_antisymm (hc _ (by positivity)) measureReal_nonneg)

/-- If `X` exceeds `x` with positive probability, `cgf t - t x` tends to `∞` as `t → ∞`. -/
theorem tendsto_cgf_sub_atTop [IsProbabilityMeasure μ]
    (hexp : ∀ t, Integrable (fun ω => exp (t * X ω)) μ) {x : ℝ} (h : μ {ω | x < X ω} ≠ 0) :
    Tendsto (fun t => cgf X μ t - t * x) atTop atTop := by
  obtain ⟨η, hη, hp⟩ := exists_pos_measureReal_add_le h
  have h1 : Tendsto (fun t : ℝ => Real.log (μ.real {ω | x + η ≤ X ω}) + t * η) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hη)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h2 := measure_ge_le_exp_cgf (μ := μ) (X := X) (x + η) ht (hexp t)
  have h3 := (Real.log_le_iff_le_exp hp).2 h2
  linarith

/-- **Existence of the tilt**: if `X` takes values on both sides of `x` with positive probability,
some `t` has `cgf' t = x`. It is a minimum of `cgf t - t x`. -/
theorem exists_deriv_cgf_eq [IsProbabilityMeasure μ]
    (hexp : ∀ t, Integrable (fun ω => exp (t * X ω)) μ) {x : ℝ} (h1 : μ {ω | x < X ω} ≠ 0)
    (h2 : μ {ω | X ω < x} ≠ 0) : ∃ t, deriv (cgf X μ) t = x := by
  have hd (t : ℝ) : DifferentiableAt ℝ (cgf X μ) t :=
    (analyticAt_cgf (mem_interior_integrableExpSet hexp t)).differentiableAt
  have hg : Continuous fun t => cgf X μ t - t * x :=
    (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).sub (by fun_prop)
  have hneg : Tendsto (fun t => cgf X μ t - t * x) atBot atTop := by
    have h3 := tendsto_cgf_sub_atTop (X := -X) (μ := μ) (x := -x)
      (fun t => by simpa using hexp (-t)) (by simpa using h2)
    refine (h3.comp tendsto_neg_atBot_atTop).congr fun t => ?_
    simp only [Function.comp, cgf_neg, neg_neg]
    ring
  obtain ⟨t, ht⟩ := hg.exists_forall_le
    (by rw [cocompact_eq_atBot_atTop]; exact hneg.sup (tendsto_cgf_sub_atTop hexp h1))
  refine ⟨t, ?_⟩
  have h3 := (show IsLocalMin (fun t => cgf X μ t - t * x) t from .of_forall ht).deriv_eq_zero
  rw [deriv_fun_sub (hd t) (by fun_prop)] at h3
  simp at h3
  linarith

/-- The Cramér rate is at most `-log P(X = x)`. -/
theorem cramerRate_le_neg_log [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (x : ℝ) :
    cramerRate X μ x ≤ -ENNReal.log (μ {ω | X ω = x}) := by
  refine iSup₂_le fun t ht => ?_
  rw [EReal.le_neg]
  have hpt : μ {ω | X ω = x} ≤ ENNReal.ofReal (exp (cgf X μ t - t * x)) := by
    have hle : ENNReal.ofReal (exp (t * x)) * μ {ω | X ω = x} ≤
        ∫⁻ ω, ENNReal.ofReal (exp (t * X ω)) ∂μ := by
      refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (by fun_prop) (ENNReal.ofReal (exp (t * x))))
      gcongr with ω
      intro hω
      rw [hω]
    rw [← ofReal_integral_eq_lintegral_ofReal ht (.of_forall fun _ => (exp_pos _).le),
      show ∫ ω, exp (t * X ω) ∂μ = exp (cgf X μ t) from (exp_cgf ht).symm] at hle
    rw [exp_sub, ENNReal.ofReal_div_of_pos (exp_pos _),
      ENNReal.le_div_iff_mul_le (.inl (by simp [exp_pos])) (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hle
  refine (ENNReal.log_monotone hpt).trans (le_of_eq ?_)
  rw [ENNReal.log_ofReal_of_pos (exp_pos _), Real.log_exp, ← EReal.coe_neg]
  congr 1; ring

/-- **The rate at the left end of the support.** If `X ≥ x` almost surely, the Cramér rate at `x` is
`-log P(X = x)`, which is `∞` when `x` is not an atom. This includes points strictly to the left of
the support, and constant variables. -/
theorem cramerRate_eq_neg_log_of_le [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hexp : ∀ t, Integrable (fun ω => exp (t * X ω)) μ) {x : ℝ} (h : ∀ᵐ ω ∂μ, x ≤ X ω) :
    cramerRate X μ x = -ENNReal.log (μ {ω | X ω = x}) := by
  refine le_antisymm (cramerRate_le_neg_log hX x) ?_
  rw [EReal.neg_le]
  have hlim : Tendsto (fun k : ℕ => ∫⁻ ω, ENNReal.ofReal (exp (-(k : ℝ) * (X ω - x))) ∂μ) atTop
      (𝓝 (∫⁻ ω, {ω | X ω = x}.indicator 1 ω ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun k => by fun_prop)
      (fun k => ?_) (by simp) ?_
    · filter_upwards [h] with ω hω
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (exp_le_one_iff.2 ?_)
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    · filter_upwards [h] with ω hω
      rcases hω.eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [indicator_of_notMem (by simpa using h0.ne'), ← ENNReal.ofReal_zero]
        refine (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_exp_atBot.comp ?_)
        simp_rw [neg_mul]
        exact tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 h0))
  have hnull : NullMeasurableSet {ω | X ω = x} μ := hX.nullMeasurableSet_preimage
    (measurableSet_singleton x)
  rw [lintegral_indicator_one₀ hnull] at hlim
  refine ge_of_tendsto' ((ENNReal.continuous_log.tendsto _).comp hlim) fun k => ?_
  rw [EReal.neg_le]
  refine le_iSup₂_of_le (-(k : ℝ)) (hexp _) (le_of_eq ?_)
  have hint : Integrable (fun ω => exp (-(k : ℝ) * (X ω - x))) μ := by
    have := (hexp (-(k : ℝ))).mul_const (exp (k * x))
    refine this.congr (.of_forall fun ω => ?_)
    simp only [← exp_add]; congr 1; ring
  have e : ∫ ω, exp (-(k : ℝ) * (X ω - x)) ∂μ = exp (cgf X μ (-k) + k * x) := by
    rw [exp_add, exp_cgf (hexp _), mgf, ← integral_mul_const]
    congr 1; ext ω; rw [← exp_add]; congr 1; ring
  simp only [Function.comp]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => (exp_pos _).le), e,
    ENNReal.log_ofReal_of_pos (exp_pos _), Real.log_exp, ← EReal.coe_neg]
  congr 1; ring

/-- **The rate at the right end of the support**, by reflection. -/
theorem cramerRate_eq_neg_log_of_ge [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hexp : ∀ t, Integrable (fun ω => exp (t * X ω)) μ) {x : ℝ} (h : ∀ᵐ ω ∂μ, X ω ≤ x) :
    cramerRate X μ x = -ENNReal.log (μ {ω | X ω = x}) := by
  have h1 := cramerRate_eq_neg_log_of_le (X := -X) (x := -x) hX.neg
    (fun t => by simpa using hexp (-t)) (by simpa using h)
  rw [cramerRate_neg] at h1
  simpa using h1

/-- The Cramér rate, as an extended nonnegative function, is lower semicontinuous. -/
theorem lowerSemicontinuous_cramerRate (X : Ω → ℝ) (μ : Measure Ω) :
    LowerSemicontinuous fun x => (cramerRate X μ x).toENNReal := by
  have h : LowerSemicontinuous (cramerRate X μ) := by
    unfold cramerRate
    exact lowerSemicontinuous_biSup fun t _ => Continuous.lowerSemicontinuous
      (continuous_coe_real_ereal.comp (by fun_prop))
  exact EReal.continuous_toENNReal.comp_lowerSemicontinuous h fun _ _ h =>
    EReal.toENNReal_le_toENNReal h

/-- The Cramér rate depends only on the law of the variable. -/
theorem cramerRate_of_hasLaw {ν : Measure ℝ} (h : HasLaw X ν μ) (x : ℝ) :
    cramerRate X μ x = cramerRate id ν x := by
  have h1 : integrableExpSet id ν = integrableExpSet X μ := by
    ext t
    change Integrable _ _ ↔ Integrable _ _
    rw [← h.map_eq, integrable_map_measure (by fun_prop) h.aemeasurable]
    rfl
  have h2 : cgf id ν = cgf X μ := by
    ext t
    rw [cgf, cgf, ← h.map_eq, mgf_id_map h.aemeasurable]
  rw [cramerRate, cramerRate, h1, h2]

end single

section iid
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Change of measure at finite `n`** (Esscher tilt). If `cgf' t = x`, the mean of `n` copies lies
within `δ` of `x` with probability at least
`exp (-n (t x - cgf t + |t| δ)) (1 - cgf'' t / (n δ²))`. The tilted measure has density
`exp (t S - cgf_S t)` for the sum `S`; under it `S` has mean `n x` and variance `n cgf'' t`, so
Chebyshev's inequality applies. The bound says something only if `n δ² > cgf'' t`. -/
theorem cramer_ball_ge [IsProbabilityMeasure μ] (hind : iIndepFun X μ)
    (hme : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hexp : ∀ t, Integrable (fun ω => exp (t * X 0 ω)) μ) {t x δ : ℝ} (hδ : 0 < δ)
    (ht : deriv (cgf (X 0) μ) t = x) {n : ℕ} (hn : 0 < n) :
    exp (-(n * (t * x - cgf (X 0) μ t + |t| * δ))) *
        (1 - iteratedDeriv 2 (cgf (X 0) μ) t / (n * δ ^ 2)) ≤
      μ.real {ω | |(∑ i ∈ Finset.range n, X i ω) / n - x| < δ} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, X i ω with hS
  have hS' : S = ∑ i ∈ Finset.range n, X i := by ext; simp [hS]
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun i _ => hme i
  have hi (s : ℝ) (i : ℕ) : Integrable (fun ω => exp (s * X i ω)) μ :=
    ((hid i).comp (u := fun y => exp (s * y)) (by fun_prop)).integrable_iff.2 (hexp s)
  have hSexp (s : ℝ) : Integrable (fun ω => exp (s * S ω)) μ := by
    rw [hS']; exact hind.integrable_exp_mul_sum hme fun i _ => hi s i
  have hcgf : cgf S μ = fun s => n * cgf (X 0) μ s := by
    ext s
    rw [hS', hind.cgf_sum₀ (fun i => (hme i).aemeasurable) fun i _ => hi s i]
    have hc : ∀ i, cgf (X i) μ s = cgf (X 0) μ s := fun i => by
      simp only [cgf, mgf_congr_of_identDistrib _ _ (hid i)]
    simp [hc]
  have hint := mem_interior_integrableExpSet hSexp t
  set Q := μ.tilted (t * S ·) with hQ
  have hQp : IsProbabilityMeasure Q := isProbabilityMeasure_tilted (hSexp t)
  have hmean : Q[S] = n * x := by
    rw [hQ, integral_tilted_mul_self hint, hcgf, deriv_const_mul_field, ht]
  have hvar : Var[S; Q] = n * iteratedDeriv 2 (cgf (X 0) μ) t := by
    rw [hQ, variance_tilted_mul hint, hcgf, iteratedDeriv_const_mul_field]
  have hcheb := meas_ge_le_variance_div_sq (memLp_tilted_mul hint 2) (c := n * δ) (by positivity)
  rw [← hQ, hmean, hvar] at hcheb
  set A := {ω | |S ω / n - x| < δ} with hA
  have hAm : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hAc : Aᶜ = {ω | n * δ ≤ |S ω - n * x|} := by
    ext ω
    simp only [hA, mem_compl_iff, mem_ofPred_eq, not_lt]
    rw [show S ω - n * x = n * (S ω / n - x) by field_simp, abs_mul, abs_of_pos hn',
      mul_le_mul_iff_right₀ hn']
  have hv0 : 0 ≤ iteratedDeriv 2 (cgf (X 0) μ) t := by
    have := variance_nonneg S Q
    rw [hvar] at this
    exact nonneg_of_mul_nonneg_right this hn'
  have hQA : 1 - iteratedDeriv 2 (cgf (X 0) μ) t / (n * δ ^ 2) ≤ Q.real A := by
    have h1 : Q.real Aᶜ ≤ iteratedDeriv 2 (cgf (X 0) μ) t / (n * δ ^ 2) := by
      rw [hAc]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hcheb.trans (le_of_eq ?_))
      congr 1; field_simp
    rw [probReal_compl_eq_one_sub hAm] at h1
    linarith
  have hchange : Q.real A ≤ exp (n * (t * x - cgf (X 0) μ t + |t| * δ)) * μ.real A := by
    have h1 : Q A ≤ ENNReal.ofReal (exp (n * (t * x - cgf (X 0) μ t + |t| * δ))) * μ A := by
      rw [hQ, tilted_mul_apply_cgf' hAm (hSexp t), ← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal
        (exp_le_exp.2 ?_)
      have h2 : t * (S ω / n - x) ≤ |t| * δ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_of_lt hω) (abs_nonneg _)
      have h3 : t * S ω = n * (t * (S ω / n)) := by field_simp
      rw [hcgf, h3]
      simp only [← mul_sub]
      gcongr
      linarith
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at h2
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact hQA.trans hchange

/-- All `n` copies can take the same value: `P(X = x) ^ n ≤ P(mean = x)`. -/
theorem measure_eq_pow_le (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (x : ℝ) {n : ℕ} (hn : 0 < n) :
    μ {ω | X 0 ω = x} ^ n ≤ μ {ω | (∑ i ∈ Finset.range n, X i ω) / n = x} := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 := hind.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun _ => {x})
    fun _ _ => measurableSet_singleton x
  have h2 (i : ℕ) : μ (X i ⁻¹' {x}) = μ {ω | X 0 ω = x} :=
    (hid i).measure_mem_eq (measurableSet_singleton x)
  simp only [h2, Finset.prod_const, Finset.card_range] at h1
  rw [← h1]
  refine measure_mono fun ω hω => ?_
  have h3 : ∀ i ∈ Finset.range n, X i ω = x := fun i hi => by simpa using mem_iInter₂.1 hω i hi
  simp only [mem_ofPred_eq, Finset.sum_congr rfl h3]
  simp [hn']

/-- **Local lower bound**: around every real `x`, the mean of `n` copies has asymptotic exponential
rate of decay at most the Cramér rate at `x`. -/
theorem cramer_local [IsProbabilityMeasure μ] (hind : iIndepFun X μ)
    (hme : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hexp : ∀ t, Integrable (fun ω => exp (t * X 0 ω)) μ) {G : Set ℝ} (hG : IsOpen G) {x : ℝ}
    (hx : x ∈ G) :
    -cramerRate (X 0) μ x ≤ liminf (fun n : ℕ => ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (μ.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) G)) atTop := by
  have hmean (n : ℕ) : Measurable fun ω => (∑ i ∈ Finset.range n, X i ω) / n :=
    (Finset.measurable_fun_sum _ fun i _ => hme i).div_const _
  -- an end point of the support, or a point outside it
  have hend (h : cramerRate (X 0) μ x = -ENNReal.log (μ {ω | X 0 ω = x})) :
      -cramerRate (X 0) μ x ≤ liminf (fun n : ℕ => ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (μ.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) G)) atTop := by
    rw [h, neg_neg]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h1 : μ {ω | X 0 ω = x} ^ n ≤ μ.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) G := by
      rw [Measure.map_apply (hmean n) hG.measurableSet]
      exact (measure_eq_pow_le hind hid x hn).trans (measure_mono fun ω hω => by
        rw [mem_preimage, show _ = x from hω]; exact hx)
    refine le_trans (le_of_eq ?_) (mul_log_mono _ h1)
    rw [ENNReal.log_pow, ← mul_assoc, show ((n : ℕ) : EReal) = ((n : ℝ) : EReal) from rfl,
      ← EReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel₀ hn', EReal.coe_one,
      one_mul]
  by_cases hr : μ {ω | x < X 0 ω} = 0
  · exact hend (cramerRate_eq_neg_log_of_ge (hme 0).aemeasurable hexp
      (by simpa [ae_iff] using hr))
  by_cases hl : μ {ω | X 0 ω < x} = 0
  · exact hend (cramerRate_eq_neg_log_of_le (hme 0).aemeasurable hexp
      (by simpa [ae_iff] using hl))
  -- a point with mass on both sides
  obtain ⟨t, ht⟩ := exists_deriv_cgf_eq hexp hr hl
  have hI : -cramerRate (X 0) μ x ≤ ((-(t * x - cgf (X 0) μ t) : ℝ) : EReal) := by
    rw [EReal.coe_neg, EReal.neg_le_neg_iff]
    exact le_iSup₂_of_le t (hexp t) le_rfl
  refine hI.trans ?_
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (hG.mem_nhds hx)
  have hlim : Tendsto (fun δ : ℝ => ((-(t * x - cgf (X 0) μ t + |t| * δ) : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((-(t * x - cgf (X 0) μ t) : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have : Continuous fun δ : ℝ => -(t * x - cgf (X 0) μ t + |t| * δ) := by fun_prop
    simpa using this.tendsto 0
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  set a := t * x - cgf (X 0) μ t + |t| * δ with ha
  have hlim2 : Tendsto (fun n : ℕ => ((-a - (n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal)) atTop
      (𝓝 ((-a : ℝ) : EReal)) := by
    have h1 := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log 2)).const_sub (-a)
    rw [zero_mul, sub_zero] at h1
    exact (continuous_coe_real_ereal.tendsto _).comp h1
  have hhalf : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) < 1 - iteratedDeriv 2 (cgf (X 0) μ) t / (n * δ ^ 2) := by
    have h1 : Tendsto (fun n : ℕ => 1 - iteratedDeriv 2 (cgf (X 0) μ) t / (n * δ ^ 2)) atTop
        (𝓝 (1 - 0)) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (pow_pos hδ.1 2))).const_sub 1
    exact h1.eventually (lt_mem_nhds (by norm_num))
  rw [← hlim2.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop 0, hhalf] with n hn hnh
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : ENNReal.ofReal (exp (-(n * a)) * (1 / 2)) ≤
      μ.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) G := by
    rw [Measure.map_apply (hmean n) hG.measurableSet]
    refine le_trans ?_ (measure_mono (s := {ω | |(∑ i ∈ Finset.range n, X i ω) / n - x| < δ})
      fun ω hω => hball (Metric.ball_subset_ball hδ.2.le (by simpa [Real.dist_eq] using hω)))
    refine ENNReal.ofReal_le_of_le_toReal
      (le_trans ?_ (cramer_ball_ge hind hme hid hexp hδ.1 ht hn))
    gcongr
  refine le_trans (le_of_eq ?_) (mul_log_mono _ h1)
  rw [ENNReal.log_ofReal_of_pos (by positivity), ← EReal.coe_mul, EReal.coe_eq_coe_iff,
    Real.log_mul (exp_pos _).ne' (by norm_num), Real.log_exp, NNReal.coe_inv, NNReal.coe_natCast,
    one_div, Real.log_inv]
  field_simp
  ring

/-- **Cramér's theorem, open sets** (Cramér 1938, Chernoff 1952; Dembo and Zeitouni, Theorem 2.2.3).
If all exponential moments are finite, the probability that the mean of `n` copies lies in the open
set `G` decays at exponential rate at most `inf_G I`. -/
theorem cramer_liminf [IsProbabilityMeasure μ] (hind : iIndepFun X μ)
    (hme : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hexp : ∀ t, Integrable (fun ω => exp (t * X 0 ω)) μ) {G : Set ℝ} (hG : IsOpen G) :
    -((⨅ x ∈ G, (cramerRate (X 0) μ x).toENNReal : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ => ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (μ.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) G)) atTop := by
  rw [EReal.neg_le]
  refine coe_le_biInf' fun x hx => ?_
  rw [EReal.neg_le, EReal.coe_toENNReal (cramerRate_nonneg _ _)]
  exact cramer_local hind hme hid hexp hG hx

/-- **Cramér's theorem** (Dembo and Zeitouni, Theorem 2.2.3, for variables with finite exponential
moments): the means of independent copies satisfy the large deviation principle at speed `n`, and
the rate is the Legendre transform of the cumulant generating function. By `HasLDP.unique` it is the
only rate. Constant variables are allowed. -/
theorem hasLDP_cramer [IsProbabilityMeasure μ] (hind : iIndepFun X μ)
    (hme : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hexp : ∀ t, Integrable (fun ω => exp (t * X 0 ω)) μ) :
    HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹)
      (fun n => μ.map fun ω => (∑ i ∈ Finset.range n, X i ω) / n)
      (fun x => (cramerRate (X 0) μ x).toENNReal) where
  lowerSemicontinuous := lowerSemicontinuous_cramerRate _ _
  lower_bound _ hG := cramer_liminf hind hme hid hexp hG
  upper_bound _ hF := cramer_limsup hind hme hid
    (integrable_of_mem_interior_integrableExpSet (mem_interior_integrableExpSet hexp 0)) hF

end iid

section law

/-- The law of the mean of `n` independent copies of a real variable of law `ν`, from the product
measure. For `n = 0` it is the point mass at `0`. -/
def meanLaw (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n => ν).map fun x => (∑ i, x i) / n

/-- Any independent sequence of law `ν` has means of law `meanLaw ν`. -/
theorem map_mean_eq_meanLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν : Measure ℝ} (hind : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ) (n : ℕ) :
    μ.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) = meanLaw ν n := by
  have hP := hind.isProbabilityMeasure
  have h1 : μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => ν := by
    rw [iIndepFun.map_fun_eq_pi_map (fun i : Fin n => (hX i).aemeasurable)
      (hind.precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective)]
    simp only [(hX _).map_eq]
  rw [meanLaw, ← h1, AEMeasurable.map_map_of_aemeasurable
    (f := fun ω (i : Fin n) => X i ω) (by fun_prop)
    (AEMeasurable.of_eval fun i => (hX i).aemeasurable)]
  congr 1
  ext ω
  simp [Finset.sum_range]

/-- **Cramér's theorem for a law.** If every exponential moment of the probability measure `ν` on
`ℝ` is finite, the laws of the means of `n` independent copies satisfy the large deviation
principle at speed `n` with the Legendre transform of the cumulant generating function of `ν`. -/
theorem hasLDP_meanLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hexp : ∀ t, Integrable (fun x => exp (t * x)) ν) :
    HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) (meanLaw ν)
      (fun x => (cramerRate id ν x).toENNReal) := by
  obtain ⟨Ω, mΩ, P, X, hme, hX, hind, hP⟩ := exists_iid ℕ ν
  have h := hasLDP_cramer hind hme (fun i => ⟨(hX i).aemeasurable, (hX 0).aemeasurable,
    (hX i).map_eq.trans (hX 0).map_eq.symm⟩) fun t => by
      have h1 := hexp t
      rw [← (hX 0).map_eq] at h1
      exact h1.comp_aemeasurable (hX 0).aemeasurable
  simp only [cramerRate_of_hasLaw (hX 0), map_mean_eq_meanLaw hind hX] at h
  exact h

end law

section twoPoint

/-- The law of a coin with values `1`, with probability `p`, and `0`, with probability `1 - p`. -/
def coinLaw (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

variable {p : ℝ}

/-- For `p ∈ [0, 1]` the coin law is a probability measure. -/
theorem isProbabilityMeasure_coinLaw (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (coinLaw p) :=
  ⟨by simp [coinLaw, ← ENNReal.ofReal_add (sub_nonneg.2 h1) h0]⟩

/-- Every function is integrable for the law of a coin. -/
theorem integrable_coinLaw (p : ℝ) (f : ℝ → ℝ) : Integrable f (coinLaw p) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- **The Cramér rate of a coin**: the relative entropy of a coin of bias `x` with respect to the
coin of bias `p`, for `x ∈ [0, 1]`, and `∞` elsewhere. (At the end points `0 * log 0 = 0`.) -/
theorem cramerRate_coinLaw (h0 : 0 < p) (h1 : p < 1) (x : ℝ) :
    cramerRate id (coinLaw p) x = if x ∈ Icc (0 : ℝ) 1 then
      ((x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) : ℝ) : EReal) else ⊤ := by
  have hP := isProbabilityMeasure_coinLaw h0.le h1.le
  have hq : 0 < 1 - p := sub_pos.2 h1
  have hint (t : ℝ) : Integrable (fun y => exp (t * id y)) (coinLaw p) := integrable_coinLaw p _
  have hcgf (t : ℝ) : cgf id (coinLaw p) t = Real.log (1 - p + p * exp t) := by
    rw [cgf, mgf, coinLaw, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp [ENNReal.toReal_ofReal, h0.le, hq.le]
  have hatom (y : ℝ) : coinLaw p {ω | id ω = y} =
      (if 0 = y then ENNReal.ofReal (1 - p) else 0) + if 1 = y then ENNReal.ofReal p else 0 := by
    simp [coinLaw, Measure.dirac_apply' _ (measurableSet_singleton y), indicator_apply]
  have hae (q : ℝ → Prop) (hq0 : q 0) (hq1 : q 1) : ∀ᵐ ω ∂coinLaw p, q ω := by
    rw [coinLaw, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hq0) _,
      Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hq1) _⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [cramerRate_eq_neg_log_of_le aemeasurable_id hint (hae _ hx.le (hx.le.trans zero_le_one)),
      hatom, ite_eq_right hx.ne', ite_eq_right (hx.trans one_pos).ne',
      ite_eq_right fun h => absurd h.1 (not_le.2 hx)]
    simp
  · rw [cramerRate_eq_neg_log_of_le (x := 0) aemeasurable_id hint (hae _ le_rfl zero_le_one),
      hatom]
    simp [ENNReal.log_ofReal_of_pos hq]
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  swap
  · rw [cramerRate_eq_neg_log_of_ge (x := 1) aemeasurable_id hint (hae _ zero_le_one le_rfl),
      hatom]
    simp [ENNReal.log_ofReal_of_pos h0]
  swap
  · rw [cramerRate_eq_neg_log_of_ge aemeasurable_id hint (hae _ (zero_le_one.trans hx1.le) hx1.le),
      hatom, ite_eq_right hx.ne, ite_eq_right hx1.ne,
      ite_eq_right fun h => absurd h.2 (not_le.2 hx1)]
    simp
  have hx' : 0 < 1 - x := sub_pos.2 hx1
  rw [ite_eq_left ⟨hx.le, hx1.le⟩]
  apply le_antisymm
  · refine iSup₂_le fun t _ => EReal.coe_le_coe_iff.2 ?_
    have hc := strictConcaveOn_log_Ioi.concaveOn.2
      (show p * exp t / x ∈ Ioi 0 from by simp only [mem_Ioi]; positivity)
      (show (1 - p) / (1 - x) ∈ Ioi 0 from by simp only [mem_Ioi]; positivity) hx.le hx'.le
      (by ring)
    simp only [smul_eq_mul] at hc
    rw [mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hx'.ne', add_comm (p * exp t),
      Real.log_div (by positivity) hx.ne', Real.log_mul h0.ne' (exp_pos _).ne', Real.log_exp,
      Real.log_div hq.ne' hx'.ne'] at hc
    rw [hcgf, Real.log_div hx.ne' h0.ne', Real.log_div hx'.ne' hq.ne']
    linarith
  · refine le_iSup₂_of_le (Real.log (x * (1 - p) / (p * (1 - x)))) (hint _)
      (EReal.coe_le_coe_iff.2 (le_of_eq ?_))
    have e : 1 - p + p * (x * (1 - p) / (p * (1 - x))) = (1 - p) / (1 - x) := by
      field_simp; ring
    rw [hcgf, exp_log (by positivity), e, Real.log_div (mul_pos hx hq).ne' (mul_pos h0 hx').ne',
      Real.log_mul hx.ne' hq.ne', Real.log_mul h0.ne' hx'.ne', Real.log_div hx.ne' h0.ne',
      Real.log_div hx'.ne' hq.ne', Real.log_div hq.ne' hx'.ne']
    ring

/-- **Large deviations of a fair coin**: the frequency of heads in `n` tosses satisfies the large
deviation principle with rate `log 2 - H(x)` on `[0, 1]`, `H` the binary entropy, and `∞` elsewhere.
The rate jumps from `log 2` to `∞` at `0` and `1`; no tilt has its mean at these two points. -/
theorem hasLDP_fair_coin :
    HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) (meanLaw (coinLaw (1 / 2)))
      (fun x => if x ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (Real.log 2 - binEntropy x) else ∞) := by
  have hP := isProbabilityMeasure_coinLaw (p := 1 / 2) (by norm_num) (by norm_num)
  have h := hasLDP_meanLaw (ν := coinLaw (1 / 2)) fun t => integrable_coinLaw _ _
  convert h using 2 with x
  rw [cramerRate_coinLaw (by norm_num) (by norm_num)]
  split_ifs with hx
  · have e (y : ℝ) : y * Real.log (y / (1 / 2)) = y * Real.log y + y * Real.log 2 := by
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · rw [div_div_eq_mul_div, div_one, Real.log_mul hy two_ne_zero]; ring
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, e, e,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe, binEntropy]
    congr 1
    simp only [Real.log_inv]
    ring
  · simp

end twoPoint
end SKEFTHawking.LDP
