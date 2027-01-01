import SKEFTHawking.Detection.ShotNoise

/-!
# A finite Poisson arrival source and Campbell's mean and variance

This file constructs one probability law for a Poisson number of independent arrivals and derives
the first two moments of its filtered output. The formulas are Campbell's theorem (Campbell 1909).
They are standard and no novelty is claimed.

## The source

An outcome is a count `n` together with `n` events in a space `E`, that is, a point of
`Σ n, (Fin n → E)`. Under `poissonArrivalLaw L ν` the count is Poisson with mean `L` and, given the
count, the events are independent with law `ν`. For `f : E → ℝ` the output is
`arrivalSum f (n, u) = ∑ i, f (u i)`.

## Main results

* `isProbabilityMeasure_poissonArrivalLaw`, `poissonArrivalLaw_count`: the source is a probability
  law and its count is Poisson.
* `integral_arrivalSum`, `covariance_arrivalSum`, `variance_arrivalSum`: Campbell's formulas
  `E X_f = L ∫ f`, `Cov(X_f, X_g) = L ∫ f g`, `Var X_f = L ∫ f²`.
* `integral_windowArrivalLaw`, `variance_windowArrivalLaw`,
  `variance_windowArrivalLaw_oneSided`: uniform arrival times on `(0, T]` at rate `lam`.
* `integral_markedArrivalLaw`, `covariance_markedArrivalLaw`, `variance_markedArrivalLaw`:
  independent marks `g` give the one-sided density `S₀ = 2 lam E[g²]`.
* `integral_signedArrivalLaw`, `variance_signedArrivalLaw`, `exists_signedArrivalLaw_psd`: marks
  `±a` with equal odds give mean zero and `S₀ = 2 lam a²`, so every `S₀ > 0` occurs.
* `moments_photonArrivalLaw`: energy `E_ph` per arrival at rate `P / E_ph` gives the density
  `shotPSD E_ph P`.
* `exp_neg_le_arrivalSum_eq_zero`, `arrivalSum_threshold_le`, `arrivalSum_threshold_le_half`,
  `signedArrivalLaw_threshold_bounds`, `signedArrivalLaw_threshold_lt_gaussian`: the second moments
  do not give Gaussian error probabilities.
* `windowArrivalLaw_three_one`: a concrete source.

## Scope

* The window is finite. This is not a stationary process on the line, and no spectral theorem is
  used or proved. "One-sided density `S₀`" means the constant in `Var = (S₀ / 2) ∫ h²`.
* Filters are deterministic. The mean formulas assume an integrable filter. The covariance and
  variance formulas assume a square integrable one, except where stated. The mean formula holds
  formally for every filter (`integral_windowArrivalLaw_of_any`): if the filter is not integrable
  both sides are 0 by Lean's conventions.
* The predicates `IsShotFilteredMoments` and `IsWhiteFilteredVariance` quantify over every function
  `h : ℝ → ℝ`, including nonmeasurable ones. This file does not prove them for this source. They
  are not expected to hold for this source at every nonmeasurable `h`, so they need at least a
  restriction to filters that are almost everywhere strongly measurable on the window. For
  measurable filters that are not square integrable, both sides of the variance formula are 0 by
  Lean's conventions, and the formula is proved in that case too
  (`variance_windowArrivalLaw_of_aestronglyMeasurable`). There it says nothing physical, since the
  true second moment is infinite when `lam > 0`.
* Only arrival noise is constructed. Thermal and resistor noise remain assumptions wherever they
  are used.
-/

namespace SKEFTHawking.Detection

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

/-! ## The source -/

section Source

variable {E : Type*} [MeasurableSpace E]

/-- A finite arrival record: a count `n` and `n` events in `E`. -/
abbrev ArrivalConfig (E : Type*) : Type _ := Σ n : ℕ, (Fin n → E)

/-- The record with `n` arrivals `u`. -/
def arrivalMk (n : ℕ) (u : Fin n → E) : ArrivalConfig E := ⟨n, u⟩

/-- The law of a Poisson number (mean `L`) of independent events with law `ν`: the mixture over the
count `n` of the `n`-fold product laws. -/
noncomputable def poissonArrivalLaw (L : ℝ≥0) (ν : Measure E) : Measure (ArrivalConfig E) :=
  Measure.sum fun n : ℕ =>
    poissonMeasure L {n} • (Measure.pi fun _ : Fin n => ν).map (arrivalMk n)

/-- The filtered output: the sum of `f` over the arrivals. -/
def arrivalSum (f : E → ℝ) (ω : ArrivalConfig E) : ℝ := ∑ i, f (ω.2 i)

theorem measurableEmbedding_arrivalMk (n : ℕ) :
    MeasurableEmbedding (arrivalMk n : (Fin n → E) → ArrivalConfig E) := by
  have hinj : Function.Injective (arrivalMk n : (Fin n → E) → ArrivalConfig E) := by
    intro u v h
    simpa [arrivalMk] using h
  refine ⟨hinj, ?_, ?_⟩
  · exact Measurable.of_le_map (iInf_le _ n)
  · intro s hs
    refine MeasurableSpace.measurableSet_iInf.2 fun m => ?_
    change MeasurableSet ((arrivalMk m : (Fin m → E) → ArrivalConfig E) ⁻¹' (arrivalMk n '' s))
    by_cases h : m = n
    · subst h
      rwa [Set.preimage_image_eq _ hinj]
    · convert MeasurableSet.empty
      ext u
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, _, hx⟩
      exact h (congrArg Sigma.fst hx).symm

/-- The count is a measurable function of the record. -/
theorem measurable_arrivalCount : Measurable (fun ω : ArrivalConfig E => ω.1) := by
  intro s _
  refine MeasurableSpace.measurableSet_iInf.2 fun m => ?_
  change MeasurableSet {_u : Fin m → E | m ∈ s}
  exact MeasurableSet.const _

/-- The output of a measurable filter is measurable. -/
theorem measurable_arrivalSum {f : E → ℝ} (hf : Measurable f) : Measurable (arrivalSum f) := by
  intro s hs
  refine MeasurableSpace.measurableSet_iInf.2 fun m => ?_
  change MeasurableSet ((fun u : Fin m → E => ∑ i, f (u i)) ⁻¹' s)
  exact (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)) hs

variable (L : ℝ≥0) (ν : Measure E) [IsProbabilityMeasure ν]

/-- **The count of the source is Poisson with mean `L`.** -/
theorem poissonArrivalLaw_count (s : Set ℕ) :
    poissonArrivalLaw L ν {ω | ω.1 ∈ s} = poissonMeasure L s := by
  have hs : MeasurableSet {ω : ArrivalConfig E | ω.1 ∈ s} :=
    measurable_arrivalCount (MeasurableSet.of_discrete (s := s))
  rw [poissonArrivalLaw, Measure.sum_apply _ hs,
    ← Measure.tsum_indicator_apply_singleton (poissonMeasure L) s MeasurableSet.of_discrete]
  refine tsum_congr fun n => ?_
  rw [_root_.smul_apply, (measurableEmbedding_arrivalMk n).map_apply, smul_eq_mul]
  by_cases hn : n ∈ s
  · have : (arrivalMk n : (Fin n → E) → ArrivalConfig E) ⁻¹' {ω | ω.1 ∈ s} = Set.univ := by
      ext u; simpa [arrivalMk] using hn
    rw [this, measure_univ, mul_one, Set.indicator_of_mem hn]
  · have : (arrivalMk n : (Fin n → E) → ArrivalConfig E) ⁻¹' {ω | ω.1 ∈ s} = ∅ := by
      ext u; simpa [arrivalMk] using hn
    rw [this, measure_empty, mul_zero, Set.indicator_of_notMem hn]

/-- **The source is a probability measure.** -/
instance isProbabilityMeasure_poissonArrivalLaw :
    IsProbabilityMeasure (poissonArrivalLaw L ν) := by
  refine ⟨?_⟩
  have h := poissonArrivalLaw_count L ν Set.univ
  simpa using h

variable {L ν}

/-- The output of an almost everywhere strongly measurable filter is almost everywhere strongly
measurable. -/
theorem aestronglyMeasurable_arrivalSum {f : E → ℝ} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (arrivalSum f) (poissonArrivalLaw L ν) := by
  refine AEStronglyMeasurable.sum_measure fun n => ?_
  refine AEStronglyMeasurable.smul_measure ?_ _
  rw [(measurableEmbedding_arrivalMk n).aestronglyMeasurable_map_iff]
  change AEStronglyMeasurable (fun u : Fin n → E => ∑ i, f (u i)) _
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => ν) i)

omit [IsProbabilityMeasure ν] in
/-- Integrability over the source from integrability at each count and a summable bound. -/
theorem integrable_poissonArrivalLaw {F : ArrivalConfig E → ℝ}
    (hF : ∀ n, Integrable (fun u => F (arrivalMk n u)) (Measure.pi fun _ : Fin n => ν))
    {b : ℕ → ℝ}
    (hb : ∀ n, ∫ u, ‖F (arrivalMk n u)‖ ∂(Measure.pi fun _ : Fin n => ν) ≤ b n)
    (hs : Summable fun n => (poissonMeasure L).real {n} * b n) :
    Integrable F (poissonArrivalLaw L ν) := by
  refine integrable_sum_measure (fun n => ?_) ?_
  · exact (((measurableEmbedding_arrivalMk n).integrable_map_iff).2 (hF n)).smul_measure
      (measure_ne_top _ _)
  · refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hs
    rw [integral_smul_measure, (measurableEmbedding_arrivalMk n).integral_map, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb n) measureReal_nonneg

omit [IsProbabilityMeasure ν] in
/-- Expectations over the source are Poisson averages of the expectations at fixed count. -/
theorem hasSum_integral_poissonArrivalLaw {F : ArrivalConfig E → ℝ}
    (hF : Integrable F (poissonArrivalLaw L ν)) :
    HasSum (fun n => (poissonMeasure L).real {n}
        * ∫ u, F (arrivalMk n u) ∂(Measure.pi fun _ : Fin n => ν))
      (∫ ω, F ω ∂(poissonArrivalLaw L ν)) := by
  have h := hasSum_integral_measure hF
  refine h.congr_fun fun n => ?_
  rw [integral_smul_measure, (measurableEmbedding_arrivalMk n).integral_map, smul_eq_mul]
  rfl

/-! ## Moments at fixed count -/

theorem integrable_sum_eval {f : E → ℝ} (hf : Integrable f ν) (n : ℕ) :
    Integrable (fun u : Fin n → E => ∑ i, f (u i)) (Measure.pi fun _ : Fin n => ν) :=
  integrable_finsetSum _ fun _ _ => integrable_comp_eval hf

theorem integral_sum_eval {f : E → ℝ} (hf : Integrable f ν) (n : ℕ) :
    ∫ u : Fin n → E, ∑ i, f (u i) ∂(Measure.pi fun _ : Fin n => ν) = n * ∫ x, f x ∂ν := by
  rw [integral_finsetSum _ fun i _ => integrable_comp_eval hf]
  simp [integral_comp_eval (μ := fun _ : Fin n => ν) hf.aestronglyMeasurable]

theorem memLp_eval {f : E → ℝ} (hf : MemLp f 2 ν) {n : ℕ} (i : Fin n) :
    MemLp (fun u : Fin n → E => f (u i)) 2 (Measure.pi fun _ : Fin n => ν) :=
  hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => ν) i)

theorem integrable_sum_eval_mul {f g : E → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (n : ℕ) :
    Integrable (fun u : Fin n → E => (∑ i, f (u i)) * ∑ j, g (u j))
      (Measure.pi fun _ : Fin n => ν) := by
  simp only [Finset.sum_mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (memLp_eval hf i).integrable_mul (memLp_eval hg j)

/-- With `n` independent events the product moment is `n ∫ f g + n (n - 1) ∫ f ∫ g`. -/
theorem integral_sum_eval_mul {f g : E → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (n : ℕ) :
    ∫ u : Fin n → E, (∑ i, f (u i)) * ∑ j, g (u j) ∂(Measure.pi fun _ : Fin n => ν)
      = n * ∫ x, f x * g x ∂ν + (n * ((n : ℝ) - 1)) * ((∫ x, f x ∂ν) * ∫ x, g x ∂ν) := by
  have hint : ∀ i j : Fin n, Integrable (fun u : Fin n → E => f (u i) * g (u j))
      (Measure.pi fun _ : Fin n => ν) := fun i j =>
    (memLp_eval hf i).integrable_mul (memLp_eval hg j)
  have hterm : ∀ i j : Fin n, ∫ u : Fin n → E, f (u i) * g (u j) ∂(Measure.pi fun _ : Fin n => ν)
      = (∫ x, f x ∂ν) * (∫ x, g x ∂ν)
        + if i = j then (∫ x, f x * g x ∂ν) - (∫ x, f x ∂ν) * ∫ x, g x ∂ν else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, integral_comp_eval (μ := fun _ : Fin n => ν) (i := i)
        (f := fun x => f x * g x) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)]
      ring
    · have hind : IndepFun (fun u : Fin n → E => u i) (fun u => u j)
          (Measure.pi fun _ : Fin n => ν) :=
        (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ x => x)
          fun _ => aemeasurable_id).indepFun hij
      have he : ∀ k : Fin n, MeasurePreserving (fun u : Fin n → E => u k)
          (Measure.pi fun _ : Fin n => ν) ν := measurePreserving_eval (fun _ : Fin n => ν)
      have hind' : IndepFun (fun u : Fin n → E => f (u i)) (fun u => g (u j))
          (Measure.pi fun _ : Fin n => ν) :=
        hind.comp₀ (φ := f) (ψ := g) (he i).aemeasurable (he j).aemeasurable
          (by rw [(he i).map_eq]; exact hf.aestronglyMeasurable.aemeasurable)
          (by rw [(he j).map_eq]; exact hg.aestronglyMeasurable.aemeasurable)
      rw [ite_eq_right hij, add_zero, hind'.integral_fun_mul_eq_mul_integral
        (memLp_eval hf i).aestronglyMeasurable (memLp_eval hg j).aestronglyMeasurable,
        integral_comp_eval (μ := fun _ : Fin n => ν) hf.aestronglyMeasurable,
        integral_comp_eval (μ := fun _ : Fin n => ν) hg.aestronglyMeasurable]
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [integral_finsetSum _ fun j _ => hint _ j, hterm, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## Campbell's formulas -/

/-- The output of an integrable filter is integrable. -/
theorem integrable_arrivalSum {f : E → ℝ} (hf : Integrable f ν) :
    Integrable (arrivalSum f) (poissonArrivalLaw L ν) := by
  refine integrable_poissonArrivalLaw (b := fun n => n * ∫ x, ‖f x‖ ∂ν)
    (integrable_sum_eval hf) (fun n => ?_) ?_
  · rw [← integral_sum_eval hf.norm n]
    exact integral_mono (integrable_sum_eval hf n).norm (integrable_sum_eval hf.norm n)
      fun u => norm_sum_le _ _
  · simpa only [mul_assoc] using
      ((hasSum_poissonPMFReal_mul_id L).mul_right (∫ x, ‖f x‖ ∂ν)).summable

/-- **Campbell's mean:** `E X_f = L ∫ f dν` for integrable `f`. -/
theorem integral_arrivalSum {f : E → ℝ} (hf : Integrable f ν) :
    ∫ ω, arrivalSum f ω ∂(poissonArrivalLaw L ν) = L * ∫ x, f x ∂ν := by
  have h := hasSum_integral_poissonArrivalLaw (integrable_arrivalSum (L := L) hf)
  refine h.unique ?_
  refine ((hasSum_poissonPMFReal_mul_id L).mul_right (∫ x, f x ∂ν)).congr_fun fun n => ?_
  rw [mul_assoc, ← integral_sum_eval hf n]
  rfl

theorem hasSum_poisson_productMoment (L : ℝ≥0) (A B : ℝ) :
    HasSum (fun n : ℕ => (poissonMeasure L).real {n} * (n * A + (n * ((n : ℝ) - 1)) * B))
      (L * A + (L : ℝ) ^ 2 * B) := by
  refine (((hasSum_poissonPMFReal_mul_id L).mul_right A).add
    ((hasSum_poissonPMFReal_mul_descFactorial L).mul_right B)).congr_fun fun n => ?_
  ring

/-- The output of a square integrable filter is square integrable. -/
theorem memLp_arrivalSum {f : E → ℝ} (hf : MemLp f 2 ν) :
    MemLp (arrivalSum f) 2 (poissonArrivalLaw L ν) := by
  rw [memLp_two_iff_integrable_sq (aestronglyMeasurable_arrivalSum hf.aestronglyMeasurable)]
  refine integrable_poissonArrivalLaw (fun n => ?_) (fun n => ?_)
    (hasSum_poisson_productMoment L (∫ x, f x * f x ∂ν)
      ((∫ x, f x ∂ν) * ∫ x, f x ∂ν)).summable
  · exact (integrable_sum_eval_mul hf hf n).congr (ae_of_all _ fun u => (sq _).symm)
  · rw [← integral_sum_eval_mul hf hf n]
    refine le_of_eq (integral_congr_ae (ae_of_all _ fun u => ?_))
    change ‖(∑ i, f (u i)) ^ 2‖ = _
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]

/-- **Campbell's covariance:** `Cov(X_f, X_g) = L ∫ f g dν` for square integrable `f` and `g`. -/
theorem covariance_arrivalSum {f g : E → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    cov[arrivalSum f, arrivalSum g; poissonArrivalLaw L ν] = L * ∫ x, f x * g x ∂ν := by
  have hF := memLp_arrivalSum (L := L) hf
  have hG := memLp_arrivalSum (L := L) hg
  have hprod : ∫ ω, (arrivalSum f * arrivalSum g) ω ∂(poissonArrivalLaw L ν)
      = L * ∫ x, f x * g x ∂ν + (L : ℝ) ^ 2 * ((∫ x, f x ∂ν) * ∫ x, g x ∂ν) := by
    refine (hasSum_integral_poissonArrivalLaw (hF.integrable_mul hG)).unique ?_
    refine (hasSum_poisson_productMoment L _ _).congr_fun fun n => ?_
    rw [← integral_sum_eval_mul hf hg n]
    rfl
  rw [covariance_eq_sub hF hG, hprod, integral_arrivalSum (hf.integrable one_le_two),
    integral_arrivalSum (hg.integrable one_le_two)]
  ring

/-- **Campbell's variance:** `Var X_f = L ∫ f² dν` for square integrable `f`. -/
theorem variance_arrivalSum {f : E → ℝ} (hf : MemLp f 2 ν) :
    Var[arrivalSum f; poissonArrivalLaw L ν] = L * ∫ x, f x ^ 2 ∂ν := by
  rw [← covariance_self (memLp_arrivalSum hf).aestronglyMeasurable.aemeasurable,
    covariance_arrivalSum hf hf]
  simp only [sq]

/-- At mean count zero the output vanishes almost surely. -/
theorem arrivalSum_ae_eq_zero (hL : L = 0) (f : E → ℝ) :
    arrivalSum f =ᵐ[poissonArrivalLaw L ν] 0 := by
  have hc := poissonArrivalLaw_count L ν {0}ᶜ
  have hz : poissonMeasure L {0}ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (measurableSet_singleton 0), ← ENNReal.toReal_eq_one_iff,
      ← measureReal_def, poissonMeasure_real_singleton]
    simp [hL]
  rw [hz] at hc
  refine ae_iff.2 (measure_mono_null (t := {ω : ArrivalConfig E | ω.1 ∈ ({0}ᶜ : Set ℕ)})
    (fun ω hω => ?_) hc)
  intro h0
  refine hω ?_
  obtain ⟨n, u⟩ := ω
  obtain rfl : n = 0 := h0
  simp [arrivalSum]

omit [IsProbabilityMeasure ν] in
/-- If the output is in `L^p` and the mean count is not zero, the filter is in `L^p`. This is read
off the records with exactly one arrival. -/
theorem memLp_of_memLp_arrivalSum (hL : L ≠ 0) {f : E → ℝ} {p : ℝ≥0∞}
    (h : MemLp (arrivalSum f) p (poissonArrivalLaw L ν)) : MemLp f p ν := by
  have hc : poissonMeasure L {1} ≠ 0 := by
    intro h0
    have h1 := poissonMeasure_real_singleton L 1
    rw [measureReal_def, h0] at h1
    simp at h1
    exact hL h1
  have h1 := h.mono_measure (Measure.le_sum (fun n : ℕ =>
    poissonMeasure L {n} • (Measure.pi fun _ : Fin n => ν).map (arrivalMk n)) 1)
  have h2 : MemLp (arrivalSum f) p ((Measure.pi fun _ : Fin 1 => ν).map (arrivalMk 1)) := by
    refine h1.of_measure_le_smul (c := (poissonMeasure L {1})⁻¹) (ENNReal.inv_ne_top.2 hc) ?_
    rw [smul_smul, ENNReal.inv_mul_cancel hc (measure_ne_top _ _), one_smul]
  rw [(measurableEmbedding_arrivalMk 1).memLp_map_measure_iff] at h2
  have hp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) E)
      (Measure.pi fun _ : Fin 1 => ν) ν := by
    convert measurePreserving_funUnique ν (Fin 1)
  rw [← hp.map_eq, (MeasurableEquiv.funUnique (Fin 1) E).measurableEmbedding.memLp_map_measure_iff]
  have he : f ∘ MeasurableEquiv.funUnique (Fin 1) E = arrivalSum f ∘ arrivalMk 1 := by
    ext u
    exact (Fin.sum_univ_one fun i => f (u i)).symm
  rwa [he]

/-- **The mean formula for every filter.** If `f` is not integrable, both sides are 0: the integral
of a non-integrable function is 0 in Lean, and at mean count zero the output vanishes almost surely.
The formula then has no physical content. No measurability is
needed, because an integrable output at a positive mean count forces an integrable filter. -/
theorem integral_arrivalSum_of_any (f : E → ℝ) :
    ∫ ω, arrivalSum f ω ∂(poissonArrivalLaw L ν) = L * ∫ x, f x ∂ν := by
  by_cases hf : Integrable f ν
  · exact integral_arrivalSum hf
  rw [integral_undef hf, mul_zero]
  by_cases hL : L = 0
  · rw [integral_eq_zero_of_ae (arrivalSum_ae_eq_zero hL f)]
  · exact integral_undef fun h => hf (memLp_one_iff_integrable.1
      (memLp_of_memLp_arrivalSum hL (memLp_one_iff_integrable.2 h)))

/-- The variance formula for every almost everywhere strongly measurable filter. If `f` is not
square integrable, both sides are 0 (for a positive rate by Lean's conventions for infinite
moments), and the formula has no physical content. -/
theorem variance_arrivalSum_of_aestronglyMeasurable {f : E → ℝ} (hf : AEStronglyMeasurable f ν) :
    Var[arrivalSum f; poissonArrivalLaw L ν] = L * ∫ x, f x ^ 2 ∂ν := by
  by_cases h2 : MemLp f 2 ν
  · exact variance_arrivalSum h2
  rw [integral_undef fun hi => h2 ((memLp_two_iff_integrable_sq hf).2 hi), mul_zero]
  by_cases hL : L = 0
  · rw [variance_congr (arrivalSum_ae_eq_zero hL f)]
    exact variance_zero _
  · rw [variance, evariance_eq_top (aestronglyMeasurable_arrivalSum hf)
      fun h => h2 (memLp_of_memLp_arrivalSum hL h), ENNReal.toReal_top]

end Source

/-! ## Uniform arrival times on a finite window -/

/-- The uniform law of one arrival time on `(0, T]`, meaningful for `0 < T`. -/
noncomputable def windowTimeLaw (T : ℝ) : Measure ℝ := volume[|Set.Ioc 0 T]

theorem isProbabilityMeasure_windowTimeLaw {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (windowTimeLaw T) :=
  cond_isProbabilityMeasure_of_finite (by simpa using hT) (by simp)

theorem integral_windowTimeLaw {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    ∫ t, f t ∂(windowTimeLaw T) = T⁻¹ * ∫ t in (0:ℝ)..T, f t := by
  rw [windowTimeLaw, ProbabilityTheory.cond, integral_smul_measure,
    intervalIntegral.integral_of_le hT.le, Real.volume_Ioc, sub_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hT.le, smul_eq_mul]

theorem memLp_windowTimeLaw {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T))) : MemLp h 2 (windowTimeLaw T) :=
  hh.smul_measure (by simpa using hT)

theorem integrable_windowTimeLaw {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioc 0 T)) : Integrable h (windowTimeLaw T) :=
  Integrable.smul_measure hh (by simpa using hT)

/-- A filter that is almost everywhere strongly measurable on the window and whose square is
interval integrable on `[0, T]` is in `L²` of the window. This is the hypothesis `hh` of the
variance and covariance formulas below. -/
theorem memLp_window_of_sq {T : ℝ} (hT : 0 ≤ T) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 T)))
    (hsq : IntervalIntegrable (fun t => h t ^ 2) volume 0 T) :
    MemLp h 2 (volume.restrict (Set.Ioc 0 T)) :=
  (memLp_two_iff_integrable_sq hm).2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hsq)

/-- Poisson arrivals at rate `lam` with independent uniform times on `(0, T]`: the mean count is
`lam * T`. The definition is meaningful for `0 ≤ lam`, `0 < T`. -/
noncomputable def windowArrivalLaw (lam T : ℝ) : Measure (ArrivalConfig ℝ) :=
  poissonArrivalLaw (lam * T).toNNReal (windowTimeLaw T)

/-- The window source is a probability measure. -/
theorem isProbabilityMeasure_windowArrivalLaw {lam T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (windowArrivalLaw lam T) := by
  have := isProbabilityMeasure_windowTimeLaw hT
  exact isProbabilityMeasure_poissonArrivalLaw _ _

/-- The mean formula on the window for every filter. If `h` is not integrable on the window, both
sides are 0, as in `integral_arrivalSum_of_any`, and the formula has no physical content. -/
theorem integral_windowArrivalLaw_of_any {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) (h : ℝ → ℝ) :
    ∫ ω, arrivalSum h ω ∂(windowArrivalLaw lam T) = lam * ∫ t in (0:ℝ)..T, h t := by
  have := isProbabilityMeasure_windowTimeLaw hT
  rw [windowArrivalLaw, integral_arrivalSum_of_any, integral_windowTimeLaw hT,
    Real.coe_toNNReal _ (mul_nonneg hlam hT.le)]
  field_simp

/-- **Mean of the filtered output on the window:** the output of an integrable filter `h` is
integrable and has mean `lam ∫₀ᵀ h`. -/
theorem integral_windowArrivalLaw {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioc 0 T)) :
    Integrable (arrivalSum h) (windowArrivalLaw lam T) ∧
      ∫ ω, arrivalSum h ω ∂(windowArrivalLaw lam T) = lam * ∫ t in (0:ℝ)..T, h t :=
  have := isProbabilityMeasure_windowTimeLaw hT
  ⟨integrable_arrivalSum (integrable_windowTimeLaw hT hh),
    integral_windowArrivalLaw_of_any hlam hT h⟩

/-- The variance formula on the window for every almost everywhere strongly measurable filter. If
`h` is not square integrable on the window, both sides are 0 by Lean's conventions (for a positive
rate), and the formula has no physical content. -/
theorem variance_windowArrivalLaw_of_aestronglyMeasurable {lam T : ℝ} (hlam : 0 ≤ lam)
    (hT : 0 < T) {h : ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 T))) :
    Var[arrivalSum h; windowArrivalLaw lam T] = lam * ∫ t in (0:ℝ)..T, h t ^ 2 := by
  have := isProbabilityMeasure_windowTimeLaw hT
  have hh' : AEStronglyMeasurable h (windowTimeLaw T) := hh.smul_measure _
  rw [windowArrivalLaw, variance_arrivalSum_of_aestronglyMeasurable hh',
    integral_windowTimeLaw hT, Real.coe_toNNReal _ (mul_nonneg hlam hT.le)]
  field_simp

/-- **Variance of the filtered output on the window:** `lam ∫₀ᵀ h²`. -/
theorem variance_windowArrivalLaw {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T))) :
    Var[arrivalSum h; windowArrivalLaw lam T] = lam * ∫ t in (0:ℝ)..T, h t ^ 2 :=
  variance_windowArrivalLaw_of_aestronglyMeasurable hlam hT hh.aestronglyMeasurable

/-- A restatement that fixes the one-sided convention: the variance is `(S₀ / 2) ∫₀ᵀ h²` with the
one-sided density `S₀ = 2 lam`. -/
theorem variance_windowArrivalLaw_oneSided {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T)
    {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T))) :
    Var[arrivalSum h; windowArrivalLaw lam T] = (2 * lam) / 2 * ∫ t in (0:ℝ)..T, h t ^ 2 := by
  rw [variance_windowArrivalLaw hlam hT hh]
  ring

/-- **A concrete source.** Rate `3`, window `(0, 1]` and filter `h = 1`: the output counts the
arrivals, and its mean and variance are both `3`. -/
theorem windowArrivalLaw_three_one :
    ∫ ω, arrivalSum (fun _ => (1 : ℝ)) ω ∂(windowArrivalLaw 3 1) = 3 ∧
      Var[arrivalSum (fun _ => (1 : ℝ)); windowArrivalLaw 3 1] = 3 := by
  have hh : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Set.Ioc 0 1)) := memLp_const 1
  constructor
  · rw [(integral_windowArrivalLaw (by norm_num) one_pos (hh.integrable one_le_two)).2]
    simp
  · rw [variance_windowArrivalLaw (by norm_num) one_pos hh]
    simp

/-! ## Independent marks -/

/-- Poisson arrivals at rate `lam` on `(0, T]`, each with an independent mark of law `κ`. An event
is a pair of a time and a mark. The definition is meaningful for `0 ≤ lam`, `0 < T`. -/
noncomputable def markedArrivalLaw (lam T : ℝ) (κ : Measure ℝ) : Measure (ArrivalConfig (ℝ × ℝ)) :=
  poissonArrivalLaw (lam * T).toNNReal ((windowTimeLaw T).prod κ)

/-- The contribution `g * h t` of an arrival at time `t` with mark `g`. -/
def markedPulse (h : ℝ → ℝ) (e : ℝ × ℝ) : ℝ := h e.1 * e.2

section Marked

variable {lam T : ℝ} {κ : Measure ℝ} [IsProbabilityMeasure κ]

/-- The marked source is a probability measure. -/
theorem isProbabilityMeasure_markedArrivalLaw (hT : 0 < T) :
    IsProbabilityMeasure (markedArrivalLaw lam T κ) := by
  have := isProbabilityMeasure_windowTimeLaw hT
  exact isProbabilityMeasure_poissonArrivalLaw _ _

omit [IsProbabilityMeasure κ] in
theorem memLp_markedPulse [SFinite κ] (hT : 0 < T) (hκ : MemLp (fun g : ℝ => g) 2 κ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T))) :
    MemLp (markedPulse h) 2 ((windowTimeLaw T).prod κ) := by
  have := isProbabilityMeasure_windowTimeLaw hT
  have hh' := memLp_windowTimeLaw hT hh
  have hm : AEStronglyMeasurable (markedPulse h) ((windowTimeLaw T).prod κ) :=
    hh'.aestronglyMeasurable.comp_fst.mul hκ.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq hm]
  simpa only [markedPulse, mul_pow] using hh'.integrable_sq.mul_prod hκ.integrable_sq

/-- **Mean with independent marks:** `lam E[g] ∫₀ᵀ h` for an integrable filter and marks with a
mean. -/
theorem integral_markedArrivalLaw (hlam : 0 ≤ lam) (hT : 0 < T)
    (hκ : Integrable (fun g : ℝ => g) κ) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioc 0 T)) :
    ∫ ω, arrivalSum (markedPulse h) ω ∂(markedArrivalLaw lam T κ)
      = lam * (∫ g, g ∂κ) * ∫ t in (0:ℝ)..T, h t := by
  have := isProbabilityMeasure_windowTimeLaw hT
  have hint : Integrable (markedPulse h) ((windowTimeLaw T).prod κ) :=
    (integrable_windowTimeLaw hT hh).mul_prod hκ
  rw [markedArrivalLaw, integral_arrivalSum hint]
  simp only [markedPulse]
  rw [integral_prod_mul h (fun g : ℝ => g), integral_windowTimeLaw hT,
    Real.coe_toNNReal _ (mul_nonneg hlam hT.le)]
  field_simp

/-- **Covariance of two filtered outputs of one marked source:** `(S₀ / 2) ∫₀ᵀ h k` with
`S₀ = 2 lam E[g²]`. -/
theorem covariance_markedArrivalLaw (hlam : 0 ≤ lam) (hT : 0 < T)
    (hκ : MemLp (fun g : ℝ => g) 2 κ) {h k : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T)))
    (hk : MemLp k 2 (volume.restrict (Set.Ioc 0 T))) :
    cov[arrivalSum (markedPulse h), arrivalSum (markedPulse k); markedArrivalLaw lam T κ]
      = (2 * lam * ∫ g, g ^ 2 ∂κ) / 2 * ∫ t in (0:ℝ)..T, h t * k t := by
  have := isProbabilityMeasure_windowTimeLaw hT
  rw [markedArrivalLaw, covariance_arrivalSum (memLp_markedPulse hT hκ hh)
    (memLp_markedPulse hT hκ hk)]
  have hmul : ∀ e : ℝ × ℝ, markedPulse h e * markedPulse k e = (h e.1 * k e.1) * e.2 ^ 2 :=
    fun e => by simp only [markedPulse]; ring
  simp only [hmul]
  rw [integral_prod_mul (fun t => h t * k t) (fun g : ℝ => g ^ 2), integral_windowTimeLaw hT,
    Real.coe_toNNReal _ (mul_nonneg hlam hT.le)]
  field_simp

/-- **Variance with independent marks:** `(S₀ / 2) ∫₀ᵀ h²` with one-sided density
`S₀ = 2 lam E[g²]`. -/
theorem variance_markedArrivalLaw (hlam : 0 ≤ lam) (hT : 0 < T)
    (hκ : MemLp (fun g : ℝ => g) 2 κ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T))) :
    Var[arrivalSum (markedPulse h); markedArrivalLaw lam T κ]
      = (2 * lam * ∫ g, g ^ 2 ∂κ) / 2 * ∫ t in (0:ℝ)..T, h t ^ 2 := by
  have := isProbabilityMeasure_windowTimeLaw hT
  have hX : MemLp (arrivalSum (markedPulse h)) 2 (markedArrivalLaw lam T κ) :=
    memLp_arrivalSum (memLp_markedPulse hT hκ hh)
  rw [← covariance_self hX.aestronglyMeasurable.aemeasurable,
    covariance_markedArrivalLaw hlam hT hκ hh hh]
  simp only [sq]

end Marked

/-! ## Signed marks -/

/-- The mark law taking the values `a` and `-a` with probability one half each. -/
noncomputable def signedMarkLaw (a : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-a)

instance isProbabilityMeasure_signedMarkLaw (a : ℝ) : IsProbabilityMeasure (signedMarkLaw a) := by
  refine ⟨?_⟩
  simp [signedMarkLaw, ENNReal.inv_two_add_inv_two]

theorem integrable_signedMarkLaw (a : ℝ) (φ : ℝ → ℝ) : Integrable φ (signedMarkLaw a) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

theorem integral_signedMarkLaw (a : ℝ) (φ : ℝ → ℝ) :
    ∫ g, φ g ∂(signedMarkLaw a) = (φ a + φ (-a)) / 2 := by
  rw [signedMarkLaw, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem memLp_signedMarkLaw (a : ℝ) : MemLp (fun g : ℝ => g) 2 (signedMarkLaw a) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
    (integrable_signedMarkLaw a _)

/-- **Signed marks have mean zero output.** -/
theorem integral_signedArrivalLaw {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) (a : ℝ) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioc 0 T)) :
    ∫ ω, arrivalSum (markedPulse h) ω ∂(markedArrivalLaw lam T (signedMarkLaw a)) = 0 := by
  rw [integral_markedArrivalLaw hlam hT (integrable_signedMarkLaw a _) hh,
    integral_signedMarkLaw a fun g => g]
  ring

/-- **Signed marks `±a` have one-sided density `S₀ = 2 lam a²`.** -/
theorem variance_signedArrivalLaw {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) (a : ℝ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T))) :
    Var[arrivalSum (markedPulse h); markedArrivalLaw lam T (signedMarkLaw a)]
      = (2 * lam * a ^ 2) / 2 * ∫ t in (0:ℝ)..T, h t ^ 2 := by
  rw [variance_markedArrivalLaw hlam hT (memLp_signedMarkLaw a) hh,
    integral_signedMarkLaw a fun g => g ^ 2]
  ring

/-- **Every positive one-sided density occurs, at every pulse size.** For `S₀ > 0` and `a ≠ 0` there
is a positive rate at which the signed source has mean zero and variance `(S₀ / 2) ∫₀ᵀ h²` for
every square integrable filter on every window. -/
theorem exists_signedArrivalLaw_psd {S₀ a : ℝ} (hS : 0 < S₀) (ha : a ≠ 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ T : ℝ, 0 < T → ∀ h : ℝ → ℝ,
      MemLp h 2 (volume.restrict (Set.Ioc 0 T)) →
        ∫ ω, arrivalSum (markedPulse h) ω ∂(markedArrivalLaw lam T (signedMarkLaw a)) = 0 ∧
        Var[arrivalSum (markedPulse h); markedArrivalLaw lam T (signedMarkLaw a)]
          = S₀ / 2 * ∫ t in (0:ℝ)..T, h t ^ 2 := by
  have hlam : 0 < S₀ / (2 * a ^ 2) := by positivity
  refine ⟨S₀ / (2 * a ^ 2), hlam, fun T hT h hh => ⟨?_, ?_⟩⟩
  · exact integral_signedArrivalLaw hlam.le hT a (hh.integrable one_le_two)
  · rw [variance_signedArrivalLaw hlam.le hT a hh]
    congr 2
    field_simp

/-! ## Photon arrivals -/

/-- **Photon source.** Arrivals of energy `E_ph` at rate `P / E_ph` give mean output `P ∫₀ᵀ h` and
variance `(shotPSD E_ph P / 2) ∫₀ᵀ h²`, with the one-sided convention of `shotPSD`. Poisson
arrivals are assumed here, not derived from optics. -/
theorem moments_photonArrivalLaw {E_ph P T : ℝ} (hE : 0 < E_ph) (hP : 0 ≤ P) (hT : 0 < T)
    {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T))) :
    ∫ ω, arrivalSum (fun t => E_ph * h t) ω ∂(windowArrivalLaw (P / E_ph) T)
        = P * ∫ t in (0:ℝ)..T, h t ∧
      Var[arrivalSum (fun t => E_ph * h t); windowArrivalLaw (P / E_ph) T]
        = shotPSD E_ph P / 2 * ∫ t in (0:ℝ)..T, h t ^ 2 := by
  have hlam : 0 ≤ P / E_ph := div_nonneg hP hE.le
  have hh' : MemLp (fun t => E_ph * h t) 2 (volume.restrict (Set.Ioc 0 T)) := hh.const_mul E_ph
  constructor
  · rw [integral_windowArrivalLaw_of_any hlam hT,
      intervalIntegral.integral_const_mul]
    field_simp
  · rw [variance_windowArrivalLaw hlam hT hh']
    simp only [mul_pow]
    rw [intervalIntegral.integral_const_mul, shotPSD]
    field_simp

/-! ## Second moments do not give Gaussian error probabilities -/

section Control

variable {E : Type*} [MeasurableSpace E] (L : ℝ≥0) (ν : Measure E) [IsProbabilityMeasure ν]

/-- The source has no arrivals with probability `exp (-L)`. -/
theorem poissonArrivalLaw_real_noArrivals :
    (poissonArrivalLaw L ν).real {ω | ω.1 = 0} = Real.exp (-L) := by
  have h := poissonArrivalLaw_count L ν {0}
  simp only [Set.mem_singleton_iff] at h
  rw [measureReal_def, h, ← measureReal_def, poissonMeasure_real_singleton]
  simp

omit [MeasurableSpace E] in
/-- With no arrivals the output is zero. -/
theorem arrivalSum_eq_zero_of_noArrivals (f : E → ℝ) {ω : ArrivalConfig E} (hω : ω.1 = 0) :
    arrivalSum f ω = 0 := by
  obtain ⟨n, u⟩ := ω
  obtain rfl : n = 0 := hω
  simp [arrivalSum]

/-- **The output vanishes with probability at least `exp (-L)`,** whatever the filter and marks
(outer measure if `f` is not measurable). -/
theorem exp_neg_le_arrivalSum_eq_zero (f : E → ℝ) :
    Real.exp (-L) ≤ (poissonArrivalLaw L ν).real {ω | arrivalSum f ω = 0} := by
  rw [← poissonArrivalLaw_real_noArrivals L ν]
  exact measureReal_mono fun ω hω => arrivalSum_eq_zero_of_noArrivals f hω

/-- **A positive threshold is reached with probability at most `1 - exp (-L)`** (outer measure if
`f` is not measurable). This bounds the false alarm probability of the test that declares a signal
when the output is at least `θ`. -/
theorem arrivalSum_threshold_le (f : E → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (poissonArrivalLaw L ν).real {ω | θ ≤ arrivalSum f ω} ≤ 1 - Real.exp (-L) := by
  have hm : MeasurableSet {ω : ArrivalConfig E | ω.1 = 0} :=
    measurable_arrivalCount (measurableSet_singleton 0)
  rw [← poissonArrivalLaw_real_noArrivals L ν, ← probReal_compl_eq_one_sub hm]
  refine measureReal_mono fun ω hω h0 => ?_
  have h1 : θ ≤ arrivalSum f ω := hω
  rw [arrivalSum_eq_zero_of_noArrivals f h0] at h1
  exact absurd h1 (not_le.2 hθ)

/-- A map that preserves the law of one event, applied to every event, preserves the law of the
source. -/
theorem measurePreserving_arrivalMap {τ : E → E} (hτ : MeasurePreserving τ ν ν) :
    MeasurePreserving (fun ω : ArrivalConfig E => arrivalMk ω.1 fun i => τ (ω.2 i))
      (poissonArrivalLaw L ν) (poissonArrivalLaw L ν) := by
  have hp : ∀ n : ℕ, MeasurePreserving (fun (u : Fin n → E) i => τ (u i))
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := fun n =>
    measurePreserving_pi _ _ fun _ => hτ
  have hm : Measurable fun ω : ArrivalConfig E => arrivalMk ω.1 fun i => τ (ω.2 i) := by
    intro s hs
    refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
    exact ((measurableEmbedding_arrivalMk n).measurable.comp (hp n).measurable) hs
  refine ⟨hm, ?_⟩
  rw [poissonArrivalLaw, Measure.map_sum hm.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul, Measure.map_map hm (measurableEmbedding_arrivalMk n).measurable]
  congr 1
  conv_rhs => rw [← (hp n).map_eq,
    Measure.map_map (measurableEmbedding_arrivalMk n).measurable (hp n).measurable]
  · rfl
  · exact hm.aemeasurable

/-- **Symmetric events halve the bound of `arrivalSum_threshold_le`.** If a map `τ` preserves the
law of one event and changes the sign of `f`, then a positive threshold is reached with probability
at most `(1 - exp (-L)) / 2`. -/
theorem arrivalSum_threshold_le_half {τ : E → E} (hτ : MeasurePreserving τ ν ν) {f : E → ℝ}
    (hf : AEStronglyMeasurable f ν) (hodd : ∀ e, f (τ e) = -f e) {θ : ℝ} (hθ : 0 < θ) :
    (poissonArrivalLaw L ν).real {ω | θ ≤ arrivalSum f ω} ≤ (1 - Real.exp (-L)) / 2 := by
  have hT := measurePreserving_arrivalMap L ν hτ
  have hX : ∀ ω : ArrivalConfig E,
      arrivalSum f (arrivalMk ω.1 fun i => τ (ω.2 i)) = -arrivalSum f ω := fun ω => by
    change ∑ i, f (τ (ω.2 i)) = -∑ i, f (ω.2 i)
    simp only [hodd, Finset.sum_neg_distrib]
  have hle : (poissonArrivalLaw L ν).real {ω | θ ≤ arrivalSum f ω} ≤
      (poissonArrivalLaw L ν).real {ω | arrivalSum f ω ≤ -θ} := by
    have h := Measure.le_map_apply (μ := poissonArrivalLaw L ν) hT.measurable.aemeasurable
      {ω | arrivalSum f ω ≤ -θ}
    rw [hT.map_eq] at h
    refine ENNReal.toReal_mono (measure_ne_top _ _) (le_trans (le_of_eq ?_) h)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hX, neg_le_neg_iff]
  have hn : NullMeasurableSet {ω | arrivalSum f ω ≤ -θ} (poissonArrivalLaw L ν) :=
    nullMeasurableSet_le (aestronglyMeasurable_arrivalSum hf).aemeasurable aemeasurable_const
  have hd : Disjoint {ω | θ ≤ arrivalSum f ω} {ω | arrivalSum f ω ≤ -θ} :=
    Set.disjoint_left.2 fun ω h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2
      linarith
  have hm : MeasurableSet {ω : ArrivalConfig E | ω.1 = 0} :=
    measurable_arrivalCount (measurableSet_singleton 0)
  have hu : (poissonArrivalLaw L ν).real
      ({ω | θ ≤ arrivalSum f ω} ∪ {ω | arrivalSum f ω ≤ -θ}) ≤ 1 - Real.exp (-L) := by
    rw [← poissonArrivalLaw_real_noArrivals L ν, ← probReal_compl_eq_one_sub hm]
    refine measureReal_mono fun ω hω h0 => ?_
    simp only [Set.mem_union, Set.mem_ofPred_eq, arrivalSum_eq_zero_of_noArrivals f h0] at hω
    rcases hω with h | h <;> linarith
  rw [measureReal_union₀ hn hd.aedisjoint] at hu
  linarith

end Control

/-- Changing the sign of every mark preserves the law of one event with signed marks. -/
theorem measurePreserving_signedMark_neg {T : ℝ} (hT : 0 < T) (a : ℝ) :
    MeasurePreserving (Prod.map id Neg.neg) ((windowTimeLaw T).prod (signedMarkLaw a))
      ((windowTimeLaw T).prod (signedMarkLaw a)) := by
  have := isProbabilityMeasure_windowTimeLaw hT
  refine (MeasurePreserving.id _).prod ⟨measurable_neg, ?_⟩
  rw [signedMarkLaw, Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  all_goals exact measurable_neg.aemeasurable

/-- **Probability of one standard deviation, arrivals against a Gaussian.** Take signed pulses with
mean count `lam T > 0` and any filter of positive energy, and let `v` be the output variance. The
output has mean zero and reaches one standard deviation with probability at most
`(1 - exp (-lam T)) / 2`, which is below `lam T / 2`. The factor one half comes from the symmetry of
the marks. A centered Gaussian of the same variance exceeds one standard deviation with probability
at least `3/25`, whatever `lam T` is. -/
theorem signedArrivalLaw_threshold_bounds {lam T a : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (ha : a ≠ 0) {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T)))
    (hpos : 0 < ∫ t in (0:ℝ)..T, h t ^ 2) :
    let μ := markedArrivalLaw lam T (signedMarkLaw a)
    let X := arrivalSum (markedPulse h)
    let v := Var[X; μ]
    0 < v ∧ ∫ ω, X ω ∂μ = 0 ∧ μ.real {ω | √v ≤ X ω} ≤ (1 - Real.exp (-(lam * T))) / 2 ∧
      3 / 25 ≤ (gaussianReal 0 v.toNNReal).real (Set.Ioi √v) := by
  intro μ X v
  have := isProbabilityMeasure_windowTimeLaw hT
  have hL : 0 < lam * T := mul_pos hlam hT
  have hv : 0 < v := by
    change 0 < Var[arrivalSum (markedPulse h); markedArrivalLaw lam T (signedMarkLaw a)]
    rw [variance_signedArrivalLaw hlam.le hT a hh]
    positivity
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  refine ⟨hv, integral_signedArrivalLaw hlam.le hT a (hh.integrable one_le_two), ?_, ?_⟩
  · have h1 := arrivalSum_threshold_le_half (lam * T).toNNReal
      ((windowTimeLaw T).prod (signedMarkLaw a)) (measurePreserving_signedMark_neg hT a)
      (memLp_markedPulse hT (memLp_signedMarkLaw a) hh).aestronglyMeasurable
      (fun e => by simp [markedPulse]) hs
    rwa [Real.coe_toNNReal _ hL.le] at h1
  · rw [thrErr0_eq_measure hs (by rw [Real.coe_toNNReal _ hv.le, Real.sq_sqrt hv.le]), thrErr0,
      sub_zero, div_self hs.ne']
    exact gaussianQ_one_ge_rational

/-- **Equal mean and variance, different error probability.** For every mean count
`0 < lam T ≤ 24/100` the signed output reaches one standard deviation with a probability strictly
below that of a centered Gaussian of the same variance. So the white second moments do not determine
the error probability of a threshold test. The separation is more than `3/25 - lam T / 2`
(`signedArrivalLaw_threshold_bounds`). -/
theorem signedArrivalLaw_threshold_lt_gaussian {lam T a : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hL : lam * T ≤ 24 / 100) (ha : a ≠ 0) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T)))
    (hpos : 0 < ∫ t in (0:ℝ)..T, h t ^ 2) :
    let μ := markedArrivalLaw lam T (signedMarkLaw a)
    let X := arrivalSum (markedPulse h)
    let v := Var[X; μ]
    0 < v ∧ ∫ ω, X ω ∂μ = 0 ∧
      μ.real {ω | √v ≤ X ω} < (gaussianReal 0 v.toNNReal).real (Set.Ioi √v) := by
  obtain ⟨h1, h2, h3, h4⟩ := signedArrivalLaw_threshold_bounds hT hlam ha hh hpos
  have h5 := Real.add_one_lt_exp (neg_ne_zero.2 (mul_pos hlam hT).ne')
  exact ⟨h1, h2, by linarith⟩

/-- A concrete case: rate `1/100`, window `(0, 1]`, marks `±1` and filter `h = 1`. The output has
variance `1/100` and reaches `√(1/100)` with probability below `1/200`. -/
example :
    Var[arrivalSum (markedPulse fun _ => 1); markedArrivalLaw (1 / 100) 1 (signedMarkLaw 1)]
        = 1 / 100 ∧
      (markedArrivalLaw (1 / 100) 1 (signedMarkLaw 1)).real
        {ω | √(1 / 100) ≤ arrivalSum (markedPulse fun _ => 1) ω} < 1 / 200 ∧
      3 / 25 ≤ (gaussianReal 0 (1 / 100 : ℝ).toNNReal).real (Set.Ioi √(1 / 100)) := by
  have hh : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Set.Ioc 0 1)) := memLp_const 1
  have hv : Var[arrivalSum (markedPulse fun _ => 1);
      markedArrivalLaw (1 / 100) 1 (signedMarkLaw 1)] = 1 / 100 := by
    rw [variance_signedArrivalLaw (by norm_num) one_pos 1 hh]
    norm_num
  obtain ⟨-, -, h3, h4⟩ := signedArrivalLaw_threshold_bounds (lam := 1 / 100) one_pos
    (by norm_num) (one_ne_zero (α := ℝ)) hh (by norm_num)
  rw [hv] at h3 h4
  have h5 := Real.add_one_lt_exp (x := -(1 / 100 * 1)) (by norm_num)
  exact ⟨hv, h3.trans_lt (by linarith), h4⟩

end SKEFTHawking.Detection
