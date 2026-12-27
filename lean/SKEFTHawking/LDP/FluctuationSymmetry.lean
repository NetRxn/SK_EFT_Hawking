/-
Copyright (c) 2026 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in docs/references/lattice-gauge-dobrushin/LICENSE.
-/
import SKEFTHawking.LDP.Principle
import SKEFTHawking.CrooksAnalogHawking.LDPLinearResponse

/-!
# Fluctuation relations and rate functions

The Gallavotti–Cohen symmetry `I(w) - I(-w) = -β w` of a rate function is derived here from a
detailed fluctuation relation on the measures, for any large deviation principle in the sense of
`HasLDP`. The linear-response Gaussian then gives an example in which measures, fluctuation relation
and rate function are all present: the rate function is `linearResponseRateFunction`, which vanishes
at the mean work `β σ² / 2` and equals `β² σ² / 8` at `0`.

The class `IsLDPRateFunction` instead asks for `I 0 = 0`. Its members with a derivative at `0` are
negative somewhere when `β ≠ 0`, so they are not rate functions
(`IsLDPRateFunction.beta_eq_zero`). In particular, for `β ≠ 0` and `σ² > 0`,
`linearResponseRateFunctionCentered` is a rate function minus its value at `0`. It takes negative
values, while rate functions take values in `[0, ∞]`, so it is the rate function of no family of
measures (`not_exists_rate_eq_centered`).

## Sources

* G. Gallavotti and E. G. D. Cohen, Phys. Rev. Lett. 74, 2694 (1995); J. L. Lebowitz and H. Spohn,
  J. Stat. Phys. 95, 333 (1999); G. E. Crooks, Phys. Rev. E 60, 2721 (1999).
* H. Touchette, Phys. Rep. 478, 1 (2009), on fluctuation relations and rate functions.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open SKEFTHawking.CrooksAnalogHawking

noncomputable section

namespace SKEFTHawking.LDP
variable {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}

section FT
variable {μ : ι → Measure ℝ} {I : ℝ → ℝ≥0∞} {β : ℝ}

/-- Detailed fluctuation relation at speed `1 / e`: the reflected law has density `exp (-β w / e)`
with respect to the law itself, that is `P(-w) = exp (-β w / e) P(w)`. -/
def DetailedFluctuation (β : ℝ) (e : ℝ≥0) (ν : Measure ℝ) : Prop :=
  ν.map Neg.neg = ν.withDensity fun w => ENNReal.ofReal (Real.exp (-β * w / e))

/-- One inequality of the symmetry, by comparing a small ball with its reflection. -/
private theorem HasLDP.le_neg_add [l.NeBot] (h : HasLDP l ε μ I)
    (hFT : ∀ᶠ i in l, DetailedFluctuation β (ε i) (μ i)) (w : ℝ) :
    (I w : EReal) ≤ I (-w) + ((-β * w : ℝ) : EReal) := by
  rcases eq_or_ne (I (-w)) ∞ with ht | ht
  · rw [ht, EReal.coe_ennreal_top, EReal.top_add_coe]; exact le_top
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (I (-w) : EReal) = r := ⟨_, (EReal.coe_ennreal_toReal ht).symm⟩
  rw [hr, ← EReal.coe_add]
  by_contra! hlt
  obtain ⟨a, hsa, haI⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  rw [EReal.coe_lt_coe_iff] at hsa
  set η : ℝ := (a - (r + -β * w)) / 3 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hlsc : LowerSemicontinuous fun x => (I x : EReal) :=
    continuous_coe_ennreal_ereal.comp_lowerSemicontinuous h.lowerSemicontinuous
      fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (hlsc w a haI)
  set δ : ℝ := min (δ₀ / 2) (η / (|β| + 1)) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hβδ : |β| * δ ≤ η := by
    have h1 : δ ≤ η / (|β| + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hCI : ∀ x ∈ Metric.closedBall w δ, (a : EReal) < I x := fun x hx =>
    hball (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith)) hx)
  have hup : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall w δ))) l
      < ((-a + η : ℝ) : EReal) := by
    refine (h.upper_bound _ Metric.isClosed_closedBall).trans_lt (lt_of_le_of_lt (b := ((-a : ℝ) : EReal)) ?_ ?_)
    · rw [EReal.coe_neg, EReal.neg_le_neg_iff]
      exact coe_le_biInf fun x hx => (hCI x hx).le
    · exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hlow : ((-r : ℝ) : EReal) ≤
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Neg.neg ⁻¹' Metric.ball w δ))) l := by
    refine le_trans ?_ (h.lower_bound _ (Metric.isOpen_ball.preimage continuous_neg))
    rw [EReal.coe_neg, EReal.neg_le_neg_iff, ← hr, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact biInf_le _ (by simpa using hδ)
  have hev : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Neg.neg ⁻¹' Metric.ball w δ)) ≤
      ((-β * w + η + (-a + η) : ℝ) : EReal) := by
    filter_upwards [h.eventually_pos, hFT, eventually_lt_of_limsup_lt hup] with i hi hF hU
    have hi' : (0 : ℝ) < ε i := NNReal.coe_pos.2 hi
    have hle : μ i (Neg.neg ⁻¹' Metric.ball w δ) ≤
        ENNReal.ofReal (Real.exp ((-β * w + η) / ε i)) * μ i (Metric.closedBall w δ) := by
      rw [← Measure.map_apply measurable_neg Metric.isOpen_ball.measurableSet, hF,
        withDensity_apply _ Metric.isOpen_ball.measurableSet, ← setLIntegral_const]
      refine (setLIntegral_mono measurable_const fun x hx => ?_).trans
        (lintegral_mono_set Metric.ball_subset_closedBall)
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hx' : |x - w| < δ := by simpa [Real.dist_eq] using hx
      have : -β * (x - w) ≤ |β| * δ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left hx'.le (abs_nonneg _)
      gcongr
      linarith
    calc _ ≤ ((ε i : ℝ) : EReal) * ENNReal.log
          (ENNReal.ofReal (Real.exp ((-β * w + η) / ε i)) * μ i (Metric.closedBall w δ)) :=
          mul_log_mono _ hle
      _ = ((-β * w + η : ℝ) : EReal) +
          ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall w δ)) := by
          rw [ENNReal.log_mul_add, EReal.left_distrib_of_nonneg_of_ne_top
            (EReal.coe_nonneg.2 hi'.le) (EReal.coe_ne_top _), ← EReal.exp_coe, EReal.log_exp,
            ← EReal.coe_mul, mul_div_cancel₀ _ hi'.ne']
      _ ≤ _ := by rw [EReal.coe_add (_ + _)]; exact add_le_add le_rfl hU.le
  have hfin := (hlow.trans liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) hev)
  rw [EReal.coe_le_coe_iff] at hfin
  linarith

/-- **Fluctuation relation implies rate symmetry.** If the measures satisfy the detailed fluctuation
relation and a large deviation principle, the rate function satisfies `I(w) = I(-w) - β w`. No
regularity of the measures or of `I` is assumed, and `I` may take the value `∞`. -/
theorem HasLDP.gallavottiCohen [l.NeBot] (h : HasLDP l ε μ I)
    (hFT : ∀ᶠ i in l, DetailedFluctuation β (ε i) (μ i)) (w : ℝ) :
    (I w : EReal) = I (-w) + ((-β * w : ℝ) : EReal) := by
  refine le_antisymm (h.le_neg_add hFT w) ?_
  have h1 := h.le_neg_add hFT (-w)
  rw [neg_neg] at h1
  calc (I (-w) : EReal) + ((-β * w : ℝ) : EReal)
      ≤ (I w + ((-β * -w : ℝ) : EReal)) + ((-β * w : ℝ) : EReal) := by gcongr
    _ = I w := by rw [add_assoc, ← EReal.coe_add]; simp
end FT

/-! ## The linear-response Gaussian -/

section linearResponse
variable {β : ℝ} {v : ℝ≥0}

/-- A Gaussian of mean `β v / 2` and variance `e v` satisfies the detailed fluctuation relation. -/
theorem detailedFluctuation_gaussianReal (β : ℝ) (hv : v ≠ 0) {e : ℝ≥0} (he : 0 < e) :
    DetailedFluctuation β e (gaussianReal (β * v / 2) (e * v)) := by
  have hev : e * v ≠ 0 := mul_ne_zero he.ne' hv
  have he' : (0 : ℝ) < e := NNReal.coe_pos.2 he
  have hv' : (0 : ℝ) < v := by positivity
  have h := gaussianReal_map_neg (μ := β * v / 2) (v := e * v)
  unfold DetailedFluctuation
  rw [show (Neg.neg : ℝ → ℝ) = fun x => -x from rfl, h, gaussianReal_of_var_ne_zero _ hev,
    gaussianReal_of_var_ne_zero _ hev, ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext w
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_assoc (√_)⁻¹, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_mul]
  field_simp
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℕ → Ω → ℝ}

/-- **The uncentered linear-response function is a rate function**: it is the rate function of the
mean of `n` independent works of law `N(β σ² / 2, σ²)`. -/
theorem hasLDP_linearResponse (hv : v ≠ 0) (hind : iIndepFun W P)
    (hW : ∀ i, HasLaw (W i) (gaussianReal (β * v / 2) v) P) :
    HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹)
      (fun n => P.map fun ω => (∑ i ∈ Finset.range n, W i ω) / n)
      (fun w => ENNReal.ofReal (linearResponseRateFunction β v w)) :=
  hasLDP_mean_gaussian hv hind hW

/-- Those means satisfy the detailed fluctuation relation at speed `n`. -/
theorem detailedFluctuation_mean (hv : v ≠ 0) (hind : iIndepFun W P)
    (hW : ∀ i, HasLaw (W i) (gaussianReal (β * v / 2) v) P) {n : ℕ} (hn : 0 < n) :
    DetailedFluctuation β (n : ℝ≥0)⁻¹
      (P.map fun ω => (∑ i ∈ Finset.range n, W i ω) / n) := by
  rw [hasLaw_mean_gaussian hind hW hn]
  exact detailedFluctuation_gaussianReal β hv (by positivity)

/-- Works with the required laws exist, for every `β` and every variance. -/
theorem exists_linearResponse_works (β : ℝ) (v : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℕ → Ω → ℝ),
      iIndepFun W P ∧ (∀ i, Measurable (W i)) ∧
        ∀ i, HasLaw (W i) (gaussianReal (β * v / 2) v) P := by
  obtain ⟨Ω, mΩ, P, W, hW, hlaw, hind, -⟩ := exists_iid ℕ (gaussianReal (β * v / 2) v)
  exact ⟨Ω, mΩ, P, W, hind, hW, hlaw⟩

/-- **Rare-event tail**, for every `n ≥ 1`: above the mean work, the mean of `n` works reaches `x`
with probability at most `exp (-n I(x))`, with `I` the uncentered linear-response function. -/
theorem linearResponse_tail (hv : v ≠ 0) (hind : iIndepFun W P) (hme : ∀ i, Measurable (W i))
    (hW : ∀ i, HasLaw (W i) (gaussianReal (β * v / 2) v) P) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : β * v / 2 ≤ x) :
    P {ω | x ≤ (∑ i ∈ Finset.range n, W i ω) / n} ≤
      ENNReal.ofReal (Real.exp (-(n * linearResponseRateFunction β v x))) := by
  have := hind.isProbabilityMeasure
  exact gaussian_mean_tail hv hind hme hW hn hx

/-- **Rare-event tail below the mean work**, for every `n ≥ 1`. -/
theorem linearResponse_tail_below (hv : v ≠ 0) (hind : iIndepFun W P)
    (hme : ∀ i, Measurable (W i)) (hW : ∀ i, HasLaw (W i) (gaussianReal (β * v / 2) v) P) {n : ℕ}
    (hn : 0 < n) {x : ℝ} (hx : x ≤ β * v / 2) :
    P {ω | (∑ i ∈ Finset.range n, W i ω) / n ≤ x} ≤
      ENNReal.ofReal (Real.exp (-(n * linearResponseRateFunction β v x))) := by
  have := hind.isProbabilityMeasure
  have h := gaussian_mean_tail (X := fun i ω => -W i ω) (x := -x) hv
    (hind.comp (fun _ y => -y) fun _ => measurable_neg) (fun i => (hme i).neg)
    (fun i => gaussianReal_neg (hW i)) hn (neg_le_neg hx)
  convert h using 2
  · ext ω; simp [neg_div]
  · rw [linearResponseRateFunction, show -x - -(β * v / 2) = -(x - β * v / 2) by ring, neg_sq]

/-- The uncentered function vanishes at the mean work. -/
theorem linearResponseRateFunction_mean (β σ_sq : ℝ) :
    linearResponseRateFunction β σ_sq (β * σ_sq / 2) = 0 := by
  simp [linearResponseRateFunction]

/-! ## What `IsLDPRateFunction` does and does not describe -/

/-- A finite rate function that comes from measures obeying the fluctuation relation satisfies the
symmetry `WFormGallavottiCohen` used elsewhere in this repository. -/
theorem HasLDP.wFormGallavottiCohen {l : Filter ι} {ε : ι → ℝ≥0} [l.NeBot] {μ : ι → Measure ℝ}
    {J : ℝ → ℝ} (hJ : ∀ w, 0 ≤ J w) (h : HasLDP l ε μ fun w => ENNReal.ofReal (J w))
    (hFT : ∀ᶠ i in l, DetailedFluctuation β (ε i) (μ i)) :
    WFormGallavottiCohen β J := fun w => by
  have h1 := h.gallavottiCohen hFT w
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left (hJ _),
    max_eq_left (hJ _), ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
  linarith

/-- **Obstruction.** A member of the class `IsLDPRateFunction β` that is nonnegative and
differentiable at `0` has `β = 0`: the minimum at `0` contradicts the slope `-β / 2` forced by the
symmetry. -/
theorem _root_.SKEFTHawking.CrooksAnalogHawking.IsLDPRateFunction.beta_eq_zero {I : ℝ → ℝ}
    (h : IsLDPRateFunction β I) (hd : DifferentiableAt ℝ I 0) (hn : ∀ᶠ w in 𝓝 0, 0 ≤ I w) :
    β = 0 := by
  have hmin : IsLocalMin I 0 := by
    filter_upwards [hn] with w hw
    rw [h.zero_at_zero]; exact hw
  have h0 : HasDerivAt I 0 0 := by
    have := hd.hasDerivAt
    rwa [hmin.deriv_eq_zero] at this
  have h1 : HasDerivAt (fun w => I (-w)) 0 0 := by
    have := HasDerivAt.comp (0 : ℝ) (h₂ := I) (h := fun w : ℝ => -w) (h₂' := 0)
      (by simpa using h0) (hasDerivAt_neg 0)
    simpa [Function.comp_def] using this
  have h2 := h0.sub h1
  have h3 : HasDerivAt (fun w : ℝ => -β * w) (-β) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-β)
  have e : (I - fun w => I (-w)) = fun w : ℝ => -β * w := by
    funext w; exact h.wForm_gc w
  rw [e] at h2
  linarith [h2.unique h3]

/-- Differentiability cannot be dropped: `max (-β w) 0` is a nonnegative member for every `β`. -/
theorem isLDPRateFunction_max (β : ℝ) : IsLDPRateFunction β fun w => max (-β * w) 0 where
  zero_at_zero := by simp
  wForm_gc w := by
    change max (-β * w) 0 - max (-β * -w) 0 = -β * w
    rcases le_total (β * w) 0 with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- **No differentiable member of `IsLDPRateFunction β` is a rate function** for `β ≠ 0`. A rate
function in the sense of `HasLDP` takes values in `[0, ∞]`, and no such function agrees with `I`,
which is negative somewhere. So `I` is the rate function of no family of measures. -/
theorem _root_.SKEFTHawking.CrooksAnalogHawking.IsLDPRateFunction.not_exists_rate_eq {I : ℝ → ℝ}
    (h : IsLDPRateFunction β I) (hd : DifferentiableAt ℝ I 0) (hβ : β ≠ 0) :
    ¬ ∃ J : ℝ → ℝ≥0∞, ∀ w, (J w : EReal) = (I w : ℝ) := by
  rintro ⟨J, hJ⟩
  refine hβ (h.beta_eq_zero hd (.of_forall fun w => ?_))
  have h1 := EReal.coe_ennreal_nonneg (J w)
  rw [hJ] at h1
  exact_mod_cast h1

/-- For `β ≠ 0` the centered linear-response function agrees with no `[0, ∞]`-valued function, so it
is the rate function of no family of measures. At `β = 0` it is the uncentered function. -/
theorem not_exists_rate_eq_centered {σ_sq : ℝ} (hβ : β ≠ 0) (hσ : σ_sq ≠ 0) :
    ¬ ∃ J : ℝ → ℝ≥0∞, ∀ w, (J w : EReal) = (linearResponseRateFunctionCentered β σ_sq w : ℝ) :=
  IsLDPRateFunction.not_exists_rate_eq
    ⟨linearResponseRateFunctionCentered_zero β σ_sq,
      linearResponseRateFunctionCentered_satisfies_WFormGC β σ_sq hσ⟩
    (by unfold linearResponseRateFunctionCentered linearResponseRateFunction; fun_prop) hβ

/-- For `β ≠ 0` the quartic function `-β w / 2 + k w⁴` agrees with no `[0, ∞]`-valued function, so it
is the rate function of no family of measures. -/
theorem not_exists_rate_eq_quartic (hβ : β ≠ 0) (k : ℝ) :
    ¬ ∃ J : ℝ → ℝ≥0∞, ∀ w, (J w : EReal) = (quarticRateFunction β k w : ℝ) :=
  IsLDPRateFunction.not_exists_rate_eq inferInstance
    (by unfold quarticRateFunction; fun_prop) hβ

/-- **The only repair by a constant is to undo the centering**: if the centered function plus `c` is
the rate function of probability measures, then `c = I(0)`, so the sum is the uncentered function. -/
theorem centered_add_const_eq {σ_sq c : ℝ} (hσ : 0 < σ_sq) {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} {μ : ι → Measure ℝ} {J : ℝ → ℝ≥0∞} (h : HasLDP l ε μ J)
    (hμ : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (hJ : ∀ w, (J w : EReal) = (linearResponseRateFunctionCentered β σ_sq w + c : ℝ)) :
    c = linearResponseRateFunction β σ_sq 0 := by
  have hnn (w : ℝ) : 0 ≤ linearResponseRateFunction β σ_sq w := by
    unfold linearResponseRateFunction; positivity
  set d := c - linearResponseRateFunction β σ_sq 0 with hd
  have hJ' (w : ℝ) : (J w : EReal) = ((linearResponseRateFunction β σ_sq w + d : ℝ) : EReal) := by
    rw [hJ, linearResponseRateFunctionCentered, hd]; congr 1; ring
  have hd0 : 0 ≤ d := by
    have h1 := EReal.coe_ennreal_nonneg (J (β * σ_sq / 2))
    rw [hJ', linearResponseRateFunction_mean, zero_add] at h1
    exact_mod_cast h1
  have hle : ENNReal.ofReal d ≤ ⨅ w, J w := le_iInf fun w => by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hJ', EReal.coe_ennreal_ofReal, max_eq_left hd0,
      EReal.coe_le_coe_iff]
    linarith [hnn w]
  rw [h.iInf_eq_zero hμ, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  linarith
end linearResponse

end SKEFTHawking.LDP
