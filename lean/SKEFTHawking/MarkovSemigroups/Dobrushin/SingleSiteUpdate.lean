/-
# Single-site updates for a Gibbs specification

## What is proved

For a Gibbs specification `γ` on `I → S` and a site `x`, the single-site update
`singleSiteApply γ x f` averages `f` against the conditional distribution at `x`.

- `abs_integral_sub_integral_le_mul_tvDist`: a measurable function with oscillation at most `L`
  has expectations under two probability measures that differ by at most `L * tvDist p q`.
  Here `tvDist` is the supremum over measurable sets, with maximum 1. The constant is attained
  by a two-point example, `integral_sub_integral_eq_mul_tvDist_dirac`.
- `singleSiteApply_eq_integral_update`: the update resamples only the spin at `x`, with law the
  marginal at `x` of the conditional distribution.
- `abs_singleSiteApply_le`, `measurable_singleSiteApply`: the update preserves a uniform bound and
  measurability.
- `integral_singleSiteApply`: a Gibbs measure is stationary under the update.
- `abs_singleSiteApply_sub_le`: the one-step bound on site oscillations. The oscillation at `x`
  becomes `0`, and the oscillation at `y ≠ x` grows by at most `influenceCoeff γ x y * c x`.
- `singleSiteApply_eq_of_eqOn`: the update keeps finite dependence, given a finite set of sites
  that determines the conditional marginal at `x`.

The spin space is an arbitrary measurable space, and the site set is arbitrary.

## What is not proved

This file alone does not prove uniqueness of Gibbs measures. It proves nothing about existence,
decay of correlations or a mass gap.

The argument is the standard one. No novelty is claimed.

## References

- Dobrushin, "The description of a random field by means of conditional probabilities and
  conditions of its regularity," Theor. Prob. Appl. 13 (1968), 197--224
- Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter, 2011, Ch 8
-/

import Mathlib
import SKEFTHawking.MarkovSemigroups.Dobrushin.Uniqueness

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory ProbabilityTheory

noncomputable section

/-! ## Total variation bound for integrals -/

section TotalVariation

variable {X : Type*} [MeasurableSpace X]

/-- A measurable real function with bounded oscillation is integrable for a finite measure. -/
lemma integrable_of_abs_sub_le (p : Measure X) [IsFiniteMeasure p] {g : X → ℝ}
    (hg : Measurable g) {L : ℝ} (hosc : ∀ s t, |g s - g t| ≤ L) : Integrable g p := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t₀⟩⟩
  · have hp : p = 0 := Measure.eq_zero_of_isEmpty p
    simp [hp]
  · refine Integrable.of_bound hg.aestronglyMeasurable (|g t₀| + L) (ae_of_all _ fun s => ?_)
    have h1 : |g s| ≤ |g t₀| + |g s - g t₀| := by
      calc |g s| = |g t₀ + (g s - g t₀)| := by ring_nf
        _ ≤ |g t₀| + |g s - g t₀| := abs_add_le _ _
    rw [Real.norm_eq_abs]
    linarith [hosc s t₀]

/-- The tail function of a finite measure is integrable on a bounded interval. -/
private lemma integrableOn_measureReal_le (p : Measure X) [IsFiniteMeasure p] (h : X → ℝ) (L : ℝ) :
    IntegrableOn (fun t : ℝ => p.real {a | t ≤ h a}) (Set.Ioc 0 L) := by
  have hanti : Antitone (fun t : ℝ => p.real {a | t ≤ h a}) := fun s t hst =>
    measureReal_mono (fun a (ha : t ≤ h a) => hst.trans ha)
  exact (hanti.antitoneOn (Set.Icc 0 L)).integrableOn_isCompact isCompact_Icc
    |>.mono_set Set.Ioc_subset_Icc_self

/-- **Total variation bound with constant one.** If the values of a measurable function differ by
at most `L`, its expectations under two probability measures differ by at most
`L * tvDist p q`. -/
theorem abs_integral_sub_integral_le_mul_tvDist (p q : Measure X)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {g : X → ℝ} (hg : Measurable g)
    {L : ℝ} (hosc : ∀ s t, |g s - g t| ≤ L) :
    |∫ s, g s ∂p - ∫ s, g s ∂q| ≤ L * tvDist p q := by
  obtain ⟨t₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure p
  have hL : 0 ≤ L := (abs_nonneg _).trans (hosc t₀ t₀)
  have hbdd : BddBelow (Set.range g) := by
    refine ⟨g t₀ - L, ?_⟩
    rintro _ ⟨s, rfl⟩
    linarith [(abs_le.mp (hosc t₀ s)).2]
  set m : ℝ := ⨅ s, g s with hm
  set h : X → ℝ := fun s => g s - m with hh
  have hmeas : Measurable h := hg.sub_const m
  have h0 : ∀ s, 0 ≤ h s := fun s => sub_nonneg.mpr (ciInf_le hbdd s)
  have h1 : ∀ s, h s ≤ L := by
    intro s
    have : Nonempty X := ⟨t₀⟩
    have : g s - L ≤ m := le_ciInf fun t => by linarith [(abs_le.mp (hosc s t)).2]
    simp only [hh]
    linarith
  -- The shift does not change the difference of the expectations.
  have hshift : ∀ (r : Measure X) [IsProbabilityMeasure r],
      ∫ s, h s ∂r = ∫ s, g s ∂r - m := by
    intro r _
    simp only [hh]
    rw [integral_sub (integrable_of_abs_sub_le r hg hosc) (integrable_const m)]
    simp
  -- Layer-cake formula on `(0, L]`.
  have hlayer : ∀ (r : Measure X) [IsProbabilityMeasure r],
      ∫ s, h s ∂r = ∫ t in Set.Ioc 0 L, r.real {a | t ≤ h a} := by
    intro r _
    have hint : Integrable h r :=
      (integrable_of_abs_sub_le r hg hosc).sub (integrable_const m)
    exact hint.integral_eq_integral_Ioc_meas_le (ae_of_all _ h0) (ae_of_all _ h1)
  have hdiff : ∫ s, g s ∂p - ∫ s, g s ∂q =
      ∫ t in Set.Ioc 0 L, (p.real {a | t ≤ h a} - q.real {a | t ≤ h a}) := by
    rw [integral_sub (integrableOn_measureReal_le p h L) (integrableOn_measureReal_le q h L),
      ← hlayer p, ← hlayer q, hshift p, hshift q]
    ring
  have hbound : ‖∫ t in Set.Ioc 0 L, (p.real {a | t ≤ h a} - q.real {a | t ≤ h a})‖ ≤
      tvDist p q * volume.real (Set.Ioc 0 L) := by
    refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun t _ => ?_
    exact abs_toReal_sub_le_tvDist p q _ (measurableSet_le measurable_const hmeas)
  rw [hdiff, ← Real.norm_eq_abs]
  refine hbound.trans (le_of_eq ?_)
  rw [Real.volume_real_Ioc_of_le hL]
  ring

/-- **The constant one is attained.** For the two point masses on `Bool` and the indicator of
`true`, which has oscillation `1`, both sides of the total variation bound equal `1`. -/
theorem integral_sub_integral_eq_mul_tvDist_dirac :
    (∀ s t : Bool, |(if s then (1 : ℝ) else 0) - (if t then 1 else 0)| ≤ 1) ∧
    |∫ s : Bool, (if s then (1 : ℝ) else 0) ∂(Measure.dirac true) -
        ∫ s : Bool, (if s then (1 : ℝ) else 0) ∂(Measure.dirac false)| = 1 ∧
    1 * tvDist (Measure.dirac true) (Measure.dirac false) = 1 := by
  have hosc : ∀ s t : Bool, |(if s then (1 : ℝ) else 0) - (if t then 1 else 0)| ≤ 1 := by
    intro s t
    cases s <;> cases t <;> simp
  have hval : |∫ s : Bool, (if s then (1 : ℝ) else 0) ∂(Measure.dirac true) -
      ∫ s : Bool, (if s then (1 : ℝ) else 0) ∂(Measure.dirac false)| = 1 := by
    simp
  refine ⟨hosc, hval, le_antisymm ?_ ?_⟩
  · rw [one_mul]
    exact tvDist_le_one _ _
  · exact hval.symm.le.trans
      (abs_integral_sub_integral_le_mul_tvDist _ _ (measurable_of_finite _) hosc)

end TotalVariation

/-! ## The single-site update -/

variable {I : Type*} [DecidableEq I] {S : Type*} [MeasurableSpace S]

/-- The single-site update at `x`: average `f` against the conditional distribution at `x`. -/
def singleSiteApply (γ : GibbsSpec I S) (x : I) (f : SpinConfig I S → ℝ) :
    SpinConfig I S → ℝ :=
  fun σ => ∫ τ, f τ ∂(γ.condDist {x} σ)

/-- For measurable `f`, almost every configuration drawn from the conditional distribution at `x`
gives `f` the same value as the boundary condition with only the spin at `x` replaced. The
set in `GibbsSpec.proper` need not be measurable, so the proof uses a level event of `f`. -/
lemma ae_eq_update (γ : GibbsSpec I S) (x : I) {f : SpinConfig I S → ℝ} (hf : Measurable f)
    (σ : SpinConfig I S) :
    ∀ᵐ τ ∂(γ.condDist {x} σ), f τ = f (Function.update σ x (τ x)) := by
  have hE : MeasurableSet {τ : SpinConfig I S | f τ = f (Function.update σ x (τ x))} :=
    measurableSet_eq_fun hf
      (hf.comp ((measurable_update σ).comp (measurable_pi_apply x)))
  have hsub : {τ : SpinConfig I S | ∀ z, z ∉ ({x} : Finset I) → τ z = σ z} ⊆
      {τ : SpinConfig I S | f τ = f (Function.update σ x (τ x))} := by
    intro τ hτ
    have heq : τ = Function.update σ x (τ x) := by
      funext z
      by_cases hz : z = x
      · subst hz; simp
      · rw [Function.update_of_ne hz]
        exact hτ z (by simpa using hz)
    exact congrArg f heq
  have hone : γ.condDist {x} σ {τ | f τ = f (Function.update σ x (τ x))} = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ENNReal) = γ.condDist {x} σ {τ | ∀ z, z ∉ ({x} : Finset I) → τ z = σ z} :=
          (γ.proper {x} σ).symm
      _ ≤ _ := measure_mono hsub
  exact (mem_ae_iff_prob_eq_one hE).mpr hone

/-- **Update integral.** The single-site update resamples the spin at `x` from the marginal at `x`
of the conditional distribution and leaves all other spins fixed. -/
theorem singleSiteApply_eq_integral_update (γ : GibbsSpec I S) (x : I)
    {f : SpinConfig I S → ℝ} (hf : Measurable f) (σ : SpinConfig I S) :
    singleSiteApply γ x f σ =
      ∫ s, f (Function.update σ x s) ∂(marginalAtSite (γ.condDist {x} σ) x) := by
  have hupd : Measurable fun s : S => f (Function.update σ x s) :=
    hf.comp (measurable_update σ)
  unfold singleSiteApply marginalAtSite
  rw [integral_map (measurable_pi_apply x).aemeasurable hupd.aestronglyMeasurable]
  exact integral_congr_ae (ae_eq_update γ x hf σ)

/-- The single-site update preserves a uniform bound. -/
theorem abs_singleSiteApply_le (γ : GibbsSpec I S) (x : I) {f : SpinConfig I S → ℝ} {M : ℝ}
    (hM : ∀ σ, |f σ| ≤ M) (σ : SpinConfig I S) : |singleSiteApply γ x f σ| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := γ.condDist {x} σ) (f := f)
    (ae_of_all _ hM)
  simpa [singleSiteApply] using h

/-- The conditional distribution at a finite region, as a probability kernel. -/
def condDistKernel (γ : GibbsSpec I S) (Λ : Finset I) :
    Kernel (SpinConfig I S) (SpinConfig I S) where
  toFun := γ.condDist Λ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h := (γ.measurable_condDist Λ A hA).ennreal_ofReal
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

@[simp] lemma condDistKernel_apply (γ : GibbsSpec I S) (Λ : Finset I) (σ : SpinConfig I S) :
    condDistKernel γ Λ σ = γ.condDist Λ σ := rfl

instance condDistKernel.isMarkovKernel (γ : GibbsSpec I S) (Λ : Finset I) :
    IsMarkovKernel (condDistKernel γ Λ) :=
  ⟨fun σ => γ.isProb Λ σ⟩

/-- The single-site update of a measurable function is measurable. -/
theorem measurable_singleSiteApply (γ : GibbsSpec I S) (x : I) {f : SpinConfig I S → ℝ}
    (hf : Measurable f) : Measurable (singleSiteApply γ x f) :=
  (hf.stronglyMeasurable.integral_kernel (κ := condDistKernel γ {x})).measurable

/-- The conditional distributions leave a Gibbs measure invariant. -/
lemma bind_condDist_eq (γ : GibbsSpec I S) (μ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure γ μ) (Λ : Finset I) :
    μ.bind (condDistKernel γ Λ) = μ := by
  ext A hA
  have hmeas : Measurable fun σ => γ.condDist Λ σ A :=
    (condDistKernel γ Λ).measurable_coe hA
  rw [Measure.bind_apply hA (condDistKernel γ Λ).measurable.aemeasurable]
  simp only [condDistKernel_apply]
  have hfin : ∫⁻ σ, γ.condDist Λ σ A ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ σ, γ.condDist Λ σ A ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun σ => prob_le_one
      _ = 1 := by simp
  rw [← ENNReal.toReal_eq_toReal_iff' hfin (measure_ne_top μ A), hμ.dlr Λ A hA,
    integral_toReal hmeas.aemeasurable (ae_of_all _ fun σ => measure_lt_top _ _)]

/-- **Stationarity.** A Gibbs measure is invariant under the single-site update, for every
integrable function. -/
theorem integral_singleSiteApply_of_integrable (γ : GibbsSpec I S) (μ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure γ μ) (x : I) {f : SpinConfig I S → ℝ}
    (hf : Integrable f μ) : ∫ σ, singleSiteApply γ x f σ ∂μ = ∫ σ, f σ ∂μ := by
  have hcomp : (condDistKernel γ {x} ∘ₖ Kernel.const Unit μ) () = μ := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    exact bind_condDist_eq γ μ hμ {x}
  have h := Kernel.integral_comp (η := condDistKernel γ {x}) (κ := Kernel.const Unit μ)
    (a := ()) (f := f) (by rw [hcomp]; exact hf)
  rw [hcomp, Kernel.const_apply] at h
  exact h.symm

/-- **Stationarity for bounded measurable functions.** -/
theorem integral_singleSiteApply (γ : GibbsSpec I S) (μ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure γ μ) (x : I) {f : SpinConfig I S → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ σ, |f σ| ≤ M) :
    ∫ σ, singleSiteApply γ x f σ ∂μ = ∫ σ, f σ ∂μ :=
  integral_singleSiteApply_of_integrable γ μ hμ x
    (Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM))

/-! ## Oscillation and locality -/

/-- The total variation distance between the conditional marginals at `x` for boundary conditions
that agree off `y` is at most the influence coefficient. -/
lemma tvDist_marginalAtSite_le_influenceCoeff (γ : GibbsSpec I S) (x y : I)
    (σ τ : SpinConfig I S) (hdiff : ∀ z, z ≠ y → σ z = τ z) :
    tvDist (marginalAtSite (γ.condDist {x} σ) x) (marginalAtSite (γ.condDist {x} τ) x) ≤
      influenceCoeff γ x y := by
  refine csSup_le (tvDist_set_nonempty _ _) ?_
  rintro _ ⟨B, hB, rfl⟩
  rw [marginalAtSite_apply _ x hB, marginalAtSite_apply _ x hB]
  exact condDist_lipschitz_at_site_cylinder γ x y σ τ hdiff B hB

/-- The update at `x` does not depend on the spin at `x`. -/
theorem singleSiteApply_eq_of_eq_off (γ : GibbsSpec I S) (x : I) (f : SpinConfig I S → ℝ)
    (σ τ : SpinConfig I S) (hdiff : ∀ z, z ≠ x → σ z = τ z) :
    singleSiteApply γ x f σ = singleSiteApply γ x f τ := by
  unfold singleSiteApply
  rw [γ.consistent {x} σ τ fun z hz => hdiff z (by simpa using hz)]

/-- **One-step oscillation bound.** Let `c y` bound the change of `f` when only the spin at `y`
changes. After the update at `x`, the bound at `x` is `0`, and the bound at `y ≠ x` is
`c y + influenceCoeff γ x y * c x`. -/
theorem abs_singleSiteApply_sub_le (γ : GibbsSpec I S) (x : I) {f : SpinConfig I S → ℝ}
    (hf : Measurable f) {c : I → ℝ}
    (hc : ∀ (y : I) (σ τ : SpinConfig I S), (∀ z, z ≠ y → σ z = τ z) → |f σ - f τ| ≤ c y)
    (y : I) (σ τ : SpinConfig I S) (hdiff : ∀ z, z ≠ y → σ z = τ z) :
    |singleSiteApply γ x f σ - singleSiteApply γ x f τ| ≤
      if y = x then 0 else c y + influenceCoeff γ x y * c x := by
  split_ifs with hyx
  · subst hyx
    rw [singleSiteApply_eq_of_eq_off γ y f σ τ hdiff, sub_self, abs_zero]
  · have hcx : 0 ≤ c x := (abs_nonneg _).trans (hc x σ σ fun _ _ => rfl)
    have hmeas : ∀ ρ : SpinConfig I S, Measurable fun s : S => f (Function.update ρ x s) :=
      fun ρ => hf.comp (measurable_update ρ)
    have hosc : ∀ (ρ : SpinConfig I S) (s t : S),
        |f (Function.update ρ x s) - f (Function.update ρ x t)| ≤ c x := by
      intro ρ s t
      refine hc x _ _ fun z hz => ?_
      rw [Function.update_of_ne hz, Function.update_of_ne hz]
    set p := marginalAtSite (γ.condDist {x} σ) x with hp
    set q := marginalAtSite (γ.condDist {x} τ) x with hq
    -- Change the boundary condition inside `f`, with the law of the new spin fixed.
    have h1 : |∫ s, f (Function.update σ x s) ∂p - ∫ s, f (Function.update τ x s) ∂p| ≤ c y := by
      rw [← integral_sub (integrable_of_abs_sub_le p (hmeas σ) (hosc σ))
        (integrable_of_abs_sub_le p (hmeas τ) (hosc τ))]
      have hpt : ∀ s, ‖f (Function.update σ x s) - f (Function.update τ x s)‖ ≤ c y := by
        intro s
        refine hc y _ _ fun z hz => ?_
        by_cases hzx : z = x
        · subst hzx; simp
        · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
          exact hdiff z hz
      simpa using norm_integral_le_of_norm_le_const (μ := p) (ae_of_all _ hpt)
    -- Change the law of the new spin.
    have h2 : |∫ s, f (Function.update τ x s) ∂p - ∫ s, f (Function.update τ x s) ∂q| ≤
        influenceCoeff γ x y * c x := by
      refine (abs_integral_sub_integral_le_mul_tvDist p q (hmeas τ) (hosc τ)).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (tvDist_marginalAtSite_le_influenceCoeff γ x y σ τ hdiff) hcx
    rw [singleSiteApply_eq_integral_update γ x hf σ, singleSiteApply_eq_integral_update γ x hf τ]
    exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- **Locality.** Suppose `f` depends only on the spins in `A`, and the conditional marginal at `x`
depends only on the spins in `F`. Then the update at `x` depends only on the spins in
`(A \ {x}) ∪ F`. -/
theorem singleSiteApply_eq_of_eqOn (γ : GibbsSpec I S) (x : I) {f : SpinConfig I S → ℝ}
    (hf : Measurable f) (A F : Finset I)
    (hA : ∀ σ τ : SpinConfig I S, (∀ z ∈ A, σ z = τ z) → f σ = f τ)
    (hF : ∀ B : Set S, MeasurableSet B → ∀ σ τ : SpinConfig I S, (∀ z ∈ F, σ z = τ z) →
      (γ.condDist {x} σ ((· x) ⁻¹' B)).toReal = (γ.condDist {x} τ ((· x) ⁻¹' B)).toReal)
    (σ τ : SpinConfig I S) (hστ : ∀ z ∈ (A \ {x}) ∪ F, σ z = τ z) :
    singleSiteApply γ x f σ = singleSiteApply γ x f τ := by
  have hmarg : marginalAtSite (γ.condDist {x} σ) x = marginalAtSite (γ.condDist {x} τ) x := by
    ext B hB
    rw [marginalAtSite_apply _ x hB, marginalAtSite_apply _ x hB]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (hF B hB σ τ fun z hz => hστ z (Finset.mem_union_right _ hz))
  have hfun : ∀ s : S, f (Function.update σ x s) = f (Function.update τ x s) := by
    intro s
    refine hA _ _ fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
      exact hστ z (Finset.mem_union_left _ (by simp [hz, hzx]))
  rw [singleSiteApply_eq_integral_update γ x hf σ, singleSiteApply_eq_integral_update γ x hf τ,
    hmarg]
  simp only [hfun]

end

end SKEFTHawking.MarkovSemigroups
