/-
# Dobrushin's uniqueness theorem for finite range specifications

## What is proved

Let `γ` be a Gibbs specification on `I → S`, for an arbitrary site set `I` and an arbitrary
measurable spin space `S`. Assume that every row of the influence matrix has finite support, that
every row sums to at most `α`, and that the conditional marginal at each site `x` depends only on
the spins in the support of row `x`.

- `abs_integral_sub_integral_le_pow`: for `0 ≤ α ≤ 1`, the integrals of a measurable function of
  finitely many spins under two Gibbs measures differ by at most `α ^ n` times the sum of its site
  oscillation bounds, for every `n`.
- `gibbs_unique_of_influence_row_bound`: for `0 ≤ α < 1`, `γ` has at most one Gibbs measure.
- `dobrushin_uniqueness`: the same conclusion from `DobrushinCondition γ`. Only the
  row bound of that structure is used.
- `independentSpec` and `isGibbsMeasure_independentSpec_iff`: a control. For independent spins, on
  any site set, all hypotheses hold with `α = 0`, and the product measure is the only Gibbs measure.
  `fairCoin_control` is the case of fair coins indexed by `ℕ`.

The proof applies single site updates to a function of finitely many spins. An update does not
change the integral under a Gibbs measure, and a sweep over the current support multiplies the sum
of the oscillation bounds by at most `α`.

## What is not proved

The theorems say that there is at most one Gibbs measure. They do not prove existence, decay of
correlations, spatial mixing, a comparison of finite volumes with different boundary conditions, or
a mass gap. The dependence hypothesis `h_dep_F` is a real restriction: finite support of the
influence coefficients alone does not exclude dependence on the tail of the configuration, because
an influence coefficient only compares configurations that differ at one site. Together `hfinsupp`
and `h_dep_F` say that each conditional marginal depends on finitely many spins. The control here
has no interaction. `Dobrushin/InfinitePairs.lean` gives infinitely many interacting pairs with
nonzero influence; it is a product of finite systems.

The argument is the standard one. No novelty is claimed.

## References

- Dobrushin, "The description of a random field by means of conditional probabilities and
  conditions of its regularity," Theor. Prob. Appl. 13 (1968), 197-224
- Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter, 2011, Ch 8
-/

import Mathlib
import SKEFTHawking.MarkovSemigroups.Dobrushin.Sweep
import SKEFTHawking.MarkovSemigroups.Dobrushin.SingleSiteUpdate
import SKEFTHawking.MarkovSemigroups.Dobrushin.FiniteDependence

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory

noncomputable section

variable {I : Type*} [DecidableEq I] {S : Type*} [MeasurableSpace S]

/-! ## Uniqueness -/

/-- **Comparison of two Gibbs measures on functions of finitely many spins.** Let `f` be measurable
and depend only on the spins in `A`, and let `c` bound its site oscillations. If the rows of the
influence matrix sum to at most `α ≤ 1`, the integrals of `f` under two Gibbs measures differ by at
most `α ^ n * ∑ y ∈ A, c y`, for every `n`.

This is the estimate behind uniqueness. For `α < 1` the left side is therefore `0`, so this is not
a statement about decay of correlations. -/
theorem abs_integral_sub_integral_le_pow (γ : GibbsSpec I S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hfinsupp : ∀ x, (Function.support (influenceCoeff γ x ·)).Finite)
    (hrow : ∀ x, ∑' y, influenceCoeff γ x y ≤ α)
    (h_dep_F : ∀ (x : I) (B : Set S), MeasurableSet B → ∀ (σ τ : SpinConfig I S),
      (∀ y ∈ (hfinsupp x).toFinset, σ y = τ y) →
      (γ.condDist {x} σ ((· x) ⁻¹' B)).toReal = (γ.condDist {x} τ ((· x) ⁻¹' B)).toReal)
    (μ₁ μ₂ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsGibbsMeasure γ μ₁) (h₂ : IsGibbsMeasure γ μ₂)
    {f : SpinConfig I S → ℝ} (hf : Measurable f) (A : Finset I)
    (hA : ∀ σ τ : SpinConfig I S, (∀ z ∈ A, σ z = τ z) → f σ = f τ) {c : I → ℝ}
    (hc : ∀ (y : I) (σ τ : SpinConfig I S), (∀ z, z ≠ y → σ z = τ z) → |f σ - f τ| ≤ c y)
    (n : ℕ) :
    |∫ σ, f σ ∂μ₁ - ∫ σ, f σ ∂μ₂| ≤ α ^ n * ∑ y ∈ A, c y := by
  obtain ⟨σ₀⟩ : Nonempty (SpinConfig I S) := nonempty_of_isProbabilityMeasure μ₁
  -- The bounds restricted to `A` still bound the site oscillations.
  set c₀ : I → ℝ := fun y => if y ∈ A then c y else 0 with hc₀
  have hc₀_nonneg : ∀ y, 0 ≤ c₀ y := by
    intro y
    simp only [hc₀]
    split_ifs
    · exact (abs_nonneg _).trans (hc y σ₀ σ₀ fun _ _ => rfl)
    · exact le_rfl
  have hc₀_fin : (Function.support c₀).Finite := by
    refine A.finite_toSet.subset fun y hy => ?_
    by_contra hyA
    exact hy (ite_eq_right hyA)
  have hc₀_osc : ∀ (y : I) (σ τ : SpinConfig I S), (∀ z, z ≠ y → σ z = τ z) →
      |f σ - f τ| ≤ c₀ y := by
    intro y σ τ hστ
    by_cases hy : y ∈ A
    · simpa only [hc₀, ite_eq_left hy] using hc y σ τ hστ
    · rw [hA σ τ fun z hz => hστ z fun hzy => hy (hzy ▸ hz), sub_self, abs_zero]
      exact hc₀_nonneg y
  have hc₀_sum : ∑' y, c₀ y = ∑ y ∈ A, c y := by
    rw [tsum_eq_sum (s := A) fun y hy => ite_eq_right hy]
    exact Finset.sum_congr rfl fun y hy => ite_eq_left hy
  have hbdd : ∀ σ, |f σ| ≤ |f σ₀| + ∑ y ∈ A, c y := by
    intro σ
    have h1 := abs_sub_le_sum_of_eqOn A hA hc σ σ₀
    have h2 := abs_sub_abs_le_abs_sub (f σ) (f σ₀)
    linarith
  -- The property carried through the updates.
  let P : (I → ℝ) → Prop := fun b => ∃ g : SpinConfig I S → ℝ, Measurable g ∧
    (∃ M, ∀ σ, |g σ| ≤ M) ∧
    (∃ T : Finset I, ∀ σ τ : SpinConfig I S, (∀ z ∈ T, σ z = τ z) → g σ = g τ) ∧
    (∀ (y : I) (σ τ : SpinConfig I S), (∀ z, z ≠ y → σ z = τ z) → |g σ - g τ| ≤ b y) ∧
    ∫ σ, g σ ∂μ₁ - ∫ σ, g σ ∂μ₂ = ∫ σ, f σ ∂μ₁ - ∫ σ, f σ ∂μ₂
  have hstart : P c₀ := ⟨f, hf, ⟨_, hbdd⟩, ⟨A, hA⟩, hc₀_osc, rfl⟩
  have hstep : ∀ x b, (∀ y, 0 ≤ b y) → (Function.support b).Finite → P b →
      P (sweepStep (influenceCoeff γ) x b) := by
    rintro x b - - ⟨g, hg, ⟨M, hM⟩, ⟨T, hT⟩, hosc, hD⟩
    refine ⟨singleSiteApply γ x g, measurable_singleSiteApply γ x hg,
      ⟨M, abs_singleSiteApply_le γ x hM⟩,
      ⟨(T \ {x}) ∪ (hfinsupp x).toFinset,
        singleSiteApply_eq_of_eqOn γ x hg T _ hT (h_dep_F x)⟩,
      abs_singleSiteApply_sub_le γ x hg hosc, ?_⟩
    rw [integral_singleSiteApply γ μ₁ h₁ x hg hM, integral_singleSiteApply γ μ₂ h₂ x hg hM, hD]
  obtain ⟨b, hb0, hbfin, ⟨g, hg, -, ⟨T, hT⟩, hosc, hD⟩, hble⟩ :=
    exists_majorant_le_pow (influenceCoeff_nonneg γ) hfinsupp hα0 hα1 hrow hstep
      hc₀_nonneg hc₀_fin hstart n
  rw [← hD, ← hc₀_sum]
  calc |∫ σ, g σ ∂μ₁ - ∫ σ, g σ ∂μ₂|
      ≤ (∑' y, b y) * tvDist μ₁ μ₂ :=
        abs_integral_sub_integral_le_mul_tvDist μ₁ μ₂ hg
          (abs_sub_le_tsum_of_eqOn T hT hosc hbfin)
    _ ≤ ∑' y, b y := mul_le_of_le_one_right (tsum_nonneg hb0) (tvDist_le_one μ₁ μ₂)
    _ ≤ _ := hble

/-- **Dobrushin's uniqueness theorem, finite range, row form.** If the rows of the influence matrix
have finite support and sum to at most `α < 1`, and the conditional marginal at each site depends
only on the spins in the support of its row, then the specification has at most one Gibbs measure.

The site set and the measurable spin space are arbitrary. Existence of a Gibbs measure, decay of
correlations and a mass gap are not claimed. The hypothesis `h_dep_F` does not follow from
`hfinsupp`, which allows dependence on the tail of the configuration. -/
theorem gibbs_unique_of_influence_row_bound (γ : GibbsSpec I S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hfinsupp : ∀ x, (Function.support (influenceCoeff γ x ·)).Finite)
    (hrow : ∀ x, ∑' y, influenceCoeff γ x y ≤ α)
    (h_dep_F : ∀ (x : I) (B : Set S), MeasurableSet B → ∀ (σ τ : SpinConfig I S),
      (∀ y ∈ (hfinsupp x).toFinset, σ y = τ y) →
      (γ.condDist {x} σ ((· x) ⁻¹' B)).toReal = (γ.condDist {x} τ ((· x) ⁻¹' B)).toReal)
    (μ₁ μ₂ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsGibbsMeasure γ μ₁) (h₂ : IsGibbsMeasure γ μ₂) : μ₁ = μ₂ := by
  refine measure_eq_of_forall_integral_eq μ₁ μ₂ fun A f hf h0 h1 hA => ?_
  have hosc : ∀ (y : I) (σ τ : SpinConfig I S), (∀ z, z ≠ y → σ z = τ z) →
      |f σ - f τ| ≤ (fun _ : I => (1 : ℝ)) y := fun _ σ τ _ =>
    abs_le.mpr ⟨by linarith [h0 σ, h1 τ], by linarith [h1 σ, h0 τ]⟩
  have hbound := abs_integral_sub_integral_le_pow γ hα0 hα1.le hfinsupp hrow h_dep_F μ₁ μ₂ h₁ h₂
    hf A hA hosc
  have hlim : Filter.Tendsto (fun n : ℕ => α ^ n * ∑ _y ∈ A, (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const (∑ _y ∈ A, (1 : ℝ))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hlim hbound))

/-- **Dobrushin's uniqueness theorem for finite range specifications.** Under
`DobrushinCondition γ`, with rows of finite support that carry the dependence of the conditional
marginals, there is at most one Gibbs measure. Of `DobrushinCondition` only `0 ≤ α < 1` and the row
bound are used. Existence of a Gibbs measure is not claimed. -/
theorem dobrushin_uniqueness (γ : GibbsSpec I S) (hD : DobrushinCondition γ)
    (hfinsupp : ∀ x, (Function.support (influenceCoeff γ x ·)).Finite)
    (h_dep_F : ∀ (x : I) (B : Set S), MeasurableSet B → ∀ (σ τ : SpinConfig I S),
      (∀ y ∈ (hfinsupp x).toFinset, σ y = τ y) →
      (γ.condDist {x} σ ((· x) ⁻¹' B)).toReal = (γ.condDist {x} τ ((· x) ⁻¹' B)).toReal)
    (μ₁ μ₂ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsGibbsMeasure γ μ₁) (h₂ : IsGibbsMeasure γ μ₂) : μ₁ = μ₂ :=
  gibbs_unique_of_influence_row_bound γ hD.hα_pos hD.hα_lt hfinsupp hD.row_bound h_dep_F
    μ₁ μ₂ h₁ h₂

/-! ## Control: independent spins -/

/-- The configuration equal to `ω` on `Λ` and to `σ` off `Λ`. -/
def overrideOn (Λ : Finset I) (σ ω : SpinConfig I S) : SpinConfig I S :=
  fun x => if x ∈ Λ then ω x else σ x

lemma measurable_overrideOn (Λ : Finset I) :
    Measurable fun p : SpinConfig I S × SpinConfig I S => overrideOn Λ p.1 p.2 := by
  refine Measurable.of_eval fun x => ?_
  by_cases hx : x ∈ Λ
  · simp only [overrideOn, ite_eq_left hx]
    exact (measurable_pi_apply x).comp measurable_snd
  · simp only [overrideOn, ite_eq_right hx]
    exact (measurable_pi_apply x).comp measurable_fst

lemma measurable_overrideOn_right (Λ : Finset I) (σ : SpinConfig I S) :
    Measurable (overrideOn Λ σ) :=
  (measurable_overrideOn Λ).comp measurable_prodMk_left

/-- **Independent spins.** The spins in `Λ` are drawn independently, the one at `x` with law `ν x`,
and the spins off `Λ` are those of the boundary condition. -/
def independentSpec (ν : I → Measure S) [∀ x, IsProbabilityMeasure (ν x)] : GibbsSpec I S where
  condDist Λ σ := (Measure.infinitePi ν).map (overrideOn Λ σ)
  isProb Λ σ := Measure.isProbabilityMeasure_map (measurable_overrideOn_right Λ σ).aemeasurable
  consistent Λ σ τ h := by
    congr 1
    funext ω x
    by_cases hx : x ∈ Λ
    · simp [overrideOn, hx]
    · simp [overrideOn, hx, h x hx]
  proper Λ σ := by
    have := Measure.isProbabilityMeasure_map (μ := Measure.infinitePi ν)
      (measurable_overrideOn_right Λ σ).aemeasurable
    refine le_antisymm prob_le_one ?_
    refine le_trans (le_of_eq ?_)
      (Measure.le_map_apply (measurable_overrideOn_right Λ σ).aemeasurable _)
    rw [← measure_univ (μ := Measure.infinitePi ν)]
    congr 1
    refine (Set.eq_univ_of_forall fun ω x hx => ?_).symm
    simp [overrideOn, hx]
  measurable_condDist Λ A hA := by
    have h := measurable_measure_prodMk_left (ν := Measure.infinitePi ν)
      (measurable_overrideOn Λ hA)
    simp only [Measure.map_apply (measurable_overrideOn_right Λ _) hA]
    exact h.ennreal_toReal

variable (ν : I → Measure S) [∀ x, IsProbabilityMeasure (ν x)]

/-- Resampling the spins in `Λ` independently preserves the product measure. -/
lemma map_overrideOn_infinitePi (Λ : Finset I) :
    ((Measure.infinitePi ν).prod (Measure.infinitePi ν)).map
      (fun p => overrideOn Λ p.1 p.2) = Measure.infinitePi ν := by
  refine Measure.eq_infinitePi ν fun s t ht => ?_
  rw [Measure.map_apply (measurable_overrideOn Λ) (.pi s.countable_toSet ht)]
  have hset : (fun p : SpinConfig I S × SpinConfig I S => overrideOn Λ p.1 p.2) ⁻¹'
      (Set.pi s t) = (Set.pi ↑(s.filter (· ∉ Λ)) t) ×ˢ (Set.pi ↑(s.filter (· ∈ Λ)) t) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe,
      Finset.mem_filter, overrideOn]
    constructor
    · intro h
      exact ⟨fun x hx => by simpa [hx.2] using h x hx.1, fun x hx => by simpa [hx.2] using h x hx.1⟩
    · rintro ⟨h1, h2⟩ x hx
      by_cases hxΛ : x ∈ Λ
      · simpa [hxΛ] using h2 x ⟨hx, hxΛ⟩
      · simpa [hxΛ] using h1 x ⟨hx, hxΛ⟩
  rw [hset, Measure.prod_prod,
    Measure.infinitePi_pi ν fun x hx => ht x (Finset.mem_filter.mp hx).1,
    Measure.infinitePi_pi ν fun x hx => ht x (Finset.mem_filter.mp hx).1, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ Λ) fun x => ν x (t x)

/-- The product measure is a Gibbs measure for independent spins. -/
theorem isGibbsMeasure_infinitePi :
    IsGibbsMeasure (independentSpec ν) (Measure.infinitePi ν) where
  dlr Λ A hA := by
    have hS := measurable_overrideOn (S := S) Λ hA
    have hcond : ∀ σ, (independentSpec ν).condDist Λ σ A = Measure.infinitePi ν
        (Prod.mk σ ⁻¹' ((fun p : SpinConfig I S × SpinConfig I S => overrideOn Λ p.1 p.2) ⁻¹' A)) :=
      fun σ => Measure.map_apply (measurable_overrideOn_right Λ σ) hA
    simp only [hcond]
    rw [integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (ae_of_all _ fun σ => measure_lt_top _ _), ← Measure.prod_apply hS,
      ← Measure.map_apply (measurable_overrideOn Λ) hA, map_overrideOn_infinitePi ν Λ]

/-- For independent spins the conditional marginal at `x` is `ν x`, for every boundary condition. -/
lemma marginalAtSite_independentSpec (x : I) (σ : SpinConfig I S) :
    marginalAtSite ((independentSpec ν).condDist {x} σ) x = ν x := by
  have h : ((fun τ : SpinConfig I S => τ x) ∘ overrideOn {x} σ) = fun ω => ω x := by
    funext ω
    simp [overrideOn]
  change ((Measure.infinitePi ν).map (overrideOn {x} σ)).map (fun τ => τ x) = ν x
  rw [Measure.map_map (measurable_pi_apply x) (measurable_overrideOn_right {x} σ), h,
    Measure.infinitePi_map_eval]

/-- Independent spins have no influence on each other. -/
theorem influenceCoeff_independentSpec (x y : I) :
    influenceCoeff (independentSpec ν) x y = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (influenceCoeff_nonneg _ x y)
  rintro _ ⟨σ, τ, -, rfl⟩
  refine csSup_le (tvDist_set_nonempty _ _) ?_
  rintro _ ⟨B, -, rfl⟩
  rw [marginalAtSite_independentSpec, marginalAtSite_independentSpec, sub_self, abs_zero]

/-- **Control: the hypotheses can be satisfied on any site set.** For independent spins
`gibbs_unique_of_influence_row_bound` applies with `α = 0`, and the product measure is the unique
Gibbs measure. All influence coefficients are `0`, so this does not test the theorem on an
interacting specification. -/
theorem isGibbsMeasure_independentSpec_iff (μ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ] :
    IsGibbsMeasure (independentSpec ν) μ ↔ μ = Measure.infinitePi ν := by
  constructor
  · intro h
    refine gibbs_unique_of_influence_row_bound (independentSpec ν) le_rfl zero_lt_one
      (fun x => ?_) (fun x => ?_) (fun x B hB σ τ _ => ?_) μ _ h (isGibbsMeasure_infinitePi ν)
    · simp [influenceCoeff_independentSpec, Function.support]
    · simp [influenceCoeff_independentSpec]
    · have hm : ∀ ρ, (independentSpec ν).condDist {x} ρ ((· x) ⁻¹' B) = ν x B := fun ρ => by
        rw [← marginalAtSite_apply _ x hB, marginalAtSite_independentSpec]
      rw [hm σ, hm τ]
  · rintro rfl
    exact isGibbsMeasure_infinitePi ν

/-- The law of a fair coin. -/
def fairCoin : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

instance fairCoin.isProbabilityMeasure : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

/-- **Control on an infinite site set.** For independent fair coins indexed by `ℕ`, a probability
measure is Gibbs exactly if it is the product measure, and under that measure each spin is `true`
with probability `1/2`. So the unique Gibbs measure is not a point mass. -/
theorem fairCoin_control :
    (∀ (μ : Measure (SpinConfig ℕ Bool)) [IsProbabilityMeasure μ],
      IsGibbsMeasure (independentSpec fun _ : ℕ => fairCoin) μ ↔
        μ = Measure.infinitePi fun _ => fairCoin) ∧
    ∀ n : ℕ, Measure.infinitePi (fun _ : ℕ => fairCoin) {σ | σ n = true} = 1 / 2 := by
  refine ⟨fun μ _ => isGibbsMeasure_independentSpec_iff _ μ, fun n => ?_⟩
  have h : (Measure.infinitePi fun _ : ℕ => fairCoin).map (fun σ => σ n) {true} =
      fairCoin {true} := by rw [Measure.infinitePi_map_eval]
  rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _)] at h
  refine Eq.trans h ?_
  simp [fairCoin]

end

end SKEFTHawking.MarkovSemigroups
