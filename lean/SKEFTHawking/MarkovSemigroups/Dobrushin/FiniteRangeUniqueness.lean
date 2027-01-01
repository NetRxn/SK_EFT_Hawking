/-
# Uniqueness for finite range specifications, and two counterexamples

## What is proved

Let `γ` be a Gibbs specification on `I → S`, for an arbitrary site set `I` and an arbitrary
measurable spin space `S`. Call `γ` of finite range (`FiniteRange`) if the conditional law of the
spin at each site `x` depends only on the spins in some finite set `F x`.

- `influenceCoeff_eq_zero_of_notMem`: the influence coefficient of `y` on `x` is `0` outside `F x`.
- `toReal_condDist_eq_of_eqOn_support`: if the law at `x` depends only on a finite set of spins, it
  depends only on the spins in the support of row `x` of the influence matrix.
- `gibbs_unique_of_finiteRange`: if `γ` has finite range and every row of the influence matrix sums
  to at most `α < 1`, there is at most one Gibbs measure. This replaces the two hypotheses of
  `gibbs_unique_of_influence_row_bound` on the support by the one hypothesis of finite range.
- `tailSpec_not_unique`: finite range cannot be dropped. `tailSpec` is a specification on `ℕ → Bool`
  with all influence coefficients `0` and two Gibbs measures. The spins in `Λ` are set to `true` if
  the configuration has infinitely many `true` spins, and to `false` otherwise.
- `copySpec_not_unique`: `α < 1` cannot be replaced by `α ≤ 1`. `copySpec` is a finite range
  specification on `ℕ → Bool` with every row sum equal to `1` and two Gibbs measures. Each site in
  `Λ` copies the spin at the first later site outside `Λ`.
- `UpdateRule.integral_spec`: both examples also satisfy the consistency of the conditional
  distributions for nested regions, which is part of the usual definition of a specification but
  not a field of `GibbsSpec`.
- `ymGibbsSpec_unique`: the Wilson specification on a finite lattice has at most one Gibbs measure,
  at every coupling.

## What is not proved

Existence of a Gibbs measure, decay of correlations and a mass gap are not claimed. The two examples
are deterministic: their conditional distributions are point masses. They show that a hypothesis
cannot be dropped for general specifications. They say nothing about specifications with positive
densities. The arguments are standard, and no novelty is claimed.

## References

- Dobrushin, "The description of a random field by means of conditional probabilities and
  conditions of its regularity," Theor. Prob. Appl. 13 (1968), 197-224
- Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter, 2011, Ch 8
-/

import Mathlib
import SKEFTHawking.LatticeGauge.Gibbs.YMSpec
import SKEFTHawking.MarkovSemigroups.Dobrushin.InfinitePairs
import SKEFTHawking.MarkovSemigroups.Dobrushin.UniquenessTheorem

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory

noncomputable section

/-! ## Uniqueness from finite range -/

section FiniteRange

variable {I : Type*} [DecidableEq I] {S : Type*} [MeasurableSpace S]

/-- A specification has finite range if the conditional law of the spin at each site depends only on
the spins in some finite set of sites. No uniform bound on these sets is required. -/
def FiniteRange (γ : GibbsSpec I S) : Prop :=
  ∀ x, ∃ F : Finset I, ∀ B : Set S, MeasurableSet B → ∀ σ τ : SpinConfig I S,
    (∀ y ∈ F, σ y = τ y) →
      (γ.condDist {x} σ ((· x) ⁻¹' B)).toReal = (γ.condDist {x} τ ((· x) ⁻¹' B)).toReal

/-- If a change of the spin at `y` never changes the conditional law at `x`, the influence
coefficient is `0`. -/
lemma influenceCoeff_eq_zero (γ : GibbsSpec I S) {x y : I}
    (h : ∀ σ τ : SpinConfig I S, (∀ z, z ≠ y → σ z = τ z) →
      marginalAtSite (γ.condDist {x} σ) x = marginalAtSite (γ.condDist {x} τ) x) :
    influenceCoeff γ x y = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (influenceCoeff_nonneg γ x y)
  rintro _ ⟨σ, τ, hστ, rfl⟩
  refine csSup_le (tvDist_set_nonempty _ _) ?_
  rintro _ ⟨B, -, rfl⟩
  rw [h σ τ hστ, sub_self, abs_zero]

/-- If the conditional law at `x` depends only on the spins in `F`, sites outside `F` have influence
coefficient `0` on `x`. -/
theorem influenceCoeff_eq_zero_of_notMem (γ : GibbsSpec I S) {x y : I} {F : Finset I}
    (hF : ∀ B : Set S, MeasurableSet B → ∀ σ τ : SpinConfig I S, (∀ z ∈ F, σ z = τ z) →
      (γ.condDist {x} σ ((· x) ⁻¹' B)).toReal = (γ.condDist {x} τ ((· x) ⁻¹' B)).toReal)
    (hy : y ∉ F) : influenceCoeff γ x y = 0 := by
  refine influenceCoeff_eq_zero γ fun σ τ hστ => ?_
  ext B hB
  rw [marginalAtSite_apply _ x hB, marginalAtSite_apply _ x hB]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (hF B hB σ τ fun z hz => hστ z fun hzy => hy (hzy ▸ hz))

/-- **Dependence on the support.** If the conditional law at `x` depends only on the spins in some
finite set `F`, it depends only on the spins at sites with nonzero influence coefficient on `x`.
Without the finite set this is false, see `tailSpec_not_unique`. -/
theorem toReal_condDist_eq_of_eqOn_support (γ : GibbsSpec I S) {x : I} {F : Finset I}
    (hF : ∀ B : Set S, MeasurableSet B → ∀ σ τ : SpinConfig I S, (∀ z ∈ F, σ z = τ z) →
      (γ.condDist {x} σ ((· x) ⁻¹' B)).toReal = (γ.condDist {x} τ ((· x) ⁻¹' B)).toReal)
    {B : Set S} (hB : MeasurableSet B) {σ τ : SpinConfig I S}
    (hστ : ∀ y, influenceCoeff γ x y ≠ 0 → σ y = τ y) :
    (γ.condDist {x} σ ((· x) ⁻¹' B)).toReal = (γ.condDist {x} τ ((· x) ⁻¹' B)).toReal := by
  classical
  rw [hF B hB τ (fun z => if z ∈ F then τ z else σ z) fun z hz => by simp [hz]]
  have h := abs_sub_le_sum_of_eq_off
    (f := fun ρ : SpinConfig I S => (γ.condDist {x} ρ ((· x) ⁻¹' B)).toReal)
    (fun y σ τ hdiff => condDist_lipschitz_at_site_cylinder γ x y σ τ hdiff B hB)
    (F.filter fun y => influenceCoeff γ x y = 0) σ (fun z => if z ∈ F then τ z else σ z)
    fun z hz => by
      by_cases hzF : z ∈ F
      · simpa [hzF] using hστ z fun h0 => hz (Finset.mem_filter.2 ⟨hzF, h0⟩)
      · simp [hzF]
  rw [Finset.sum_congr rfl fun y hy => (Finset.mem_filter.1 hy).2, Finset.sum_const_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- **Dobrushin's uniqueness theorem for finite range specifications, row form.** If the conditional
law at each site depends only on finitely many spins, and the rows of the influence matrix sum to at
most `α < 1`, there is at most one Gibbs measure. The site set and the measurable spin space are
arbitrary. Existence of a Gibbs measure is not claimed.

Neither hypothesis can be dropped: see `tailSpec_not_unique` and `copySpec_not_unique`. -/
theorem gibbs_unique_of_finiteRange (γ : GibbsSpec I S) (hF : FiniteRange γ) {α : ℝ} (hα : α < 1)
    (hrow : ∀ x, ∑' y, influenceCoeff γ x y ≤ α)
    (μ₁ μ₂ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsGibbsMeasure γ μ₁) (h₂ : IsGibbsMeasure γ μ₂) : μ₁ = μ₂ := by
  choose F hF using hF
  have hfin : ∀ x, (Function.support (influenceCoeff γ x ·)).Finite := fun x =>
    (F x).finite_toSet.subset fun y hy => by
      by_contra h
      exact hy (influenceCoeff_eq_zero_of_notMem γ (hF x) h)
  refine gibbs_unique_of_influence_row_bound γ (le_max_right α 0) (max_lt hα one_pos) hfin
    (fun x => (hrow x).trans (le_max_left α 0)) (fun x B hB σ τ h => ?_) μ₁ μ₂ h₁ h₂
  exact toReal_condDist_eq_of_eqOn_support γ (hF x) hB fun y hy => h y (by simpa using hy)

/-- **The hypotheses can hold with interaction on an infinite site set.** For the Ising pairs
`InfinitePairs.pairSpec` the law at a site depends only on the partner, and the row sums are
`|tanh K| < 1`. -/
example {ι : Type*} [DecidableEq ι] (K : ℝ) (μ : Measure (SpinConfig (ι × Bool) Bool))
    [IsProbabilityMeasure μ] (h : IsGibbsMeasure (InfinitePairs.pairSpec ι K) μ) :
    μ = InfinitePairs.pairMeasure ι K := by
  refine gibbs_unique_of_finiteRange _ (fun x => ⟨{InfinitePairs.partner x}, fun B hB σ τ hp => ?_⟩)
    (Real.abs_tanh_lt_one K)
    (fun x => (InfinitePairs.tsum_influenceCoeff_pairSpec K x).le) μ _ h
    (InfinitePairs.isGibbsMeasure_pairMeasure K)
  have h0 := InfinitePairs.tvDist_pairSpec K x σ τ
  rw [ite_eq_left (hp _ (Finset.mem_singleton_self _))] at h0
  rw [← marginalAtSite_apply _ x hB, ← marginalAtSite_apply _ x hB, eq_of_tvDist_eq_zero _ _ h0]

end FiniteRange

/-! ## Deterministic specifications -/

/-- A rule that resets the spins in `Λ` as a function of the spins outside `Λ`. Resetting a smaller
region after a larger one changes nothing. -/
structure UpdateRule (I S : Type*) [MeasurableSpace S] where
  /-- The configuration after resetting the spins in `Λ`. -/
  update : Finset I → SpinConfig I S → SpinConfig I S
  /-- The reset configuration is a measurable function of the configuration. -/
  measurable_update : ∀ Λ, Measurable (update Λ)
  /-- The reset configuration depends only on the spins outside `Λ`. -/
  update_congr : ∀ Λ σ τ, (∀ x, x ∉ Λ → σ x = τ x) → update Λ σ = update Λ τ
  /-- Spins outside `Λ` are not changed. -/
  update_of_notMem : ∀ Λ σ x, x ∉ Λ → update Λ σ x = σ x
  /-- Resetting a smaller region after a larger one changes nothing. -/
  update_update : ∀ Λ Δ σ, Λ ⊆ Δ → update Λ (update Δ σ) = update Δ σ

namespace UpdateRule

variable {I : Type*} [DecidableEq I] {S : Type*} [MeasurableSpace S] (r : UpdateRule I S)

/-- The specification whose conditional distributions are the point masses at the reset
configurations. -/
def spec : GibbsSpec I S where
  condDist Λ σ := Measure.dirac (r.update Λ σ)
  isProb _ _ := Measure.dirac.isProbabilityMeasure
  consistent Λ σ τ h := by rw [r.update_congr Λ σ τ h]
  proper Λ σ := Measure.dirac_apply_of_mem fun x hx => r.update_of_notMem Λ σ x hx
  measurable_condDist Λ A hA := by
    simp only [Measure.dirac_apply' _ hA]
    exact ((measurable_one.indicator hA).comp (r.measurable_update Λ)).ennreal_toReal

lemma spec_condDist (Λ : Finset I) (σ : SpinConfig I S) :
    r.spec.condDist Λ σ = Measure.dirac (r.update Λ σ) := rfl

lemma integral_dirac_spec (Λ : Finset I) {A : Set (SpinConfig I S)} (hA : MeasurableSet A)
    (ρ : SpinConfig I S) :
    ∫ τ, (r.spec.condDist Λ τ A).toReal ∂(Measure.dirac ρ) = (r.spec.condDist Λ ρ A).toReal :=
  integral_dirac' _ _ (r.spec.measurable_condDist Λ A hA).stronglyMeasurable

/-- **Consistency for nested regions.** For `Λ ⊆ Δ` the conditional distribution on `Δ` is preserved
by resampling `Λ`. -/
theorem integral_spec {Λ Δ : Finset I} (h : Λ ⊆ Δ) (σ : SpinConfig I S)
    {A : Set (SpinConfig I S)} (hA : MeasurableSet A) :
    ∫ τ, (r.spec.condDist Λ τ A).toReal ∂(r.spec.condDist Δ σ) =
      (r.spec.condDist Δ σ A).toReal := by
  rw [r.spec_condDist Δ, integral_dirac_spec r Λ hA, r.spec_condDist Λ, r.update_update Λ Δ σ h]

/-- The point mass at a configuration that no reset changes is a Gibbs measure. -/
theorem isGibbsMeasure_dirac {ρ : SpinConfig I S} (h : ∀ Λ, r.update Λ ρ = ρ) :
    IsGibbsMeasure r.spec (Measure.dirac ρ) where
  dlr Λ A hA := by rw [integral_dirac_spec r Λ hA, r.spec_condDist, h]

lemma marginalAtSite_spec (x : I) (σ : SpinConfig I S) :
    marginalAtSite (r.spec.condDist {x} σ) x = Measure.dirac (r.update {x} σ x) :=
  Measure.map_dirac' (measurable_pi_apply x) _

end UpdateRule

/-! ## Finite range cannot be dropped -/

open Classical in
/-- This is `true` if the configuration has infinitely many `true` spins, and `false` otherwise. -/
def tailValue (σ : SpinConfig ℕ Bool) : Bool := decide (∃ᶠ n in Filter.atTop, σ n = true)

/-- Changing finitely many spins does not change the tail value. -/
lemma tailValue_congr (Λ : Finset ℕ) {σ τ : SpinConfig ℕ Bool} (h : ∀ x, x ∉ Λ → σ x = τ x) :
    tailValue σ = tailValue τ := by
  have hev : ∀ᶠ n in Filter.atTop, (σ n = true ↔ τ n = true) := by
    filter_upwards [Filter.eventually_gt_atTop (Λ.sup id)] with n hn
    rw [h n fun hnΛ => absurd (Finset.le_sup (f := id) hnΛ) (not_le.2 hn)]
  exact decide_eq_decide.2 (Filter.frequently_congr hev)

/-- The tail value is measurable. -/
lemma measurable_tailValue : Measurable tailValue := by
  refine measurable_to_bool ?_
  have h : tailValue ⁻¹' {true} =
      Filter.limsup (fun n : ℕ => {σ : SpinConfig ℕ Bool | σ n = true}) Filter.atTop := by
    ext σ
    rw [Filter.mem_limsup_iff_frequently_mem]
    simp [tailValue]
  rw [h]
  exact MeasurableSet.measurableSet_limsup fun n =>
    measurableSet_eq_fun (measurable_pi_apply n) measurable_const

/-- The tail value of a constant configuration is the constant. -/
lemma tailValue_const (b : Bool) : tailValue (fun _ => b) = b := by
  have h : (Filter.atTop : Filter ℕ).NeBot := inferInstance
  cases b <;> simp [tailValue, h]

/-- All spins in `Λ` are set to the tail value. -/
def tailRule : UpdateRule ℕ Bool where
  update Λ σ x := if x ∈ Λ then tailValue σ else σ x
  measurable_update Λ := Measurable.of_eval fun x => by
    split_ifs
    · exact measurable_tailValue
    · exact measurable_pi_apply x
  update_congr Λ σ τ h := by
    funext x
    split_ifs with hx
    · exact tailValue_congr Λ h
    · exact h x hx
  update_of_notMem Λ σ x hx := by simp [hx]
  update_update Λ Δ σ h := by
    have hv : tailValue (fun x => if x ∈ Δ then tailValue σ else σ x) = tailValue σ :=
      tailValue_congr Δ fun x hx => by simp [hx]
    funext x
    by_cases hx : x ∈ Λ
    · simp [hx, h hx, hv]
    · simp [hx]

/-- The specification on `ℕ → Bool` that sets the spins in `Λ` to `true` if the configuration has
infinitely many `true` spins and to `false` otherwise. -/
def tailSpec : GibbsSpec ℕ Bool := tailRule.spec

/-- The point masses at the two constant configurations are different. -/
lemma dirac_const_ne : (Measure.dirac fun _ => true : Measure (SpinConfig ℕ Bool)) ≠
    Measure.dirac fun _ => false :=
  dirac_ne_dirac fun h => Bool.false_ne_true (congrFun h 0).symm

/-- **Finite range cannot be dropped in `gibbs_unique_of_finiteRange`.** All influence coefficients
of `tailSpec` are `0`, so the row bound holds with `α = 0`, but `tailSpec` has two Gibbs measures,
the point masses at the two constant configurations. By the uniqueness theorem `tailSpec` does not
have finite range. -/
theorem tailSpec_not_unique :
    (∀ x y, influenceCoeff tailSpec x y = 0) ∧
      IsGibbsMeasure tailSpec (Measure.dirac fun _ => true) ∧
      IsGibbsMeasure tailSpec (Measure.dirac fun _ => false) ∧
      (Measure.dirac fun _ => true : Measure (SpinConfig ℕ Bool)) ≠
        Measure.dirac (fun _ => false) ∧
      ¬ FiniteRange tailSpec := by
  have h0 : ∀ x y, influenceCoeff tailSpec x y = 0 := fun x y =>
    influenceCoeff_eq_zero tailSpec fun σ τ hστ => by
      rw [tailSpec, tailRule.marginalAtSite_spec, tailRule.marginalAtSite_spec]
      simp only [tailRule, Finset.mem_singleton, ite_true]
      rw [tailValue_congr {y} fun z hz => hστ z (by simpa using hz)]
  have hG : ∀ b : Bool, IsGibbsMeasure tailSpec (Measure.dirac fun _ => b) := fun b =>
    tailRule.isGibbsMeasure_dirac fun Λ => by
      funext x
      simp [tailRule, tailValue_const]
  exact ⟨h0, hG true, hG false, dirac_const_ne, fun hF => dirac_const_ne
    (gibbs_unique_of_finiteRange tailSpec hF zero_lt_one (fun x => by simp [h0]) _ _
      (hG true) (hG false))⟩

/-! ## The row bound must be strict -/

lemma exists_gt_notMem (Λ : Finset ℕ) (x : ℕ) : ∃ y, x < y ∧ y ∉ Λ :=
  ⟨Λ.sup id + x + 1, by omega, fun h => by
    have h1 : Λ.sup id + x + 1 ≤ Λ.sup id := Finset.le_sup (f := id) h
    omega⟩

/-- The first site after `x` that is not in `Λ`. -/
def nextOff (Λ : Finset ℕ) (x : ℕ) : ℕ := Nat.find (exists_gt_notMem Λ x)

lemma lt_nextOff (Λ : Finset ℕ) (x : ℕ) : x < nextOff Λ x :=
  (Nat.find_spec (exists_gt_notMem Λ x)).1

lemma nextOff_notMem (Λ : Finset ℕ) (x : ℕ) : nextOff Λ x ∉ Λ :=
  (Nat.find_spec (exists_gt_notMem Λ x)).2

lemma mem_of_lt_nextOff {Λ : Finset ℕ} {x z : ℕ} (h1 : x < z) (h2 : z < nextOff Λ x) : z ∈ Λ := by
  by_contra h
  exact Nat.find_min (exists_gt_notMem Λ x) h2 ⟨h1, h⟩

lemma nextOff_eq {Λ : Finset ℕ} {x y : ℕ} (h1 : x < y) (h2 : y ∉ Λ)
    (h3 : ∀ z, x < z → z < y → z ∈ Λ) : nextOff Λ x = y := by
  refine le_antisymm (Nat.find_min' _ ⟨h1, h2⟩) (not_lt.1 fun h => ?_)
  exact nextOff_notMem Λ x (h3 _ (lt_nextOff Λ x) h)

lemma nextOff_singleton (x : ℕ) : nextOff {x} x = x + 1 :=
  nextOff_eq (Nat.lt_succ_self x) (by simp) fun z h1 h2 => by omega

/-- Each site in `Λ` copies the spin at the first later site outside `Λ`. -/
def copyRule : UpdateRule ℕ Bool where
  update Λ σ x := if x ∈ Λ then σ (nextOff Λ x) else σ x
  measurable_update Λ := Measurable.of_eval fun x => by
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_pi_apply x
  update_congr Λ σ τ h := by
    funext x
    split_ifs with hx
    · exact h _ (nextOff_notMem Λ x)
    · exact h x hx
  update_of_notMem Λ σ x hx := by simp [hx]
  update_update Λ Δ σ h := by
    funext x
    by_cases hx : x ∈ Λ
    · simp only [hx, h hx, ite_true]
      have hlt := lt_nextOff Λ x
      have hbetween : ∀ z, x < z → z < nextOff Λ x → z ∈ Δ := fun z h1 h2 =>
        h (mem_of_lt_nextOff h1 h2)
      split_ifs with hy
      · congr 1
        refine (nextOff_eq (hlt.trans (lt_nextOff Δ _)) (nextOff_notMem Δ _) fun z h1 h2 => ?_).symm
        rcases lt_trichotomy z (nextOff Λ x) with h3 | h3 | h3
        · exact hbetween z h1 h3
        · exact h3 ▸ hy
        · exact mem_of_lt_nextOff h3 h2
      · rw [nextOff_eq hlt hy hbetween]
    · simp [hx]

/-- The specification on `ℕ → Bool` in which each site in `Λ` copies the spin at the first later
site outside `Λ`. -/
def copySpec : GibbsSpec ℕ Bool := copyRule.spec

/-- The conditional law at `x` is the point mass at the spin of `x + 1`. -/
lemma marginalAtSite_copySpec (x : ℕ) (σ : SpinConfig ℕ Bool) :
    marginalAtSite (copySpec.condDist {x} σ) x = Measure.dirac (σ (x + 1)) := by
  rw [copySpec, copyRule.marginalAtSite_spec]
  simp [copyRule, nextOff_singleton]

/-- The influence coefficient of `y` on `x` is `1` for `y = x + 1` and `0` otherwise. -/
theorem influenceCoeff_copySpec (x y : ℕ) :
    influenceCoeff copySpec x y = if y = x + 1 then 1 else 0 := by
  split_ifs with hy
  · subst hy
    refine le_antisymm (influenceCoeff_le_one _ _ _) ?_
    refine le_trans ?_ (tvDist_marginalAtSite_le_influenceCoeff copySpec x (x + 1) (fun _ => true)
      (Function.update (fun _ => true) (x + 1) false) fun z hz => by simp [hz])
    refine le_trans ?_ (abs_toReal_sub_le_tvDist _ _ {true} (measurableSet_singleton true))
    rw [marginalAtSite_copySpec, marginalAtSite_copySpec]
    simp
  · refine influenceCoeff_eq_zero copySpec fun σ τ hστ => ?_
    rw [marginalAtSite_copySpec, marginalAtSite_copySpec, hστ _ (Ne.symm hy)]

/-- **The bound `α < 1` cannot be replaced by `α ≤ 1` in `gibbs_unique_of_finiteRange`.** The
specification `copySpec` has finite range and every row of its influence matrix sums to exactly `1`,
but it has two Gibbs measures, the point masses at the two constant configurations. -/
theorem copySpec_not_unique :
    FiniteRange copySpec ∧ (∀ x, ∑' y, influenceCoeff copySpec x y = 1) ∧
      IsGibbsMeasure copySpec (Measure.dirac fun _ => true) ∧
      IsGibbsMeasure copySpec (Measure.dirac fun _ => false) ∧
      (Measure.dirac fun _ => true : Measure (SpinConfig ℕ Bool)) ≠
        Measure.dirac fun _ => false := by
  have hG : ∀ b : Bool, IsGibbsMeasure copySpec (Measure.dirac fun _ => b) := fun b =>
    copyRule.isGibbsMeasure_dirac fun Λ => by
      funext x
      simp [copyRule]
  refine ⟨fun x => ⟨{x + 1}, fun B hB σ τ h => ?_⟩, fun x => ?_, hG true, hG false, dirac_const_ne⟩
  · rw [← marginalAtSite_apply _ x hB, ← marginalAtSite_apply _ x hB, marginalAtSite_copySpec,
      marginalAtSite_copySpec, h _ (Finset.mem_singleton_self _)]
  · simp only [influenceCoeff_copySpec, tsum_ite_eq]

/-! ## The Wilson specification on a finite lattice -/

open LatticeGauge in
/-- **Finite lattice gauge theory.** On a finite lattice the Wilson specification `ymGibbsSpec` has
at most one Gibbs measure, for every real coupling `β`. The four hypotheses are those of the
constructor `ymGibbsSpec`. There is no smallness condition on `β`.

This is `gibbs_unique_of_fintype`: the set of links is finite, so the conditional distribution on
all links determines the measure. It is a statement about a finite lattice. It gives no infinite
volume limit, no decay of correlations and no mass gap. -/
theorem ymGibbsSpec_unique (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [HasHaarProbability G]
    (n d N : ℕ) [HasGaugeTrace G n] [Fintype (LatticeLink d N)] [DecidableEq (LatticeLink d N)]
    (plaq : Finset (LatticePlaquette d N)) (β : ℝ)
    (hZ : ∀ (Λ : Finset (LatticeLink d N)) (σ : GaugeConnection G d N),
      0 < gibbsConditionalZ G n d N plaq β Λ σ)
    (hw : Measurable fun U : GaugeConnection G d N => boltzmannWeight G n d N β U plaq)
    (hint : ∀ (Λ : Finset (LatticeLink d N)) (σ : GaugeConnection G d N),
      Integrable (fun u : LatticeLink d N → G => gibbsConditionalWeight G n d N plaq β Λ σ u)
        (Measure.pi fun _ : LatticeLink d N => haarG G))
    (hmeas : ∀ (Λ : Finset (LatticeLink d N)) (A : Set (GaugeConnection G d N)), MeasurableSet A →
      Measurable fun σ : GaugeConnection G d N => (gibbsCondMeasure G n d N plaq β Λ σ A).toReal)
    (μ₁ μ₂ : Measure (SpinConfig (LatticeLink d N) G)) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    (h₁ : IsGibbsMeasure (ymGibbsSpec G n d N plaq β hZ hw hint hmeas) μ₁)
    (h₂ : IsGibbsMeasure (ymGibbsSpec G n d N plaq β hZ hw hint hmeas) μ₂) : μ₁ = μ₂ :=
  gibbs_unique_of_fintype _ μ₁ μ₂ h₁ h₂

end

end SKEFTHawking.MarkovSemigroups
