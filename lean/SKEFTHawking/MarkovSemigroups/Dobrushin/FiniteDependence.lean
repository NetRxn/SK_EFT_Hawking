/-
# Functions of finitely many spins

## What is proved

Configurations are functions `I → S`, with `I` an arbitrary site set and `S` an arbitrary
measurable space. A function `c : I → ℝ` bounds the site oscillations of `f` if
`|f σ - f τ| ≤ c y` whenever `σ` and `τ` agree at every site other than `y`.

- `abs_sub_le_sum_of_eqOn`: if `f` depends only on the spins in a finite set `A` and `c` bounds its
  site oscillations, then `|f σ - f τ| ≤ ∑ y ∈ A, c y` for all `σ` and `τ`.
- `abs_sub_le_tsum_of_eqOn`: the same bound with `∑' y, c y`, for `c` with finite support.
- `measure_eq_of_forall_measurableCylinder`: two probability measures that agree on measurable
  cylinders are equal.
- `measure_eq_of_forall_integral_eq`: two probability measures are equal if they give the same
  integral to every measurable function with values in `[0, 1]` that depends on finitely many spins.
- `cylinder_indicator_oscillation`: the indicator of a measurable cylinder over `A` is such a
  function, and the indicator of `A` bounds its site oscillations.
- `exists_zero_oscillation_not_constant`: finite dependence cannot be dropped from the first bound.
  A measurable function on `ℕ → Bool` has zero oscillation at every site and is not constant.

## What is not proved

Nothing here concerns a Gibbs specification. This file does not prove existence or uniqueness of
Gibbs measures. The bounds are not claimed for limits of functions of finitely many spins.

The arguments are standard. No novelty is claimed.

## References

- Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter, 2011, Ch 8
-/

import Mathlib
import SKEFTHawking.MarkovSemigroups.Dobrushin.Specification

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory

noncomputable section

/-! ## Telescoping over a finite set of sites -/

section Telescoping

variable {I : Type*} [DecidableEq I] {S : Type*}

/-- If `σ` and `τ` agree off a finite set `A`, then `f σ` and `f τ` differ by at most the sum over
`A` of the bounds on the site oscillations. Here `f` may depend on all spins. -/
lemma abs_sub_le_sum_of_eq_off {f : SpinConfig I S → ℝ} {c : I → ℝ}
    (hc : ∀ (y : I) (σ τ : SpinConfig I S), (∀ z, z ≠ y → σ z = τ z) → |f σ - f τ| ≤ c y)
    (A : Finset I) (σ τ : SpinConfig I S) (hστ : ∀ z, z ∉ A → σ z = τ z) :
    |f σ - f τ| ≤ ∑ y ∈ A, c y := by
  induction A using Finset.induction_on generalizing σ with
  | empty =>
    have : σ = τ := funext fun z => hστ z (Finset.notMem_empty z)
    simp [this]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (abs_sub_le _ (f (Function.update σ a (τ a))) _).trans (add_le_add ?_ ?_)
    · exact hc a _ _ fun z hz => (Function.update_of_ne hz _ _).symm
    · refine ih _ fun z hz => ?_
      by_cases hza : z = a
      · subst hza; simp
      · rw [Function.update_of_ne hza]
        exact hστ z (by simp [hza, hz])

/-- **Telescoping bound.** If `f` depends only on the spins in the finite set `A`, and `c` bounds
its site oscillations, then any two values of `f` differ by at most `∑ y ∈ A, c y`. -/
theorem abs_sub_le_sum_of_eqOn {f : SpinConfig I S → ℝ} {c : I → ℝ} (A : Finset I)
    (hA : ∀ σ τ : SpinConfig I S, (∀ z ∈ A, σ z = τ z) → f σ = f τ)
    (hc : ∀ (y : I) (σ τ : SpinConfig I S), (∀ z, z ≠ y → σ z = τ z) → |f σ - f τ| ≤ c y)
    (σ τ : SpinConfig I S) : |f σ - f τ| ≤ ∑ y ∈ A, c y := by
  have h : f τ = f (fun z => if z ∈ A then τ z else σ z) :=
    hA _ _ fun z hz => by simp [hz]
  rw [h]
  exact abs_sub_le_sum_of_eq_off hc A _ _ fun z hz => by simp [hz]

/-- **Telescoping bound, series form.** For `c` with finite support the sum over `A` is at most the
sum over all sites. No sign condition on `c` is needed as a hypothesis, because a bound on absolute
values is nonnegative as soon as there is a configuration. -/
theorem abs_sub_le_tsum_of_eqOn {f : SpinConfig I S → ℝ} {c : I → ℝ} (A : Finset I)
    (hA : ∀ σ τ : SpinConfig I S, (∀ z ∈ A, σ z = τ z) → f σ = f τ)
    (hc : ∀ (y : I) (σ τ : SpinConfig I S), (∀ z, z ≠ y → σ z = τ z) → |f σ - f τ| ≤ c y)
    (hfin : (Function.support c).Finite) (σ τ : SpinConfig I S) :
    |f σ - f τ| ≤ ∑' y, c y :=
  (abs_sub_le_sum_of_eqOn A hA hc σ τ).trans <|
    (summable_of_hasFiniteSupport hfin).sum_le_tsum A
      fun y _ => (abs_nonneg _).trans (hc y σ σ fun _ _ => rfl)

end Telescoping

/-! ## Cylinder indicators -/

section Cylinders

variable {I : Type*} {S : Type*} [MeasurableSpace S]

/-- **Starting bound for a cylinder indicator.** The indicator of a measurable cylinder over `A` is
measurable, has values in `[0, 1]` and depends only on the spins in `A`. The function equal to `1`
on `A` and `0` elsewhere is nonnegative, has finite support and bounds its site oscillations. -/
theorem cylinder_indicator_oscillation [DecidableEq I] (A : Finset I) {B : Set (A → S)}
    (hB : MeasurableSet B) :
    let f : SpinConfig I S → ℝ := (cylinder A B).indicator fun _ => 1
    let c : I → ℝ := fun y => if y ∈ A then 1 else 0
    Measurable f ∧ (∀ σ, 0 ≤ f σ) ∧ (∀ σ, f σ ≤ 1) ∧
      (∀ σ τ : SpinConfig I S, (∀ z ∈ A, σ z = τ z) → f σ = f τ) ∧
      (∀ y, 0 ≤ c y) ∧ (Function.support c).Finite ∧
      ∀ (y : I) (σ τ : SpinConfig I S), (∀ z, z ≠ y → σ z = τ z) → |f σ - f τ| ≤ c y := by
  intro f c
  have h0 : ∀ σ, 0 ≤ f σ := Set.indicator_nonneg fun _ _ => zero_le_one
  have h1 : ∀ σ, f σ ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one)
  have hdep : ∀ σ τ : SpinConfig I S, (∀ z ∈ A, σ z = τ z) → f σ = f τ :=
    fun σ τ h => dependsOn_cylinder_indicator_const (α := fun _ : I => S) B (1 : ℝ) h
  refine ⟨measurable_const.indicator (hB.cylinder A), h0, h1, hdep, fun y => ?_, ?_, ?_⟩
  · simp only [c]; split_ifs <;> norm_num
  · refine A.finite_toSet.subset fun y hy => ?_
    by_contra hyA
    exact hy (ite_eq_right hyA)
  · intro y σ τ hστ
    by_cases hy : y ∈ A
    · simp only [c, ite_eq_left hy]
      exact abs_le.mpr ⟨by linarith [h0 σ, h1 τ], by linarith [h1 σ, h0 τ]⟩
    · simp only [c, ite_eq_right hy]
      rw [hdep σ τ fun z hz => hστ z fun hzy => hy (hzy ▸ hz), sub_self, abs_zero]

/-- **Cylinders determine a probability measure.** Two probability measures on configurations that
give the same mass to every measurable cylinder are equal. -/
theorem measure_eq_of_forall_measurableCylinder (μ₁ μ₂ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (A : Finset I) (B : Set (A → S)), MeasurableSet B →
      μ₁ (cylinder A B) = μ₂ (cylinder A B)) : μ₁ = μ₂ := by
  refine ext_of_generate_finite (measurableCylinders fun _ : I => S)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro C hC
  obtain ⟨A, B, hB, rfl⟩ := (mem_measurableCylinders C).mp hC
  exact h A B hB

/-- **Functions of finitely many spins determine a probability measure.** Two probability measures
on configurations are equal if they give the same integral to every measurable function with values
in `[0, 1]` that depends only on the spins in some finite set. -/
theorem measure_eq_of_forall_integral_eq (μ₁ μ₂ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (A : Finset I) (f : SpinConfig I S → ℝ), Measurable f → (∀ σ, 0 ≤ f σ) →
      (∀ σ, f σ ≤ 1) → (∀ σ τ : SpinConfig I S, (∀ z ∈ A, σ z = τ z) → f σ = f τ) →
      ∫ σ, f σ ∂μ₁ = ∫ σ, f σ ∂μ₂) : μ₁ = μ₂ := by
  classical
  refine measure_eq_of_forall_measurableCylinder μ₁ μ₂ fun A B hB => ?_
  obtain ⟨hm, h0, h1, hdep, -⟩ := cylinder_indicator_oscillation A hB
  have hint := h A _ hm h0 h1 hdep
  rw [integral_indicator_const _ (hB.cylinder A), integral_indicator_const _ (hB.cylinder A)]
    at hint
  exact (measureReal_eq_measureReal_iff).mp (by simpa using hint)

end Cylinders

/-! ## Finite dependence is needed -/

/-- **Control.** The indicator of the configurations in `ℕ → Bool` with infinitely many `true`
coordinates is measurable, has values in `[0, 1]` and does not change when one coordinate changes.
It takes both values `0` and `1`. So the telescoping bound with `c = 0` fails without the
hypothesis that `f` depends on finitely many spins. -/
theorem exists_zero_oscillation_not_constant :
    ∃ f : SpinConfig ℕ Bool → ℝ, Measurable f ∧ (∀ σ, 0 ≤ f σ) ∧ (∀ σ, f σ ≤ 1) ∧
      (∀ (y : ℕ) (σ τ : SpinConfig ℕ Bool), (∀ z, z ≠ y → σ z = τ z) → |f σ - f τ| ≤ 0) ∧
      ∃ σ τ : SpinConfig ℕ Bool, f σ = 1 ∧ f τ = 0 := by
  classical
  let E : Set (SpinConfig ℕ Bool) := {σ | ∃ᶠ n in Filter.atTop, σ n = true}
  have hE : MeasurableSet E := by
    have : E = Filter.limsup (fun n : ℕ => {σ : SpinConfig ℕ Bool | σ n = true}) Filter.atTop := by
      ext σ
      rw [Filter.mem_limsup_iff_frequently_mem]
      rfl
    rw [this]
    exact MeasurableSet.measurableSet_limsup fun n =>
      measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  refine ⟨E.indicator fun _ => 1, measurable_const.indicator hE,
    Set.indicator_nonneg fun _ _ => zero_le_one,
    Set.indicator_le_self' (fun _ _ => zero_le_one), ?_, fun _ => true, fun _ => false, ?_, ?_⟩
  · intro y σ τ hστ
    have hev : ∀ᶠ n in Filter.atTop, (σ n = true ↔ τ n = true) := by
      filter_upwards [Filter.eventually_gt_atTop y] with n hn
      rw [hστ n hn.ne']
    have hmem : σ ∈ E ↔ τ ∈ E := Filter.frequently_congr hev
    have heq : E.indicator (fun _ => (1 : ℝ)) σ = E.indicator (fun _ => 1) τ :=
      Set.indicator_const_eq_indicator_const hmem
    rw [heq, sub_self, abs_zero]
  · have htrue : (fun _ => true : SpinConfig ℕ Bool) ∈ E :=
      (Filter.Eventually.of_forall fun _ => rfl).frequently
    exact Set.indicator_of_mem htrue _
  · exact Set.indicator_of_notMem (show (fun _ => false) ∉ E by simp [E]) _

end

end SKEFTHawking.MarkovSemigroups
