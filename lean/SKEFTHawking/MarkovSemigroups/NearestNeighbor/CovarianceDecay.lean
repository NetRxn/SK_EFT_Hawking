/-
Volume-uniform decay of correlations for nearest-neighbour finite-spin
models on finite graphs, under Dobrushin's condition.

Original to this repository. It composes the nearest-neighbour Gibbs
specification (`TensorGibbsSpec`, `TensorDobrushin`) with the multisite
covariance bound (`CovarianceBoundMultisite`), both ported from upstream
(see `docs/references/lattice-gauge-dobrushin/README.md`). The chain lemma
`condDist_cylinder_eq_of_agree_on_zero_influence` restates an upstream
argument for a general specification.
-/

import Mathlib
import SKEFTHawking.MarkovSemigroups.NearestNeighbor.TensorDobrushin
import SKEFTHawking.MarkovSemigroups.Dobrushin.CovarianceBoundMultisite

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory

noncomputable section

/-! ## Zero influence means no dependence -/

section ZeroInfluence

variable {I S : Type*} [DecidableEq I]

/-- Interpolating configuration: `τ` on `T`, `σ` elsewhere. -/
def interpOn (σ τ : I → S) (T : Finset I) : I → S :=
  fun i => if i ∈ T then τ i else σ i

/-- The marginal at `z` of the single-site conditional distribution at `z`
does not change when the boundary condition changes only at sites of zero
influence on `z`. One coordinate is changed at a time. -/
theorem condDist_cylinder_eq_of_agree_on_zero_influence
    [Fintype I] [MeasurableSpace S]
    (γ : GibbsSpec I S) (z : I) (B : Set S) (hB : MeasurableSet B)
    (σ τ : I → S)
    (hagree : ∀ w, influenceCoeff γ z w ≠ 0 → σ w = τ w) :
    (γ.condDist {z} σ ((· z) ⁻¹' B)).toReal =
      (γ.condDist {z} τ ((· z) ⁻¹' B)).toReal := by
  classical
  suffices h : ∀ T : Finset I, (∀ w ∈ T, influenceCoeff γ z w = 0) →
      (γ.condDist {z} σ ((· z) ⁻¹' B)).toReal =
        (γ.condDist {z} (interpOn σ τ T) ((· z) ⁻¹' B)).toReal by
    have hfull := h (Finset.univ.filter fun w => influenceCoeff γ z w = 0)
      (fun w hw => (Finset.mem_filter.mp hw).2)
    have hτ : interpOn σ τ (Finset.univ.filter fun w => influenceCoeff γ z w = 0) = τ := by
      funext i
      by_cases hi : influenceCoeff γ z i = 0
      · simp [interpOn, hi]
      · simp [interpOn, hi, hagree i hi]
    rwa [hτ] at hfull
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have h0 : interpOn σ τ ∅ = σ := by funext i; simp [interpOn]
    rw [h0]
  | insert w T' hw ih =>
    intro hT
    have ih' := ih fun v hv => hT v (Finset.mem_insert_of_mem hv)
    have hw0 : influenceCoeff γ z w = 0 := hT w (Finset.mem_insert_self w T')
    have hdiff : ∀ i, i ≠ w → interpOn σ τ T' i = interpOn σ τ (insert w T') i := by
      intro i hi
      simp [interpOn, Finset.mem_insert, hi]
    have hlip := condDist_lipschitz_at_site_cylinder γ z w
      (interpOn σ τ T') (interpOn σ τ (insert w T')) hdiff B hB
    rw [hw0] at hlip
    have := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hlip (abs_nonneg _)))
    rw [ih', this]

end ZeroInfluence

namespace TensorGibbs

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [MeasurableSingletonClass S]
variable (adj : I → I → Prop) [DecidableRel adj]

/-! ## Integrals against the conditional measure are finite sums -/

theorem integral_condMeasure (W : NNBoltzmannWeight S) (Λ : Finset I) (σ : I → S)
    (F : (I → S) → ℝ) :
    ∫ τ, F τ ∂(condMeasure adj W Λ σ) =
      (1 / condZ adj W Λ σ) *
        ∑ τ ∈ agreeing Λ σ, condWeight adj W Λ τ * F τ := by
  unfold condMeasure condMeasureUnnorm
  rw [integral_smul_measure,
    integral_finsetSum_measure (fun τ _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (one_div_nonneg.mpr (condZ_pos adj W Λ σ).le), smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (condWeight_pos adj W Λ τ).le, smul_eq_mul]

theorem condMeasure_toReal (W : NNBoltzmannWeight S) (Λ : Finset I) (σ : I → S)
    (A : Set (I → S)) (hA : MeasurableSet A) :
    (condMeasure adj W Λ σ A).toReal =
      (1 / condZ adj W Λ σ) *
        ∑ τ ∈ agreeing Λ σ, condWeight adj W Λ τ * A.indicator 1 τ := by
  rw [← integral_condMeasure, integral_indicator_one hA]
  rfl

/-! ## The weight splits into a part touching `Λ` and a part away from it -/

/-- Product of the pair weights over adjacent pairs with no endpoint in `Λ`. -/
def restWeight (W : NNBoltzmannWeight S) (Λ : Finset I) (σ : I → S) : ℝ :=
  ∏ p ∈ (adjPairs adj).filter (fun p => ¬(p.1 ∈ Λ ∨ p.2 ∈ Λ)), W.w (σ p.1) (σ p.2)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem condWeight_univ_eq (W : NNBoltzmannWeight S) (Λ : Finset I) (σ : I → S) :
    condWeight adj W Finset.univ σ = condWeight adj W Λ σ * restWeight adj W Λ σ := by
  unfold condWeight restWeight adjPairsTouching
  rw [Finset.prod_filter_mul_prod_filter_not]
  simp

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem restWeight_eq_of_agree (W : NNBoltzmannWeight S) (Λ : Finset I) (σ τ : I → S)
    (h : ∀ i, i ∉ Λ → σ i = τ i) :
    restWeight adj W Λ σ = restWeight adj W Λ τ := by
  unfold restWeight
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := not_or.mp (Finset.mem_filter.mp hp).2
  rw [h p.1 hp'.1, h p.2 hp'.2]

omit [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableRel adj] in
theorem agreeing_univ (σ : I → S) : agreeing Finset.univ σ = Finset.univ := by
  ext τ; simp [mem_agreeing]

omit [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableRel adj] in
theorem mem_agreeing_comm (Λ : Finset I) (σ τ : I → S) :
    τ ∈ agreeing Λ σ ↔ σ ∈ agreeing Λ τ := by
  simp only [mem_agreeing]
  exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The finite-sum form of the DLR equation: averaging the conditional
expectation over the full weight returns the full expectation. -/
theorem sum_condWeight_univ_mul_cond (W : NNBoltzmannWeight S) (Λ : Finset I)
    (F : (I → S) → ℝ) :
    ∑ σ, condWeight adj W Finset.univ σ *
        ((1 / condZ adj W Λ σ) * ∑ τ ∈ agreeing Λ σ, condWeight adj W Λ τ * F τ) =
      ∑ τ, condWeight adj W Finset.univ τ * F τ := by
  have h1 : ∀ σ, condWeight adj W Finset.univ σ *
        ((1 / condZ adj W Λ σ) * ∑ τ ∈ agreeing Λ σ, condWeight adj W Λ τ * F τ) =
      ∑ τ, if τ ∈ agreeing Λ σ then
        condWeight adj W Finset.univ σ * (1 / condZ adj W Λ σ) *
          (condWeight adj W Λ τ * F τ) else 0 := by
    intro σ
    rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h2 : ∀ σ, (if τ ∈ agreeing Λ σ then
        condWeight adj W Finset.univ σ * (1 / condZ adj W Λ σ) *
          (condWeight adj W Λ τ * F τ) else 0) =
      if σ ∈ agreeing Λ τ then
        condWeight adj W Λ σ * (restWeight adj W Λ τ * (1 / condZ adj W Λ τ) *
          (condWeight adj W Λ τ * F τ)) else 0 := by
    intro σ
    by_cases h : τ ∈ agreeing Λ σ
    · have h' : σ ∈ agreeing Λ τ := (mem_agreeing_comm Λ σ τ).mp h
      have hag : ∀ i, i ∉ Λ → σ i = τ i := (mem_agreeing Λ τ σ).mp h'
      rw [ite_eq_left h, ite_eq_left h', condWeight_univ_eq adj W Λ σ,
        restWeight_eq_of_agree adj W Λ σ τ hag, condZ_eq_of_agree adj W Λ σ τ hag]
      ring
    · have h' : σ ∉ agreeing Λ τ := fun hc => h ((mem_agreeing_comm Λ σ τ).mpr hc)
      rw [ite_eq_right h, ite_eq_right h']
  simp_rw [h2]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul]
  have hZ : (∑ σ ∈ agreeing Λ τ, condWeight adj W Λ σ) = condZ adj W Λ τ := rfl
  rw [hZ, condWeight_univ_eq adj W Λ τ]
  have := (condZ_pos adj W Λ τ).ne'
  field_simp

/-! ## The finite-volume Gibbs measure -/

/-- The Gibbs measure of the nearest-neighbour model on the whole finite
site set: mass proportional to the product of the pair weights over all
adjacent ordered pairs. -/
def gibbsMeasure [Inhabited S] (W : NNBoltzmannWeight S) : Measure (I → S) :=
  condMeasure adj W Finset.univ (fun _ => default)

instance gibbsMeasure_isProbabilityMeasure [Inhabited S] (W : NNBoltzmannWeight S) :
    IsProbabilityMeasure (gibbsMeasure adj W) :=
  condMeasure_isProbabilityMeasure adj W _ _

/-- Expectations under the Gibbs measure are normalised weighted sums. -/
theorem integral_gibbsMeasure [Inhabited S] (W : NNBoltzmannWeight S)
    (F : (I → S) → ℝ) :
    ∫ τ, F τ ∂(gibbsMeasure adj W) =
      (∑ τ, condWeight adj W Finset.univ τ * F τ) /
        ∑ τ, condWeight adj W Finset.univ τ := by
  unfold gibbsMeasure
  rw [integral_condMeasure, agreeing_univ]
  unfold condZ
  rw [agreeing_univ, one_div, inv_mul_eq_div]

/-- The finite-volume Gibbs measure satisfies the DLR equations for the
nearest-neighbour specification. -/
theorem gibbsMeasure_isGibbs [Inhabited S] (W : NNBoltzmannWeight S) :
    IsGibbsMeasure (tensorGibbsSpec adj W) (gibbsMeasure adj W) := by
  refine ⟨fun Λ A hA => ?_⟩
  have hL : ((gibbsMeasure adj W) A).toReal =
      ∫ τ, A.indicator (1 : (I → S) → ℝ) τ ∂(gibbsMeasure adj W) :=
    (integral_indicator_one hA).symm
  have hG : ∀ σ, ((tensorGibbsSpec adj W).condDist Λ σ A).toReal =
      (1 / condZ adj W Λ σ) *
        ∑ τ ∈ agreeing Λ σ, condWeight adj W Λ τ * A.indicator 1 τ :=
    fun σ => condMeasure_toReal adj W Λ σ A hA
  rw [hL, integral_gibbsMeasure, integral_gibbsMeasure]
  simp_rw [hG]
  rw [sum_condWeight_univ_mul_cond]

/-! ## Decay of correlations -/

open CovarianceBoundMultisite in
/-- **Decay of correlations for nearest-neighbour finite-spin models.**

Let `adj` be a neighbour relation on a finite site set in which every site
has at most `maxDeg` neighbours, and let `W` be a positive symmetric pair
weight with `maxDeg * (1 - exp (-4 * weightOscillation W)) < 1`. Let `d` be
any function on pairs of sites with `d x x = 0`, the triangle inequality, and
neighbours at distance at most one.
Then for observables `f`, `g` depending only on the spins in `N_f`, `N_g`,
the covariance under the finite-volume Gibbs measure is at most
`2 * Bf * Bg * ∑ α ^ d y x / (1 - α)` with `α = maxDeg * influenceBoundTensor W`.
The bound does not involve the number of sites. -/
theorem covariance_decay [Inhabited S] (W : NNBoltzmannWeight S) (maxDeg : ℕ)
    (hDeg : ∀ x : I,
      (Finset.univ.filter (fun y => adj x y ∨ adj y x)).card ≤ maxDeg)
    (hSmall : (maxDeg : ℝ) * influenceBoundTensor W < 1)
    (d : I → I → ℕ) (h_refl : ∀ x, d x x = 0)
    (h_triangle : ∀ x y z, d x y ≤ d x z + d z y)
    (h_adj : ∀ u v, adj u v ∨ adj v u → d u v ≤ 1)
    (f g : (I → S) → ℝ) (Bf Bg : ℝ)
    (hBf : ∀ σ, |f σ| ≤ Bf) (hBg : ∀ σ, |g σ| ≤ Bg)
    (N_f N_g : Finset I)
    (hf_local : ∀ σ τ, (∀ w ∈ N_f, σ w = τ w) → f σ = f τ)
    (hg_local : ∀ σ τ, (∀ w ∈ N_g, σ w = τ w) → g σ = g τ) :
    |∫ σ, f σ * g σ ∂(gibbsMeasure adj W) -
        (∫ σ, f σ ∂(gibbsMeasure adj W)) * (∫ σ, g σ ∂(gibbsMeasure adj W))| ≤
      2 * Bf * Bg * ∑ x ∈ N_f, ∑ y ∈ N_g,
        ((maxDeg : ℝ) * influenceBoundTensor W) ^ d y x /
          (1 - (maxDeg : ℝ) * influenceBoundTensor W) := by
  set γ := tensorGibbsSpec adj W
  have hinfl0 : ∀ u v, ¬(adj u v ∨ adj v u) → influenceCoeff γ u v = 0 := by
    intro u v h
    have hle := influenceCoeff_le_indicator adj W u v
    rw [ite_eq_right h] at hle
    exact le_antisymm hle (influenceCoeff_nonneg γ u v)
  have hfinsupp : ∀ z, (Function.support (influenceCoeff γ z ·)).Finite :=
    fun z => Set.toFinite _
  exact covariance_bound_gibbs_multisite_general_nn_dist γ
    (tensorGibbsSpec_dobrushin_condition adj W maxDeg hDeg hSmall)
    (gibbsMeasure adj W) (gibbsMeasure_isGibbs adj W) f g
    (measurable_of_finite f) (measurable_of_finite g) Bf Bg
    ((abs_nonneg _).trans (hBf default)) ((abs_nonneg _).trans (hBg default))
    hBf hBg N_f N_g hf_local hg_local
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
    (extendOnFinset N_f) (fun a w hw => extendOnFinset_mem N_f a w hw)
    (fun a hne => by
      have := isProbabilityMeasure_condFiniteSupportMeasure (gibbsMeasure adj W) N_f
        (extendOnFinset N_f a) hne (measure_ne_top _ _)
      exact Integrable.of_finite)
    d h_refl h_triangle
    (fun u v huv => hinfl0 u v fun h => absurd (h_adj u v h) (by omega))
    hfinsupp
    (fun z B hB σ τ hag =>
      condDist_cylinder_eq_of_agree_on_zero_influence γ z B hB σ τ fun w hw =>
        hag w ((hfinsupp z).mem_toFinset.mpr (Function.mem_support.mpr hw)))

end TensorGibbs

end

end SKEFTHawking.MarkovSemigroups
