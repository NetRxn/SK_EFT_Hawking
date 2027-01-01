import SKEFTHawking.IsingInfluence
import SKEFTHawking.IsingOrder
import SKEFTHawking.MarkovSemigroups.Dobrushin.FiniteRangeUniqueness

/-!
# Uniqueness at high temperature and the phase transition of the Ising model

The model is the zero-field Ising model on `ℤᵈ` of `IsingOrder`, with weight `exp (β s s')` for each
bond. `IsingOrder` proves that for `d ≥ 2` and `β ≥ 7/10` there are two Gibbs measures. Here the
same specification is shown to have exactly one Gibbs measure at small `β`.

* `isingSpec_site_prob`: given the other spins, the spin at `x` is plus with probability
  `(1 + tanh (β h)) / 2`, where `h` is the sum of the `2 d` neighbouring spins.
* `isingSpec_influence_nbr`, `isingSpec_influence_eq_zero`: for `β ≥ 0` Dobrushin's influence
  coefficient is exactly `tanh (2 β) / 2` for neighbours and `0` for all other pairs. The value for
  neighbours is that of a site of even degree in a finite graph, obtained from
  `ClassicalIsing.ising_influence_eq` for a star with `2 d` leaves.
* `isingSpec_existsUnique`: if `β ≥ 0` and `d tanh (2 β) < 1`, there is exactly one Gibbs measure.
  This condition is weaker than `2 d tanh β < 1` (`card_mul_tanh_two_mul_le`).
* `isingSpec_dim_one_existsUnique`: in dimension one the condition holds for every `β ≥ 0`.
* `ising_phase_transition`: for `d ≥ 2` the Gibbs measure is unique, with mean spin zero, for
  `0 ≤ β ≤ 1 / (2 d)`, and not unique for `β ≥ 7/10`.
* `not_existsUnique`: for `d ≥ 2` and `β ≥ 7/10` the Gibbs measure is not unique.
* `exists_mem_frontier_uniqueness`: some `β` between `1 / (2 d)` and `7/10` is a boundary point of
  the set of real parameters with a unique Gibbs measure.

It is not proved here that uniqueness is monotone in `β`. That needs correlation inequalities of
Griffiths type, which this module does not use. So the set of parameters with a unique Gibbs measure
could have several boundary points with `β > 0` as far as this module shows. The module
`IsingCritical` uses these inequalities. It proves that the `β ≥ 0` with a unique Gibbs measure form
an interval (`IsingCritical.existsUnique_of_le`) and defines a critical value
(`IsingCritical.criticalBeta`).

The results are classical: Dobrushin (Theory Probab. Appl. 13 (1968) 197) for uniqueness, Peierls
(Proc. Cambridge Philos. Soc. 32 (1936) 477) for the other side; see Georgii, *Gibbs Measures and
Phase Transitions*, Chapters 6 and 8. No novelty is claimed. Neither `1 / (2 d)` nor `7/10` is
sharp.
-/

namespace SKEFTHawking.IsingPhaseTransition

open Finset MeasureTheory IsingContour IsingOrder
open ClassicalIsing (spin isingWeight)
open MarkovSemigroups (IsGibbsMeasure influenceCoeff marginalAtSite marginalAtSite_apply
  tvDist_marginalAtSite_le_influenceCoeff influenceCoeff_eq_zero_of_notMem)
open MarkovSemigroups.TensorGibbs (tensorGibbsSpec)

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Neighbours -/

/-- The neighbour of `x` in direction `i`, forward for `(i, true)` and backward for `(i, false)`. -/
def nbr (x : ι → ℤ) (p : ι × Bool) : ι → ℤ := shift x p.1 (if p.2 then 1 else -1)

omit [Fintype ι] in
/-- The `2 d` neighbours of a site are different. -/
theorem nbr_injective (x : ι → ℤ) : Function.Injective (nbr x) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h1 := congrFun h i
  simp only [nbr, shift_apply] at h1
  by_cases hij : i = j
  · subst hij
    cases b <;> cases c <;> simp at h1 ⊢
  · cases b <;> simp [hij] at h1

omit [Fintype ι] in
/-- A site is not its own neighbour. -/
theorem nbr_ne (x : ι → ℤ) (p : ι × Bool) : nbr x p ≠ x := fun h => by
  have h1 := congrFun h p.1
  rw [nbr, shift_self] at h1
  split_ifs at h1 <;> omega

/-- The sum of the neighbouring spins. -/
def field (σ : Config ι) (x : ι → ℤ) : ℝ := ∑ p, spin (σ (nbr x p))

/-- The bonds at `x` contribute the spin at `x` times the sum of the neighbouring spins. -/
theorem bondSum_singleton (τ : Config ι) (x : ι → ℤ) :
    bondSum {x} τ = spin (τ x) * field τ x := by
  have hd : Disjoint (({x} : Finset (ι → ℤ)) ×ˢ (univ : Finset ι))
      ((({x} : Finset (ι → ℤ)) ×ˢ (univ : Finset ι)).image fun b => (shift b.1 b.2 (-1), b.2)) := by
    rw [disjoint_left]
    rintro ⟨y, i⟩ h1 h2
    obtain ⟨⟨z, j⟩, h3, h4⟩ := mem_image.1 h2
    obtain rfl := mem_singleton.1 (mem_product.1 h1).1
    obtain rfl := mem_singleton.1 (mem_product.1 h3).1
    exact nbr_ne z (j, false) (Prod.mk.inj h4).1
  rw [bondSum, touching, sum_union hd, sum_image, sum_product, sum_product, sum_singleton,
    sum_singleton, field, Fintype.sum_prod_type]
  · simp only [Fintype.sum_bool, sum_add_distrib, mul_add, mul_sum, nbr, ite_true,
      Bool.false_eq_true, ite_false, shift_shift, neg_add_cancel, shift_zero]
    exact congrArg _ (sum_congr rfl fun i _ => mul_comm _ _)
  · rintro ⟨y, i⟩ h1 ⟨z, j⟩ h2 h
    obtain rfl := mem_singleton.1 (mem_product.1 h1).1
    obtain rfl := mem_singleton.1 (mem_product.1 h2).1
    exact Prod.ext rfl (Prod.mk.inj h).2

/-! ### The law of one spin -/

omit [DecidableEq ι] in
/-- A sum over the spin at one site. -/
private theorem sum_glue_singleton (F : Config ι → ℝ) (σ : Config ι) (x : ι → ℤ) :
    ∑ ξ : ({x} : Finset (ι → ℤ)) → Bool, F (glue {x} ξ σ) =
      F (Function.update σ x true) + F (Function.update σ x false) := by
  have h (b : Bool) : glue {x} (fun _ => b) σ = Function.update σ x b := funext fun y => by
    by_cases hy : y = x
    · subst hy
      rw [glue_mem _ _ (mem_singleton_self y), Function.update_self]
    · rw [glue_notMem _ _ (by simpa using hy), Function.update_of_ne hy]
  rw [← h, ← h, ← Equiv.sum_comp (Equiv.funUnique ({x} : Finset (ι → ℤ)) Bool).symm,
    Fintype.sum_bool]
  rfl

/-- **Law of one spin.** Given the other spins, the spin at `x` is plus with probability
`(1 + tanh (β h)) / 2`, where `h` is the sum of the neighbouring spins. -/
theorem isingSpec_site_prob (β : ℝ) (σ : Config ι) (x : ι → ℤ) :
    ((isingSpec ι β).condDist {x} σ {τ | τ x = true}).toReal =
      (1 + Real.tanh (β * field σ x)) / 2 := by
  have hf (b : Bool) : field (Function.update σ x b) x = field σ x :=
    sum_congr rfl fun p _ => by rw [Function.update_of_ne (nbr_ne x p)]
  rw [isingSpec_condDist, toReal_boxLaw _ _ _ (measurableSet_spin_eq x true), mean, partition,
    sum_glue_singleton fun τ =>
      weight β {x} τ * ({τ | τ x = true} : Set (Config ι)).indicator 1 τ,
    sum_glue_singleton (weight β {x})]
  simp only [weight, bondSum_singleton, hf, Function.update_self]
  rw [Real.tanh_eq]
  have h₁ := Real.exp_pos (β * field σ x)
  have h₂ := Real.exp_pos (-(β * field σ x))
  simp only [spin, ite_true, one_mul, Set.mem_ofPred_eq, Function.update_self,
    Set.indicator_of_mem, Pi.one_apply, mul_one, Bool.false_eq_true, ite_false, neg_mul,
    not_false_eq_true, Set.indicator_of_notMem, mul_zero, add_zero]
  field_simp
  ring

/-- The distance of two laws at `x` in total variation. -/
theorem tvDist_isingSpec (β : ℝ) (σ τ : Config ι) (x : ι → ℤ) :
    MarkovSemigroups.tvDist (marginalAtSite ((isingSpec ι β).condDist {x} σ) x)
      (marginalAtSite ((isingSpec ι β).condDist {x} τ) x) =
        |Real.tanh (β * field σ x) - Real.tanh (β * field τ x)| / 2 := by
  have h (ρ : Config ι) : (marginalAtSite ((isingSpec ι β).condDist {x} ρ) x {true}).toReal =
      (1 + Real.tanh (β * field ρ x)) / 2 := by
    rw [marginalAtSite_apply _ _ (measurableSet_singleton _)]
    exact isingSpec_site_prob β ρ x
  rw [ClassicalIsing.tvDist_bool, h, h, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]

/-- The law at `x` depends only on the neighbouring spins. -/
theorem isingSpec_condDist_congr (β : ℝ) (x : ι → ℤ) (B : Set Bool) (hB : MeasurableSet B)
    (σ τ : Config ι) (h : ∀ y ∈ univ.image (nbr x), σ y = τ y) :
    ((isingSpec ι β).condDist {x} σ ((· x) ⁻¹' B)).toReal =
      ((isingSpec ι β).condDist {x} τ ((· x) ⁻¹' B)).toReal := by
  have hf : field σ x = field τ x :=
    sum_congr rfl fun p _ => by rw [h _ (mem_image_of_mem _ (mem_univ p))]
  have h0 := tvDist_isingSpec β σ τ x
  rw [hf, sub_self, abs_zero, zero_div] at h0
  rw [← marginalAtSite_apply _ x hB, ← marginalAtSite_apply _ x hB,
    MarkovSemigroups.eq_of_tvDist_eq_zero _ _ h0]

/-! ### Influence coefficients -/

/-- The star with centre `none` and one leaf for each element of `α`. -/
private def star (α : Type*) : SimpleGraph (Option α) where
  Adj a b := a.isSome ≠ b.isSome
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance (α : Type*) : DecidableRel (star α).Adj :=
  fun a b => inferInstanceAs (Decidable (a.isSome ≠ b.isSome))

private theorem star_neighborFinset (α : Type*) [Fintype α] [DecidableEq α] :
    (star α).neighborFinset none = univ.map Function.Embedding.some := by
  ext a
  rw [SimpleGraph.mem_neighborFinset]
  cases a <;> simp [star]

private theorem tvDist_star (β : ℝ) (σ τ : Option (ι × Bool) → Bool) :
    MarkovSemigroups.tvDist
      (marginalAtSite ((tensorGibbsSpec (star (ι × Bool)).Adj (isingWeight β)).condDist {none} σ)
        none)
      (marginalAtSite ((tensorGibbsSpec (star (ι × Bool)).Adj (isingWeight β)).condDist {none} τ)
        none) =
      |Real.tanh (β * ∑ p, spin (σ (some p))) - Real.tanh (β * ∑ p, spin (τ (some p)))| / 2 := by
  have h (ρ : Option (ι × Bool) → Bool) :
      ClassicalIsing.localField (star (ι × Bool)) ρ none = ∑ p, spin (ρ (some p)) := by
    rw [ClassicalIsing.localField, star_neighborFinset, sum_map]
    rfl
  rw [ClassicalIsing.tvDist_bool, marginalAtSite_apply _ _ (measurableSet_singleton _),
    marginalAtSite_apply _ _ (measurableSet_singleton _), ClassicalIsing.ising_site_prob,
    ClassicalIsing.ising_site_prob, h, h, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]

/-- **Influence of a neighbour.** For `β ≥ 0` the influence of a neighbour of `x` on the law at `x`
is `tanh (2 β) / 2`. Every site has `2 d` neighbours, an even number, so the other `2 d - 1` spins
cannot cancel. -/
theorem isingSpec_influence_nbr {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℤ) (p : ι × Bool) :
    influenceCoeff (isingSpec ι β) x (nbr x p) = Real.tanh (2 * β) / 2 := by
  have hdeg : ¬ Odd ((star (ι × Bool)).degree none) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, star_neighborFinset, card_map, card_univ,
      Fintype.card_prod, Fintype.card_bool]
    exact Nat.not_odd_iff_even.2 (even_two.mul_left _)
  have hstar := ClassicalIsing.ising_influence_eq (star (ι × Bool)) hβ
    (x := none) (y := some p) (by simp [star])
  rw [ite_eq_right hdeg] at hstar
  rw [← hstar]
  refine le_antisymm (csSup_le ⟨_, fun _ => true, fun _ => true, fun _ _ => rfl, rfl⟩ ?_)
    (csSup_le ⟨_, fun _ => true, fun _ => true, fun _ _ => rfl, rfl⟩ ?_)
  · rintro _ ⟨σ, τ, h, rfl⟩
    have h1 := tvDist_marginalAtSite_le_influenceCoeff
      (tensorGibbsSpec (star (ι × Bool)).Adj (isingWeight β)) none (some p)
      (fun a => a.elim true fun q => σ (nbr x q)) (fun a => a.elim true fun q => τ (nbr x q))
      fun a ha => by
        cases a with
        | none => rfl
        | some q => exact h _ fun hq => ha (congrArg some (nbr_injective x hq))
    rw [tvDist_star] at h1
    rw [tvDist_isingSpec]
    exact h1
  · rintro _ ⟨σ, τ, h, rfl⟩
    have hext (ρ : Option (ι × Bool) → Bool) :
        field (Function.extend (nbr x) (fun q => ρ (some q)) fun _ => true) x =
          ∑ q, spin (ρ (some q)) :=
      sum_congr rfl fun q _ => by rw [(nbr_injective x).extend_apply]
    have h1 := tvDist_marginalAtSite_le_influenceCoeff (isingSpec ι β) x (nbr x p)
      (Function.extend (nbr x) (fun q => σ (some q)) fun _ => true)
      (Function.extend (nbr x) (fun q => τ (some q)) fun _ => true) fun y hy => by
        by_cases hq : ∃ q, nbr x q = y
        · obtain ⟨q, rfl⟩ := hq
          rw [(nbr_injective x).extend_apply, (nbr_injective x).extend_apply]
          exact h _ fun hqp => hy (congrArg _ (Option.some.inj hqp))
        · rw [Function.extend_apply' _ _ _ hq, Function.extend_apply' _ _ _ hq]
    rw [tvDist_isingSpec, hext, hext] at h1
    rw [tvDist_star]
    exact h1

/-- Sites that are not neighbours do not influence each other directly. -/
theorem isingSpec_influence_eq_zero (β : ℝ) {x y : ι → ℤ} (h : ∀ p, nbr x p ≠ y) :
    influenceCoeff (isingSpec ι β) x y = 0 :=
  influenceCoeff_eq_zero_of_notMem _ (isingSpec_condDist_congr β x) (by simpa using h)

/-- **Row sums.** For `β ≥ 0` every row of the influence matrix sums to `d tanh (2 β)`. -/
theorem tsum_isingSpec_influence {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℤ) :
    ∑' y, influenceCoeff (isingSpec ι β) x y = Fintype.card ι * Real.tanh (2 * β) := by
  rw [tsum_eq_sum (s := univ.image (nbr x)) fun y hy =>
      isingSpec_influence_eq_zero β (by simpa using hy),
    sum_image (nbr_injective x).injOn, sum_congr rfl fun p _ => isingSpec_influence_nbr hβ x p,
    sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

/-- The row sum `d tanh (2 β)` is at most `2 d tanh β`, so the condition `d tanh (2 β) < 1` is
weaker than `2 d tanh β < 1`. -/
theorem card_mul_tanh_two_mul_le (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    d * Real.tanh (2 * β) ≤ 2 * d * Real.tanh β := by
  have h := mul_le_mul_of_nonneg_left (ClassicalIsing.half_tanh_two_mul_le hβ)
    (by positivity : (0 : ℝ) ≤ 2 * d)
  linarith

/-! ### Uniqueness -/

/-- **Uniqueness at high temperature.** If `β ≥ 0` and `d tanh (2 β) < 1`, the Ising model on `ℤᵈ`
without external field has exactly one Gibbs measure. At most one is Dobrushin's theorem; existence
is `exists_isGibbsMeasure_limit`. -/
theorem isingSpec_existsUnique {β : ℝ} (hβ : 0 ≤ β)
    (h : Fintype.card ι * Real.tanh (2 * β) < 1) :
    ∃! μ : ProbabilityMeasure (Config ι),
      IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι)) := by
  obtain ⟨μ, hμ, -⟩ := exists_isGibbsMeasure_limit (ι := ι) β fun _ => true
  exact ⟨μ, hμ, fun ν hν => Subtype.ext (MarkovSemigroups.gibbs_unique_of_finiteRange _
    (fun x => ⟨_, isingSpec_condDist_congr β x⟩) h (fun x => (tsum_isingSpec_influence hβ x).le)
    (ν : Measure (Config ι)) (μ : Measure (Config ι)) hν hμ)⟩

/-- **No transition in dimension one.** On `ℤ` the Gibbs measure is unique for every `β ≥ 0`, since
`tanh (2 β) < 1`. -/
theorem isingSpec_dim_one_existsUnique {β : ℝ} (hβ : 0 ≤ β) :
    ∃! μ : ProbabilityMeasure (Config (Fin 1)),
      IsGibbsMeasure (isingSpec (Fin 1) β) (μ : Measure (Config (Fin 1))) :=
  isingSpec_existsUnique hβ (by simpa using Real.tanh_lt_one (2 * β))

omit [Fintype ι] [DecidableEq ι] in
/-- Turning over all spins is measurable. -/
private theorem measurable_not : Measurable fun (τ : Config ι) x => !τ x :=
  Measurable.of_eval fun x => (measurable_of_finite _).comp (measurable_pi_apply x)

/-- **Spin flip symmetry.** Turning over all spins maps Gibbs measures to Gibbs measures. -/
theorem isGibbsMeasure_map_not {β : ℝ} {μ : Measure (Config ι)} [IsProbabilityMeasure μ]
    (hμ : IsGibbsMeasure (isingSpec ι β) μ) :
    IsGibbsMeasure (isingSpec ι β) (μ.map fun τ x => !τ x) := by
  have hm := measurable_not (ι := ι)
  refine ⟨fun Λ A hA => ?_⟩
  rw [Measure.map_apply hm hA, hμ.dlr Λ _ (hm hA), integral_map hm.aemeasurable
    ((isingSpec ι β).measurable_condDist Λ A hA).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  change (boxLaw β Λ σ _).toReal = (boxLaw β Λ _ A).toReal
  rw [toReal_boxLaw β Λ _ hA, toReal_boxLaw β Λ _ (hm hA), mean_not]
  rfl

/-- If the Gibbs measure is unique, its mean spin is zero at every site. -/
theorem integral_spin_eq_zero {β : ℝ}
    (h : ∃! μ : ProbabilityMeasure (Config ι),
      IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι)))
    {μ : ProbabilityMeasure (Config ι)}
    (hμ : IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι))) (x : ι → ℤ) :
    ∫ τ, spin (τ x) ∂(μ : Measure (Config ι)) = 0 := by
  have hflip : (μ : Measure (Config ι)).map (fun τ x => !τ x) = μ :=
    congrArg Subtype.val (h.unique
      (y₁ := ⟨(μ : Measure (Config ι)).map fun (τ : Config ι) x => !τ x, inferInstance⟩)
      (isGibbsMeasure_map_not hμ) hμ)
  have h1 := integral_map (μ := (μ : Measure (Config ι))) measurable_not.aemeasurable
    (continuous_spin x).measurable.aestronglyMeasurable
  have h2 (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]
  rw [hflip] at h1
  simp only [h2, integral_neg] at h1
  linarith

/-! ### The transition -/

/-- The uniqueness condition holds for `β ≤ 1 / (2 d)`, because `tanh (1 / d) < 1 / d`. -/
theorem mul_tanh_lt_one {d : ℕ} (hd : 0 < d) {β : ℝ} (h : β ≤ 1 / (2 * d)) :
    d * Real.tanh (2 * β) < 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h1 : 2 * β ≤ 1 / d := by
    calc 2 * β ≤ 2 * (1 / (2 * d)) := by linarith
      _ = 1 / d := by field_simp
  calc d * Real.tanh (2 * β) ≤ d * Real.tanh (1 / d) :=
        mul_le_mul_of_nonneg_left (BeliefPropagation.Ising.tanh_mono h1) hd'.le
    _ < d * (1 / d) := mul_lt_mul_of_pos_left (ClassicalIsing.tanh_lt_self (by positivity)) hd'
    _ = 1 := by field_simp

/-- **Phase transition of the Ising model on `ℤᵈ`, `d ≥ 2`.** For `0 ≤ β ≤ 1 / (2 d)` there is
exactly one Gibbs measure, and its mean spin is zero at every site. For `β ≥ 7/10` there are two,
one with mean spin at least `1/50` at every site and one with mean spin at most `-1/50` at every
site. The first range ends below the second.

Uniqueness is known in a wider range than stated here, for all `β ≥ 0` with `d tanh (2 β) < 1`, see
`isingSpec_existsUnique`. Nothing is said about `β` between the two ranges. That uniqueness is
monotone in `β ≥ 0` is proved in `IsingCritical`, not here. -/
theorem ising_phase_transition {d : ℕ} (hd : 2 ≤ d) :
    (1 / (2 * d) : ℝ) < 7 / 10 ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 / (2 * d) → ∃ μ : ProbabilityMeasure (Config (Fin d)),
      (∀ ν : ProbabilityMeasure (Config (Fin d)),
        IsGibbsMeasure (isingSpec (Fin d) β) (ν : Measure (Config (Fin d))) ↔ ν = μ) ∧
      ∀ x, ∫ τ, spin (τ x) ∂(μ : Measure (Config (Fin d))) = 0) ∧
    ∀ β : ℝ, 7 / 10 ≤ β → ∃ μ ν : ProbabilityMeasure (Config (Fin d)),
      IsGibbsMeasure (isingSpec (Fin d) β) (μ : Measure (Config (Fin d))) ∧
      IsGibbsMeasure (isingSpec (Fin d) β) (ν : Measure (Config (Fin d))) ∧
      (∀ x, 1 / 50 ≤ ∫ τ, spin (τ x) ∂(μ : Measure (Config (Fin d)))) ∧
      ∀ x, ∫ τ, spin (τ x) ∂(ν : Measure (Config (Fin d))) ≤ -(1 / 50) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_, fun β h0 h1 => ?_, fun β hβ => ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have hu := isingSpec_existsUnique (ι := Fin d) h0
      (by simpa using mul_tanh_lt_one (by omega) h1)
    obtain ⟨μ, hμ, huniq⟩ := id hu
    exact ⟨μ, fun ν => ⟨huniq ν, fun h => h ▸ hμ⟩, integral_spin_eq_zero hu hμ⟩
  · obtain ⟨μ, ν, hμ, hν, hp, hm, -⟩ := ising_not_unique hd hβ
    exact ⟨μ, ν, hμ, hν, hp, hm⟩

/-- **No uniqueness at low temperature.** For `d ≥ 2` and `β ≥ 7/10` there is more than one Gibbs
measure. -/
theorem not_existsUnique {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 7 / 10 ≤ β) :
    ¬ ∃! μ : ProbabilityMeasure (Config (Fin d)),
      IsGibbsMeasure (isingSpec (Fin d) β) (μ : Measure (Config (Fin d))) := fun h => by
  obtain ⟨μ, ν, hμ, hν, -, -, hne⟩ := ising_not_unique hd hβ
  exact hne (h.unique hμ hν)

/-- **Dimension two.** The Gibbs measure is unique for `0 ≤ β ≤ 1/4` and not unique for
`β ≥ 7/10`. -/
theorem ising_phase_transition_two :
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 / 4 → ∃! μ : ProbabilityMeasure (Config (Fin 2)),
      IsGibbsMeasure (isingSpec (Fin 2) β) (μ : Measure (Config (Fin 2)))) ∧
    ∀ β : ℝ, 7 / 10 ≤ β → ¬ ∃! μ : ProbabilityMeasure (Config (Fin 2)),
      IsGibbsMeasure (isingSpec (Fin 2) β) (μ : Measure (Config (Fin 2))) :=
  ⟨fun β h0 h1 => isingSpec_existsUnique h0
    (by simpa using mul_tanh_lt_one (d := 2) two_pos (β := β) (by norm_num; linarith)),
    fun _ hβ => not_existsUnique le_rfl hβ⟩

/-- **A transition point.** For `d ≥ 2` there is a `β` between `1 / (2 d)` and `7/10` such that
arbitrarily close to it there are parameters with a unique Gibbs measure and parameters without.

The set is taken in `ℝ`, so it also contains parameters `β < 0`, and the point found is positive. It
is not shown here that there is only one boundary point with `β > 0`. For `β ≥ 0` the set is an
interval by `IsingCritical.existsUnique_of_le`. -/
theorem exists_mem_frontier_uniqueness {d : ℕ} (hd : 2 ≤ d) :
    ∃ β ∈ Set.Icc (1 / (2 * d) : ℝ) (7 / 10),
      β ∈ frontier {β : ℝ | ∃! μ : ProbabilityMeasure (Config (Fin d)),
        IsGibbsMeasure (isingSpec (Fin d) β) (μ : Measure (Config (Fin d)))} := by
  set S := {β : ℝ | ∃! μ : ProbabilityMeasure (Config (Fin d)),
    IsGibbsMeasure (isingSpec (Fin d) β) (μ : Measure (Config (Fin d)))}
  have hlt := (ising_phase_transition hd).1.le
  have hl : (1 / (2 * d) : ℝ) ∈ S := isingSpec_existsUnique (by positivity)
    (by simpa using mul_tanh_lt_one (d := d) (by omega) le_rfl)
  have hr : (7 / 10 : ℝ) ∉ S := not_existsUnique hd le_rfl
  by_contra hne
  have hcov : ∀ β ∈ Set.Icc (1 / (2 * d) : ℝ) (7 / 10), β ∈ interior S ∨ β ∈ (closure S)ᶜ :=
    fun β hβ => by
      by_contra hc
      rw [not_or] at hc
      exact hne ⟨β, hβ, not_not.1 hc.2, hc.1⟩
  have hl' := Set.left_mem_Icc.2 hlt
  have hr' := Set.right_mem_Icc.2 hlt
  obtain ⟨β, -, h1, h2⟩ := isPreconnected_Icc _ _ isOpen_interior isClosed_closure.isOpen_compl
    hcov ⟨_, hl', (hcov _ hl').resolve_right fun h => h (subset_closure hl)⟩
    ⟨_, hr', (hcov _ hr').resolve_left fun h => hr (interior_subset h)⟩
  exact h2 (subset_closure (interior_subset h1))

end

end SKEFTHawking.IsingPhaseTransition
