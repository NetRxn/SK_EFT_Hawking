import SKEFTHawking.FaultTolerance.ToricCodeThreshold
import SKEFTHawking.MarkovSemigroups.Dobrushin.InfinitePairs

/-!
# Correlated noise that is local stochastic

The threshold theorems of this library assume `LocalStoch μ fail p`: every finite set `R` of
locations fails jointly with probability at most `p ^ R.card`. This file derives that hypothesis
from bounds on conditional fault probabilities, without independence.

* `LocalStoch.of_ordered_conditional`, `LocalStoch.of_conditional`: it is enough that one more fault
  multiplies the probability by at most `p`, given any set of earlier faults, or given any set of
  other faults.
* `LocalStoch.of_isGibbsMeasure`: for a Gibbs measure it is enough that the conditional fault
  probability at one site is at most `p` for every boundary condition. The site set is arbitrary and
  no Dobrushin condition is used. `localStoch_pairMeasure` is an instance with infinitely many
  interacting sites.
* `latticeGas`: faults on the vertices of a finite graph with weight
  `exp (-h * faults + J * adjacent faulty pairs)`. For `J ≥ 0` and degrees at most `Δ` it is local
  stochastic at the rate `p` with `p / (1 - p) = exp (-h + Δ J)` (`localStoch_latticeGas`,
  `sigmoid_div_one_sub`). Faults are positively correlated, strictly so for neighbours when `J > 0`
  (`latticeGas_mul_le_inter`, `latticeGas_mul_lt_inter`).
* `exists_forall_toric_gibbs_failure_le`, `exists_forall_toric_latticeGas_failure_le`: the toric
  code threshold of `ToricCodeThreshold` under such noise. For `h ≥ 7 + Δ J` the lattice gas is
  below that threshold (`sigmoid_neg_seven_lt`).
* `not_localStoch_of_rare_burst`, `toric_burst_failure`: a small fault probability at each location
  is not enough. In a common burst of probability `q` each location fails with probability `q`, but
  on many locations the law is not local stochastic at any rate below a given `p₀ < 1`. For suitable
  errors during the burst every toric code fails with probability `q`, whatever its size.

## Scope

The noise is a probability law of fault locations for one round of perfect syndrome measurement. It
is not derived from a Hamiltonian or a bath. Correlations are classical: a quantum environment that
keeps coherence between faults is not covered. The conditions are sufficient and not necessary. The
estimates are elementary and no novelty is claimed. Joint laws of flagged losses and hidden errors
are in `FlaggedNoise`.
-/

namespace SKEFTHawking.FaultTolerance

open Finset MeasureTheory Matrix
open MarkovSemigroups (GibbsSpec IsGibbsMeasure SpinConfig)
open scoped ENNReal NNReal

/-! ## Conditional bounds -/

section Conditional

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0∞}

/-- **Time-ordered criterion.** Let the locations be linearly ordered, for example by time. If,
given any finite set `S` of faults, a later location fails with conditional probability at most `p`,
the noise is local stochastic at rate `p`. The condition is written without division, and the events
need not be measurable. -/
theorem LocalStoch.of_ordered_conditional [LinearOrder ι] (hμ : μ Set.univ ≤ 1)
    (h : ∀ (S : Finset ι) (i : ι), (∀ j ∈ S, j < i) →
      μ (fail i ∩ ⋂ j ∈ S, fail j) ≤ p * μ (⋂ j ∈ S, fail j)) : LocalStoch μ fail p := by
  intro R
  induction R using Finset.induction_on_max with
  | empty => simpa using hμ
  | insert i S hi ih =>
    rw [set_biInter_insert, card_insert_of_notMem fun hm => (hi i hm).false, pow_succ']
    exact (h S i hi).trans (by gcongr)

/-- **Conditional criterion.** If, given any finite set `S` of faults, every other location fails
with conditional probability at most `p`, the noise is local stochastic at rate `p`. -/
theorem LocalStoch.of_conditional (hμ : μ Set.univ ≤ 1)
    (h : ∀ (S : Finset ι) (i : ι), i ∉ S →
      μ (fail i ∩ ⋂ j ∈ S, fail j) ≤ p * μ (⋂ j ∈ S, fail j)) : LocalStoch μ fail p := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact .of_ordered_conditional hμ fun S i hi => h S i fun hm => (hi i hm).false

end Conditional

/-! ## Gibbs measures -/

section Gibbs

variable {I S : Type*} [DecidableEq I] [MeasurableSpace S]

/-- The consistency condition of a Gibbs measure, as an integral with values in `ℝ≥0∞`. -/
theorem lintegral_condDist {γ : GibbsSpec I S} {μ : Measure (SpinConfig I S)}
    [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure γ μ) (Λ : Finset I) {A : Set (SpinConfig I S)}
    (hA : MeasurableSet A) : ∫⁻ σ, γ.condDist Λ σ A ∂μ = μ A := by
  have h : ∀ σ, γ.condDist Λ σ A = ENNReal.ofReal (γ.condDist Λ σ A).toReal := fun σ =>
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hint : Integrable (fun σ => (γ.condDist Λ σ A).toReal) μ :=
    Integrable.of_bound (γ.measurable_condDist Λ A hA).aestronglyMeasurable 1
      (ae_of_all _ fun σ => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  rw [lintegral_congr h, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun σ => ENNReal.toReal_nonneg), ← hμ.dlr Λ A hA,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Gibbs measures with a bounded single-site fault probability are local stochastic.** The site
`i` is faulty if its spin lies in `F i`. If the conditional probability of a fault at one site is at
most `p` for every configuration of the other sites, every Gibbs measure is local stochastic at rate
`p`. The site set may be infinite, and uniqueness of the Gibbs measure is not assumed. -/
theorem LocalStoch.of_isGibbsMeasure {γ : GibbsSpec I S} {μ : Measure (SpinConfig I S)}
    [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure γ μ) {F : I → Set S}
    (hF : ∀ i, MeasurableSet (F i)) {p : ℝ≥0∞}
    (hp : ∀ i σ, γ.condDist {i} σ {τ | τ i ∈ F i} ≤ p) :
    LocalStoch μ (fun i => {σ | σ i ∈ F i}) p := by
  have hm : ∀ i, MeasurableSet {σ : SpinConfig I S | σ i ∈ F i} := fun i =>
    measurable_pi_apply i (hF i)
  refine .of_conditional prob_le_one fun R i hi => ?_
  have hA : MeasurableSet (⋂ j ∈ R, {σ : SpinConfig I S | σ j ∈ F j}) :=
    Finset.measurableSet_biInter R fun j _ => hm j
  set A := ⋂ j ∈ R, {σ : SpinConfig I S | σ j ∈ F j} with hAdef
  rw [← lintegral_condDist hμ {i} ((hm i).inter hA), ← lintegral_indicator_const hA]
  refine lintegral_mono fun σ => ?_
  by_cases hσ : σ ∈ A
  · rw [Set.indicator_of_mem hσ]
    exact (measure_mono Set.inter_subset_left).trans (hp i σ)
  · -- the configuration outside `i` is fixed, so `A` cannot occur
    rw [Set.indicator_of_notMem hσ, nonpos_iff_eq_zero]
    have hsub : {τ : SpinConfig I S | ∀ x, x ∉ ({i} : Finset I) → τ x = σ x} ⊆ Aᶜ := by
      intro τ hτ hτA
      refine hσ ?_
      simp only [hAdef, Set.mem_iInter, Set.mem_ofPred_eq] at hτA ⊢
      intro j hj
      rw [← hτ j fun h => hi (mem_singleton.1 h ▸ hj)]
      exact hτA j hj
    have h1 : γ.condDist {i} σ Aᶜ = 1 :=
      le_antisymm prob_le_one ((γ.proper {i} σ).symm.trans_le (measure_mono hsub))
    exact measure_mono_null Set.inter_subset_right ((prob_compl_eq_one_iff hA).1 h1)

/-- **An instance with infinitely many interacting sites.** In the Gibbs measure of independent
pairs with coupling `K`, call a site faulty if its spin is `true`. The faults are local stochastic
at rate `exp |K| / (2 cosh K)`, for every index set of the pairs. Partners have correlation `tanh K`
(`InfinitePairs.integral_spin_mul_spin`). The rate is at least `1 / 2`, so these faults are not
rare; see `localStoch_latticeGas` for rare ones. -/
theorem localStoch_pairMeasure (κ : Type*) [DecidableEq κ] (K : ℝ) :
    LocalStoch (MarkovSemigroups.InfinitePairs.pairMeasure κ K) (fun x => {σ | σ x = true})
      (ENNReal.ofReal (Real.exp |K| / (2 * Real.cosh K))) := by
  refine LocalStoch.of_isGibbsMeasure (MarkovSemigroups.InfinitePairs.isGibbsMeasure_pairMeasure K)
    (F := fun _ => {true}) (fun _ => measurableSet_singleton _) fun x σ => ?_
  have h := MarkovSemigroups.InfinitePairs.pairSpec_single_site K x σ true
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (h.trans_le ?_)
  have hs : K * (MarkovSemigroups.InfinitePairs.spin true * MarkovSemigroups.InfinitePairs.spin
      (σ (MarkovSemigroups.InfinitePairs.partner x))) ≤ |K| := by
    cases σ (MarkovSemigroups.InfinitePairs.partner x) <;>
      simp [MarkovSemigroups.InfinitePairs.spin, le_abs_self, neg_le_abs]
  have := Real.cosh_pos K
  gcongr

end Gibbs

/-! ## A lattice gas of faults -/

section LatticeGas

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edges whose two ends are both faulty. -/
def faultyEdges (σ : V → Bool) : Finset (Sym2 V) := {e ∈ G.edgeFinset | ∀ i ∈ e, σ i = true}

/-- The weight `exp (-h * faults + J * adjacent faulty pairs)` of a fault pattern. -/
noncomputable def gasWeight (h J : ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (-h * (#{i | σ i = true} : ℕ) + J * (#(faultyEdges G σ) : ℕ))

/-- **The lattice gas of faults:** the probability law on fault patterns with weights proportional
to `gasWeight`. The parameter `h` makes faults rare and `J ≥ 0` is an attraction between
neighbours. -/
noncomputable def latticeGas (h J : ℝ) : Measure (V → Bool) :=
  ∑ σ, ENNReal.ofReal (gasWeight G h J σ / ∑ τ, gasWeight G h J τ) • Measure.dirac σ

variable {G} {h J : ℝ}

/-- The weights are positive. -/
theorem gasWeight_pos (σ : V → Bool) : 0 < gasWeight G h J σ := Real.exp_pos _

/-- The normalization is positive. -/
theorem sum_gasWeight_pos : 0 < ∑ τ, gasWeight G h J τ :=
  sum_pos (fun σ _ => gasWeight_pos σ) univ_nonempty

/-- Probabilities in the lattice gas are ratios of sums of weights. -/
theorem latticeGas_apply (A : Set (V → Bool)) [DecidablePred (· ∈ A)] :
    latticeGas G h J A =
      ENNReal.ofReal ((∑ σ with σ ∈ A, gasWeight G h J σ) / ∑ τ, gasWeight G h J τ) := by
  rw [latticeGas, _root_.sum_apply, sum_div, sum_filter,
    ENNReal.ofReal_sum_of_nonneg fun σ _ => by
      split_ifs
      · exact (div_pos (gasWeight_pos σ) sum_gasWeight_pos).le
      · exact le_rfl]
  refine sum_congr rfl fun σ _ => ?_
  rw [_root_.smul_apply, Measure.dirac_apply' _ (Set.toFinite A).measurableSet]
  by_cases hσ : σ ∈ A <;> simp [hσ]

instance latticeGas.isProbabilityMeasure : IsProbabilityMeasure (latticeGas G h J) := by
  classical
  refine ⟨?_⟩
  rw [latticeGas_apply]
  simp [(sum_gasWeight_pos (G := G) (h := h) (J := J)).ne']

/-- Adding a fault at `i` multiplies the weight by at most `exp (-h + Δ J)`, if `i` has at most `Δ`
neighbours. -/
theorem gasWeight_le_update {Δ : ℕ} (hJ : 0 ≤ J) {i : V} (hΔ : G.degree i ≤ Δ) {σ : V → Bool}
    (hσ : σ i = true) :
    gasWeight G h J σ ≤ Real.exp (-h + Δ * J) * gasWeight G h J (Function.update σ i false) := by
  have h1 : #{j | σ j = true} = #{j | Function.update σ i false j = true} + 1 := by
    rw [← card_erase_add_one (mem_filter.2 ⟨mem_univ i, hσ⟩)]
    congr 2
    ext j
    by_cases hj : j = i <;> simp [hj]
  have h2 : #(faultyEdges G σ) ≤ #(faultyEdges G (Function.update σ i false)) + Δ := by
    refine (card_le_card (t := faultyEdges G (Function.update σ i false) ∪ G.incidenceFinset i)
      fun e he => ?_).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (G.card_incidenceFinset_eq_degree i ▸ hΔ) _))
    obtain ⟨he, hf⟩ := mem_filter.1 he
    by_cases hi : i ∈ e
    · exact mem_union_right _
        (SimpleGraph.mem_incidenceFinset.2 ⟨SimpleGraph.mem_edgeFinset.1 he, hi⟩)
    · refine mem_union_left _ (mem_filter.2 ⟨he, fun j hj => ?_⟩)
      rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
      exact hf j hj
  have h2' : (#(faultyEdges G σ) : ℝ) ≤ #(faultyEdges G (Function.update σ i false)) + Δ := by
    exact_mod_cast h2
  rw [gasWeight, gasWeight, ← Real.exp_add, Real.exp_le_exp, h1]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2' hJ]

/-- The odds of the rate `sigmoid x = 1 / (1 + exp (-x))` are `exp x`. -/
theorem sigmoid_div_one_sub (x : ℝ) : x.sigmoid / (1 - x.sigmoid) = Real.exp x := by
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg, Real.exp_neg]
  have := (Real.sigmoid_pos x).ne'
  field_simp

/-- **The lattice gas is local stochastic.** For an attraction `J ≥ 0` on a finite graph with
degrees at most `Δ`, the rate is `p = sigmoid (-h + Δ J)`, that is `p / (1 - p) = exp (-h + Δ J)`
(`sigmoid_div_one_sub`). The rate does not depend on the number of sites. -/
theorem localStoch_latticeGas {Δ : ℕ} (hJ : 0 ≤ J) (hΔ : ∀ i, G.degree i ≤ Δ) :
    LocalStoch (latticeGas G h J) (fun i => {σ | σ i = true})
      (ENNReal.ofReal (Real.sigmoid (-h + Δ * J))) := by
  classical
  refine .of_conditional prob_le_one fun S i hi => ?_
  set A : Set (V → Bool) := ⋂ j ∈ S, {σ | σ j = true} with hA
  have hZ := sum_gasWeight_pos (G := G) (h := h) (J := J)
  rw [latticeGas_apply, latticeGas_apply, ← ENNReal.ofReal_mul (Real.sigmoid_nonneg _),
    ← mul_div_assoc]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hZ.le)
  set r := Real.exp (-h + Δ * J) with hr
  have hAi : ∀ σ : V → Bool, σ ∈ A → Function.update σ i false ∈ A := fun σ hσ => by
    simp only [hA, Set.mem_iInter, Set.mem_ofPred_eq] at hσ ⊢
    intro j hj
    rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
    exact hσ j hj
  -- removing the fault at `i`
  have h1 : ∑ σ with σ ∈ {σ : V → Bool | σ i = true} ∩ A, gasWeight G h J σ ≤
      r * ∑ σ with σ ∈ A ∧ σ i = false, gasWeight G h J σ := by
    rw [mul_sum]
    calc _ ≤ ∑ σ with σ ∈ {σ : V → Bool | σ i = true} ∩ A,
          r * gasWeight G h J (Function.update σ i false) :=
          sum_le_sum fun σ hσ => gasWeight_le_update hJ (hΔ i) (mem_filter.1 hσ).2.1
      _ = ∑ σ ∈ ({σ | σ ∈ {σ : V → Bool | σ i = true} ∩ A} : Finset (V → Bool)).image
            (Function.update · i false), r * gasWeight G h J σ := by
          rw [sum_image fun σ hσ τ hτ hστ => ?_]
          have h1 := (mem_filter.1 hσ).2.1
          have h2 := (mem_filter.1 hτ).2.1
          funext j
          by_cases hj : j = i
          · subst hj
            exact h1.trans h2.symm
          · simpa [hj] using congrFun hστ j
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun σ _ _ =>
            mul_nonneg (Real.exp_pos _).le (gasWeight_pos σ).le
          rintro _ hτ
          obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hτ
          exact mem_filter.2 ⟨mem_univ _, hAi σ (mem_filter.1 hσ).2.2, by simp⟩
  have h2 : ∑ σ with σ ∈ A, gasWeight G h J σ =
      ∑ σ with σ ∈ {σ : V → Bool | σ i = true} ∩ A, gasWeight G h J σ +
        ∑ σ with σ ∈ A ∧ σ i = false, gasWeight G h J σ := by
    rw [← sum_filter_add_sum_filter_not _ (fun σ : V → Bool => σ i = true), filter_filter,
      filter_filter]
    exact congrArg₂ _ (sum_congr (filter_congr fun σ _ => and_comm) fun _ _ => rfl)
      (sum_congr (filter_congr fun σ _ => by simp) fun _ _ => rfl)
  have hr0 : 0 < r := Real.exp_pos _
  have h3 : Real.sigmoid (-h + Δ * J) = r / (1 + r) := by
    rw [Real.sigmoid_def, Real.exp_neg, ← hr]
    field_simp
    exact add_comm _ _
  rw [h2, h3, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-! ### Positive correlation -/

/-- The number of faults is additive under meet and join. -/
theorem card_faults_add (σ τ : V → Bool) :
    #{i | σ i = true} + #{i | τ i = true} =
      #{i | (σ ⊓ τ) i = true} + #{i | (σ ⊔ τ) i = true} := by
  have h1 : univ.filter (fun i => (σ ⊓ τ) i = true) =
      univ.filter (fun i => σ i = true) ∩ univ.filter fun i => τ i = true := by
    ext i; simp
  have h2 : univ.filter (fun i => (σ ⊔ τ) i = true) =
      univ.filter (fun i => σ i = true) ∪ univ.filter fun i => τ i = true := by
    ext i; simp
  rw [h1, h2, card_inter_add_card_union]

/-- The faulty edges of two patterns are faulty in the join. -/
theorem faultyEdges_union_subset (σ τ : V → Bool) :
    faultyEdges G σ ∪ faultyEdges G τ ⊆ faultyEdges G (σ ⊔ τ) := by
  intro e he
  rcases mem_union.1 he with he | he <;> obtain ⟨he, hf⟩ := mem_filter.1 he <;>
    exact mem_filter.2 ⟨he, fun i hi => by simp [hf i hi]⟩

/-- The faulty edges of the meet are the common ones. -/
theorem faultyEdges_inf (σ τ : V → Bool) :
    faultyEdges G (σ ⊓ τ) = faultyEdges G σ ∩ faultyEdges G τ := by
  ext e
  simp only [faultyEdges, mem_filter, mem_inter, Pi.inf_apply]
  constructor
  · rintro ⟨he, hf⟩
    exact ⟨⟨he, fun i hi => by simpa using (by simpa using hf i hi : σ i = true ∧ τ i = true).1⟩,
      he, fun i hi => by simpa using (by simpa using hf i hi : σ i = true ∧ τ i = true).2⟩
  · rintro ⟨⟨he, hf⟩, -, hg⟩
    exact ⟨he, fun i hi => by simp [hf i hi, hg i hi]⟩

/-- The weight is log-supermodular for `J ≥ 0`, with an extra factor `exp (J n)` if the join has at
least `n` faulty edges that are faulty in neither pattern. -/
theorem gasWeight_mul_le (hJ : 0 ≤ J) {σ τ : V → Bool} {n : ℕ}
    (hn : #(faultyEdges G σ ∪ faultyEdges G τ) + n ≤ #(faultyEdges G (σ ⊔ τ))) :
    Real.exp (J * n) * (gasWeight G h J σ * gasWeight G h J τ) ≤
      gasWeight G h J (σ ⊓ τ) * gasWeight G h J (σ ⊔ τ) := by
  have h1 : (#{i | σ i = true} + #{i | τ i = true} : ℝ) =
      #{i | (σ ⊓ τ) i = true} + #{i | (σ ⊔ τ) i = true} := by
    exact_mod_cast card_faults_add σ τ
  have h2 : (#(faultyEdges G σ) + #(faultyEdges G τ) + n : ℝ) ≤
      #(faultyEdges G (σ ⊓ τ)) + #(faultyEdges G (σ ⊔ τ)) := by
    have := card_union_add_card_inter (faultyEdges G σ) (faultyEdges G τ)
    rw [← faultyEdges_inf] at this
    exact_mod_cast (by omega : #(faultyEdges G σ) + #(faultyEdges G τ) + n ≤
      #(faultyEdges G (σ ⊓ τ)) + #(faultyEdges G (σ ⊔ τ)))
  simp only [gasWeight, ← Real.exp_add, Real.exp_le_exp]
  have h3 := mul_le_mul_of_nonneg_left h2 hJ
  linear_combination h3 - h * h1

/-- **Faults are positively correlated:** for `J ≥ 0` two sites fail together at least as often as
if they were independent. -/
theorem latticeGas_mul_le_inter (hJ : 0 ≤ J) (i j : V) :
    latticeGas G h J {σ | σ i = true} * latticeGas G h J {σ | σ j = true} ≤
      latticeGas G h J ({σ | σ i = true} ∩ {σ | σ j = true}) := by
  classical
  have hZ := sum_gasWeight_pos (G := G) (h := h) (J := J)
  let f : V → (V → Bool) → ℝ := fun k σ => if σ k = true then 1 else 0
  have hf0 : ∀ k, 0 ≤ f k := fun k σ => by
    simp only [f, Pi.zero_apply]
    split_ifs <;> norm_num
  have hfm : ∀ k, Monotone (f k) := fun k σ τ hστ => by
    have hk : σ k = true → τ k = true := hστ k
    by_cases hs : σ k = true
    · simp [f, hs, hk hs]
    · simp only [f, ite_eq_right hs]
      split_ifs <;> norm_num
  have key := fkg (μ := gasWeight G h J) (f := f i) (g := f j) (fun σ => (gasWeight_pos σ).le)
    (hf0 i) (hf0 j) (hfm i) (hfm j) fun σ τ => by
      simpa using gasWeight_mul_le (h := h) hJ (n := 0)
        (by simpa using card_le_card (faultyEdges_union_subset (G := G) σ τ))
  have e1 : ∀ k, ∑ σ, gasWeight G h J σ * f k σ =
      ∑ σ with σ ∈ {σ : V → Bool | σ k = true}, gasWeight G h J σ := fun k => by
    simp [f, sum_filter]
  have e2 : ∑ σ, gasWeight G h J σ * (f i σ * f j σ) =
      ∑ σ with σ ∈ {σ : V → Bool | σ i = true} ∩ {σ | σ j = true}, gasWeight G h J σ := by
    rw [sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h1 : σ i = true <;> by_cases h2 : σ j = true <;> simp [f, h1, h2]
  rw [e1, e1, e2] at key
  rw [latticeGas_apply, latticeGas_apply, latticeGas_apply, ← ENNReal.ofReal_mul (by
    exact div_nonneg (sum_nonneg fun σ _ => (gasWeight_pos σ).le) hZ.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  nlinarith

/-- **Neighbours are strictly positively correlated** for `J > 0`. So the lattice gas on a graph
with an edge is not a product law. -/
theorem latticeGas_mul_lt_inter (hJ : 0 < J) {i j : V} (hij : G.Adj i j) :
    latticeGas G h J {σ | σ i = true} * latticeGas G h J {σ | σ j = true} <
      latticeGas G h J ({σ | σ i = true} ∩ {σ | σ j = true}) := by
  classical
  have hZ := sum_gasWeight_pos (G := G) (h := h) (J := J)
  have hne := hij.ne
  -- the total weight of the patterns with prescribed values at `i` and `j`
  let W : Bool → Bool → ℝ := fun a b =>
    ∑ σ : V → Bool, if σ i = a ∧ σ j = b then gasWeight G h J σ else 0
  have hW0 : ∀ a b, 0 < W a b := fun a b => by
    refine sum_pos' (fun σ _ => ?_) ⟨Function.update (fun _ => b) i a, mem_univ _, ?_⟩
    · split_ifs
      · exact (gasWeight_pos σ).le
      · exact le_rfl
    · simp [hne.symm, gasWeight_pos]
  have key : Real.exp J * W true false * W false true ≤ W false false * W true true := by
    refine (congrArg (· * W false true) (mul_sum _ _ _)).trans_le ?_
    have hnn : ∀ a b, (0 : (V → Bool) → ℝ) ≤
        fun σ => if σ i = a ∧ σ j = b then gasWeight G h J σ else 0 := fun a b σ => by
      dsimp only [Pi.zero_apply]
      split_ifs
      · exact (gasWeight_pos σ).le
      · exact le_rfl
    refine four_functions_theorem_univ _ _ _ _
      (fun σ => mul_nonneg (Real.exp_pos J).le (hnn true false σ)) (hnn false true)
      (hnn false false) (hnn true true) fun σ τ => ?_
    have hrhs : 0 ≤ (if (σ ⊓ τ) i = false ∧ (σ ⊓ τ) j = false then gasWeight G h J (σ ⊓ τ) else 0) *
        if (σ ⊔ τ) i = true ∧ (σ ⊔ τ) j = true then gasWeight G h J (σ ⊔ τ) else 0 :=
      mul_nonneg (hnn false false _) (hnn true true _)
    by_cases h1 : σ i = true ∧ σ j = false
    · by_cases h2 : τ i = false ∧ τ j = true
      · have he : s(i, j) ∉ faultyEdges G σ ∪ faultyEdges G τ := by
          simp [faultyEdges, h1.2, h2.1]
        have he' : insert s(i, j) (faultyEdges G σ ∪ faultyEdges G τ) ⊆ faultyEdges G (σ ⊔ τ) :=
          insert_subset (by simp [faultyEdges, hij, h1.1, h2.2]) (faultyEdges_union_subset σ τ)
        have h3 := gasWeight_mul_le (h := h) hJ.le (n := 1)
          ((card_insert_of_notMem he).symm.trans_le (card_le_card he'))
        simpa [h1.1, h1.2, h2.1, h2.2, mul_assoc] using h3
      · rw [ite_eq_right h2, mul_zero]
        exact hrhs
    · rw [ite_eq_right h1, mul_zero, zero_mul]
      exact hrhs
  have e1 : ∑ σ with σ ∈ {σ : V → Bool | σ i = true}, gasWeight G h J σ =
      W true false + W true true := by
    simp only [W, ← sum_add_distrib, sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h1 : σ i = true <;> by_cases h2 : σ j = true <;> simp [h1, h2]
  have e2 : ∑ σ with σ ∈ {σ : V → Bool | σ j = true}, gasWeight G h J σ =
      W false true + W true true := by
    simp only [W, ← sum_add_distrib, sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h1 : σ i = true <;> by_cases h2 : σ j = true <;> simp [h1, h2]
  have e3 : ∑ σ with σ ∈ {σ : V → Bool | σ i = true} ∩ {σ | σ j = true}, gasWeight G h J σ =
      W true true := by
    simp only [W, sum_filter]
    rfl
  have e4 : ∑ σ, gasWeight G h J σ =
      W false false + W false true + W true false + W true true := by
    simp only [W, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h1 : σ i = true <;> by_cases h2 : σ j = true <;> simp [h1, h2]
  rw [latticeGas_apply, latticeGas_apply, latticeGas_apply, e1, e2, e3,
    ← ENNReal.ofReal_mul (div_nonneg (add_pos (hW0 _ _) (hW0 _ _)).le hZ.le),
    ENNReal.ofReal_lt_ofReal_iff (div_pos (hW0 _ _) hZ), div_mul_div_comm,
    div_lt_div_iff₀ (mul_pos hZ hZ) hZ, ← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ hZ
  have hJ1 : 1 < Real.exp J := Real.one_lt_exp_iff.2 hJ
  have h4 := mul_lt_mul_of_pos_right hJ1 (mul_pos (hW0 true false) (hW0 false true))
  rw [e4]
  nlinarith

end LatticeGas

/-! ## The toric code under correlated noise -/

namespace ToricCode

/-- **The toric code under Gibbs noise.** Let the single-site conditional fault probability of a
specification on the edges be at most `p < p₀ = 1/(10e)²`. Then every sufficiently large torus fails
with probability at most `ε`, uniformly over the specifications, their Gibbs measures and the
minimum-weight decoders. -/
theorem exists_forall_toric_gibbs_failure_le {p : ℝ≥0} (hp : (p : ℝ) < clusterThreshold 5) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2},
        IsMinWeightDecoder (code L).HZ DX → IsMinWeightDecoder (code L).HX DZ →
      ∀ {S : Type*} [MeasurableSpace S] {γ : GibbsSpec (Edge L) S}
        {μ : Measure (SpinConfig (Edge L) S)} [IsProbabilityMeasure μ], IsGibbsMeasure γ μ →
      ∀ {F : Edge L → Set S}, (∀ e, MeasurableSet (F e)) →
        (∀ e σ, γ.condDist {e} σ {τ | τ e ∈ F e} ≤ p) →
      ∀ {eX eZ : SpinConfig (Edge L) S → Edge L → ZMod 2},
        (∀ σ e, eX σ e ≠ 0 → σ e ∈ F e) → (∀ σ e, eZ σ e ≠ 0 → σ e ∈ F e) →
        μ {σ | (code L).LogicalFailure DX DZ (eX σ) (eZ σ)} ≤ ENNReal.ofReal ε := by
  obtain ⟨L₀, h⟩ := exists_forall_toric_failure_le hp hε
  exact ⟨L₀, fun L _ hL _ _ hDX hDZ _ _ _ _ _ hμ _ hF hcond _ _ heX heZ =>
    h L hL hDX hDZ (.of_isGibbsMeasure hμ hF hcond) heX heZ⟩

/-- **The toric code under an attractive lattice gas of faults.** If the rate `sigmoid x` is below
`p₀ = 1/(10e)²`, every sufficiently large torus fails with probability at most `ε`, uniformly over
the interaction graphs on the edges with degrees at most `Δ` and the parameters with `J ≥ 0` and
`-h + Δ J ≤ x`. -/
theorem exists_forall_toric_latticeGas_failure_le {x : ℝ} (hx : x.sigmoid < clusterThreshold 5)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2},
        IsMinWeightDecoder (code L).HZ DX → IsMinWeightDecoder (code L).HX DZ →
      ∀ (G : SimpleGraph (Edge L)) [DecidableRel G.Adj] {Δ : ℕ}, (∀ e, G.degree e ≤ Δ) →
      ∀ {h J : ℝ}, 0 ≤ J → -h + Δ * J ≤ x →
      ∀ {eX eZ : (Edge L → Bool) → Edge L → ZMod 2},
        (∀ σ e, eX σ e ≠ 0 → σ e = true) → (∀ σ e, eZ σ e ≠ 0 → σ e = true) →
        latticeGas G h J {σ | (code L).LogicalFailure DX DZ (eX σ) (eZ σ)} ≤ ENNReal.ofReal ε := by
  obtain ⟨L₀, h⟩ := exists_forall_toric_failure_le (p := x.sigmoid.toNNReal)
    (by rwa [Real.coe_toNNReal _ (Real.sigmoid_nonneg x)]) hε
  exact ⟨L₀, fun L _ hL _ _ hDX hDZ G _ _ hΔ _ _ hJ hr _ _ heX heZ =>
    h L hL hDX hDZ ((localStoch_latticeGas hJ hΔ).mono
      (ENNReal.ofReal_le_ofReal (Real.sigmoid_le hr))) heX heZ⟩

/-- The rate at `-h + Δ J = -7` is below the threshold, so
`exists_forall_toric_latticeGas_failure_le` covers every field `h ≥ 7 + Δ J`. -/
theorem sigmoid_neg_seven_lt : Real.sigmoid (-7) < clusterThreshold 5 := by
  refine lt_trans ?_ clusterThreshold_five_bounds.1
  have h1 : (2.7182818283 : ℝ) ^ 7 < Real.exp 7 := by
    rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  rw [Real.sigmoid_def, neg_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
  refine lt_trans ?_ (lt_add_of_pos_left _ one_pos)
  refine lt_trans ?_ h1
  norm_num

end ToricCode

/-! ## Rare bursts -/

/-- A common burst of probability `q` on finitely many locations is local stochastic at rate `p`
exactly if `q ≤ p ^ n`, where `n` is the number of locations. `allOrNothing_localStoch` is one
direction. -/
theorem localStoch_allOrNothing_iff (ι : Type*) [Fintype ι] {q p : ℝ≥0∞} (hq : q ≤ 1) :
    LocalStoch (allOrNothing q) (fun _ : ι => ({true} : Set Bool)) p ↔
      q ≤ p ^ Fintype.card ι := by
  have hset : ∀ R : Finset ι, R.Nonempty → (⋂ i ∈ R, ({true} : Set Bool)) = {true} := fun R hR =>
    Set.biInter_const (s := (R : Set ι)) hR _
  constructor
  · intro h
    rcases (univ : Finset ι).eq_empty_or_nonempty with h0 | h0
    · rwa [← card_univ, h0, card_empty, pow_zero]
    · have := h univ
      rwa [hset _ h0, allOrNothing_true, card_univ] at this
  · intro h R
    rcases R.eq_empty_or_nonempty with rfl | hR
    · rw [card_empty, pow_zero]
      exact (measure_mono (Set.subset_univ _)).trans (allOrNothing_univ hq).le
    · rw [hset R hR, allOrNothing_true]
      rcases le_total p 1 with hp | hp
      · exact h.trans (pow_le_pow_right_of_le_one hp R.card_le_univ)
      · exact hq.trans (one_le_pow₀ hp)

/-- **A small fault probability at each location is not enough.** Let all locations fail together
with probability `q > 0`, however small, and otherwise none. Each location fails with probability
`q` (`allOrNothing_true`). For every `p₀ < 1`, if there are enough locations then the law is not
local stochastic at any rate `p ≤ p₀`. So a threshold theorem for local stochastic noise does not
apply, even if `q` is far below the threshold. -/
theorem not_localStoch_of_rare_burst {q p₀ : ℝ≥0∞} (hq0 : 0 < q) (hq1 : q ≤ 1) (hp₀ : p₀ < 1) :
    ∃ N₀ : ℕ, ∀ (ι : Type*) [Fintype ι], N₀ ≤ Fintype.card ι → ∀ p ≤ p₀,
      ¬ LocalStoch (allOrNothing q) (fun _ : ι => ({true} : Set Bool)) p := by
  obtain ⟨N₀, h⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp₀).eventually_lt_const
    hq0).exists_forall_of_atTop
  refine ⟨N₀, fun ι _ hN p hp hloc => ?_⟩
  exact ((localStoch_allOrNothing_iff ι hq1).1 hloc).not_gt
    ((pow_le_pow_left hp _).trans_lt (h _ hN))

/-- **The burst defeats the toric code at every size.** For every `L` there are `Z` errors, present
only during the burst, for which the failure probability is exactly `q`, with any minimum-weight
decoders. Each edge fails with probability `q` (`allOrNothing_true`). So no positive bound on the
fault probability of the single edges alone makes the failure probability tend to zero. -/
theorem ToricCode.toric_burst_failure (q : ℝ≥0∞) (L : ℕ) [NeZero L] :
    ∃ eZ : Bool → ToricCode.Edge L → ZMod 2, (∀ ω e, eZ ω e ≠ 0 → ω ∈ ({true} : Set Bool)) ∧
      ∀ {DX DZ : (ToricCode.Site L → ZMod 2) → ToricCode.Edge L → ZMod 2},
        IsMinWeightDecoder (ToricCode.code L).HZ DX →
        IsMinWeightDecoder (ToricCode.code L).HX DZ →
        allOrNothing q {ω | (ToricCode.code L).LogicalFailure DX DZ 0 (eZ ω)} = q := by
  obtain ⟨c, hc, hW, -⟩ := ToricCode.exists_logical_card_eq L
  have hD0 : ∀ {H : Matrix (ToricCode.Site L) (ToricCode.Edge L) (ZMod 2)}
      {D : (ToricCode.Site L → ZMod 2) → ToricCode.Edge L → ZMod 2},
      IsMinWeightDecoder H D → D 0 = 0 := fun {H D} hD => by
    have h := (hD 0).2
    have h0 : binSupp (0 : ToricCode.Edge L → ZMod 2) = ∅ := by
      ext e
      simp
    rw [mulVec_zero, h0, card_empty, Nat.le_zero, card_eq_zero] at h
    funext e
    by_contra hne
    exact notMem_empty e (h ▸ mem_binSupp.2 hne)
  refine ⟨fun ω => if ω then c else 0, fun ω e h => ?_, fun {DX DZ} hDX hDZ => ?_⟩
  · cases ω
    · simp at h
    · rfl
  · have hset : {ω : Bool | (ToricCode.code L).LogicalFailure DX DZ 0 (if ω then c else 0)} =
        {true} := by
      ext ω
      cases ω <;> simp [CSSCode.LogicalFailure, hD0 hDX, hD0 hDZ, hc, hW]
    rw [hset, allOrNothing_true]

end SKEFTHawking.FaultTolerance
