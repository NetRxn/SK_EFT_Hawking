/-
Correlated noise with flagged losses and hidden errors.

`FlaggedLossThreshold` assumes the joint law `FlaggedStoch μ flag hid q p`: for disjoint finite
sets `A`, `B` of locations, all of `A` is flagged and all of `B` has hidden errors with
probability at most `q^|A| p^|B|`. Independent locations, and laws for which the joint law
fails, are treated there. This file derives the joint law from bounds on conditional
probabilities, without independence.

* `FlaggedStoch.of_conditional`: without independence, it is enough that one more flag
  multiplies the probability by at most `q`, given any other flags and hidden errors, and that
  the hidden errors alone are local stochastic at rate `p`.
* `FlaggedStoch.of_isGibbsMeasure`: for a Gibbs measure it is enough that, for every
  configuration of the other sites, one site is flagged with probability at most `q` and has a
  hidden error with probability at most `p`. `flaggedStoch_pairMeasure` is an instance, with
  infinitely many interacting sites for infinite `κ`; its rates are too large for a threshold.
* `flagGas`: a law on the vertices of a finite graph in which a flag and a hidden error at
  neighbouring sites attract each other with strength `J ≥ 0`. For degrees at most `Δ` the joint
  law holds at the rates `q`, `p` with `q / (1 - q) = exp (-hF + Δ J)` and
  `p / (1 - p) = exp (-hH + Δ J)` (`flaggedStoch_flagGas`, `sigmoid_div_one_sub`).
  On two neighbouring sites the correlation is strictly positive for `J > 0`
  (`flagGas_mul_lt_inter`). On larger graphs the sign of the correlation is not proved.
* `ToricCode.exists_forall_toric_flagGas_failure_le`: the toric code with the gas on its edges.
  For `3 (q + 2 √p) < 1` the failure probability tends to zero with the size of the torus,
  uniformly over the graphs with degrees at most `Δ`. `ToricCode.flagGas_example`: the `3 × 3`
  torus with `hF = 4`, `hH = 8.8`, `J = 0.1` and degrees at most `6`; the failure probability is at
  most `1/25`. `ToricCode.sharedVertexGraph_degree` gives a graph with all degrees equal to `6`.

Limits. These are classical probability laws of flags and errors, one flag for each column of a
check matrix. They are not derived from a Hamiltonian or from a device. In a circuit a flag can
mark a whole location with several possible faults; that case is not treated. The conditions are
sufficient and not necessary. The estimates are elementary and no novelty is claimed.
-/

import SKEFTHawking.FaultTolerance.CorrelatedNoise
import SKEFTHawking.FaultTolerance.FlaggedLossThreshold

namespace SKEFTHawking.FaultTolerance

open Finset MeasureTheory Matrix
open MarkovSemigroups (GibbsSpec IsGibbsMeasure SpinConfig)
open scoped ENNReal NNReal

/-! ## Conditional bounds -/

section Conditional

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} {μ : Measure Ω} {flag hid : ι → Set Ω}
  {q p : ℝ≥0∞}

/-- **Conditional criterion.** Let the hidden errors be local stochastic at rate `p`. If, given
any flags on `A` and hidden errors on `B`, every other location is flagged with conditional
probability at most `q`, the joint law holds at the rates `q`, `p`. The condition is written
without division, and the events need not be measurable. -/
theorem FlaggedStoch.of_conditional (hhid : LocalStoch μ hid p)
    (hflag : ∀ (A B : Finset ι) (i : ι), Disjoint A B → i ∉ A → i ∉ B →
      μ (flag i ∩ ((⋂ j ∈ A, flag j) ∩ ⋂ j ∈ B, hid j)) ≤
        q * μ ((⋂ j ∈ A, flag j) ∩ ⋂ j ∈ B, hid j)) :
    FlaggedStoch μ flag hid q p := by
  classical
  intro A B
  induction A using Finset.induction_on with
  | empty => intro _; simpa using hhid B
  | insert i A hi ih =>
    intro hAB
    obtain ⟨hiB, hAB'⟩ := disjoint_insert_left.1 hAB
    rw [set_biInter_insert, Set.inter_assoc, card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (hflag A B i hAB' hi hiB).trans (by gcongr; exact ih hAB')

end Conditional

/-! ## Gibbs measures -/

section Gibbs

variable {I S : Type*} [DecidableEq I] [MeasurableSpace S]

/-- If one site is in `F` with conditional probability at most `q` for every configuration of
the other sites, the same bound holds given an event `E` that does not depend on that site. -/
theorem measure_inter_le_of_condDist {γ : GibbsSpec I S} {μ : Measure (SpinConfig I S)}
    [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure γ μ) {i : I} {F : Set S} (hF : MeasurableSet F)
    {q : ℝ≥0∞} (hq : ∀ σ, γ.condDist {i} σ {τ | τ i ∈ F} ≤ q) {E : Set (SpinConfig I S)}
    (hE : MeasurableSet E) (hi : ∀ σ τ : SpinConfig I S, (∀ x, x ≠ i → τ x = σ x) → τ ∈ E → σ ∈ E) :
    μ ({σ | σ i ∈ F} ∩ E) ≤ q * μ E := by
  have hm : MeasurableSet {σ : SpinConfig I S | σ i ∈ F} := measurable_pi_apply i hF
  rw [← lintegral_condDist hμ {i} (hm.inter hE), ← lintegral_indicator_const hE]
  refine lintegral_mono fun σ => ?_
  by_cases hσ : σ ∈ E
  · rw [Set.indicator_of_mem hσ]
    exact (measure_mono Set.inter_subset_left).trans (hq σ)
  · -- the configuration outside `i` is fixed, so `E` cannot occur
    rw [Set.indicator_of_notMem hσ, nonpos_iff_eq_zero]
    have hsub : {τ : SpinConfig I S | ∀ x, x ∉ ({i} : Finset I) → τ x = σ x} ⊆ Eᶜ :=
      fun τ hτ hτE => hσ (hi σ τ (fun x hx => hτ x (by simpa using hx)) hτE)
    have h1 : γ.condDist {i} σ Eᶜ = 1 :=
      le_antisymm prob_le_one ((γ.proper {i} σ).symm.trans_le (measure_mono hsub))
    exact measure_mono_null Set.inter_subset_right ((prob_compl_eq_one_iff hE).1 h1)

/-- **Gibbs measures with bounded conditional probabilities at one site.** Site `i` is flagged if
its spin lies in `F i` and has a hidden error if it lies in `G i`. If for every configuration of
the other sites these have conditional probabilities at most `q` and at most `p`, every Gibbs
measure satisfies the joint law. The site set may be infinite, and uniqueness of the Gibbs
measure is not assumed. -/
theorem FlaggedStoch.of_isGibbsMeasure {γ : GibbsSpec I S} {μ : Measure (SpinConfig I S)}
    [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure γ μ) {F G : I → Set S}
    (hF : ∀ i, MeasurableSet (F i)) (hG : ∀ i, MeasurableSet (G i)) {q p : ℝ≥0∞}
    (hq : ∀ i σ, γ.condDist {i} σ {τ | τ i ∈ F i} ≤ q)
    (hp : ∀ i σ, γ.condDist {i} σ {τ | τ i ∈ G i} ≤ p) :
    FlaggedStoch μ (fun i => {σ | σ i ∈ F i}) (fun i => {σ | σ i ∈ G i}) q p := by
  refine .of_conditional (.of_isGibbsMeasure hμ hG hp) fun A B i _ hiA hiB =>
    measure_inter_le_of_condDist hμ (hF i) (hq i) ?_ fun σ τ hτ hE => ?_
  · exact (Finset.measurableSet_biInter A fun j _ => measurable_pi_apply j (hF j)).inter
      (Finset.measurableSet_biInter B fun j _ => measurable_pi_apply j (hG j))
  · simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hE ⊢
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [← hτ j fun h => hiA (h ▸ hj)]; exact hE.1 j hj
    · rw [← hτ j fun h => hiB (h ▸ hj)]; exact hE.2 j hj

/-- **An instance of `FlaggedStoch.of_isGibbsMeasure`, with infinitely many interacting sites for
infinite `κ`.** In the Gibbs measure of independent pairs with coupling `K`, call a site flagged if
its spin is `true` and let it have a hidden error if its spin is `false`. The joint law holds with
both rates `exp |K| / (2 cosh K)`, for every index set `κ` of the pairs. The product of the two
spins of a pair has mean `tanh K` (`InfinitePairs.integral_spin_mul_spin`), so partners are not
independent for `K ≠ 0`. Both rates are at least `1/2`, and the threshold theorems need
`(w - 1) (q + 2 √p) < 1`, so this instance never satisfies their hypothesis. For rare faults see
`flaggedStoch_flagGas` and `ToricCode.exists_forall_toric_flagGas_failure_le`. -/
theorem flaggedStoch_pairMeasure (κ : Type*) [DecidableEq κ] (K : ℝ) :
    FlaggedStoch (MarkovSemigroups.InfinitePairs.pairMeasure κ K) (fun x => {σ | σ x = true})
      (fun x => {σ | σ x = false}) (ENNReal.ofReal (Real.exp |K| / (2 * Real.cosh K)))
      (ENNReal.ofReal (Real.exp |K| / (2 * Real.cosh K))) := by
  have key : ∀ (b : Bool) x σ, (MarkovSemigroups.InfinitePairs.pairSpec κ K).condDist {x} σ
      {τ | τ x ∈ ({b} : Set Bool)} ≤ ENNReal.ofReal (Real.exp |K| / (2 * Real.cosh K)) := by
    intro b x σ
    have h := MarkovSemigroups.InfinitePairs.pairSpec_single_site K x σ b
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
      (h.trans_le ?_)
    have hs : K * (MarkovSemigroups.InfinitePairs.spin b * MarkovSemigroups.InfinitePairs.spin
        (σ (MarkovSemigroups.InfinitePairs.partner x))) ≤ |K| := by
      cases b <;> cases σ (MarkovSemigroups.InfinitePairs.partner x) <;>
        simp [MarkovSemigroups.InfinitePairs.spin, le_abs_self, neg_le_abs]
    have := Real.cosh_pos K
    gcongr
  exact FlaggedStoch.of_isGibbsMeasure
    (MarkovSemigroups.InfinitePairs.isGibbsMeasure_pairMeasure K) (F := fun _ => {true})
    (G := fun _ => {false}) (fun _ => measurableSet_singleton _)
    (fun _ => measurableSet_singleton _) (key true) (key false)

end Gibbs

/-! ## A gas of flags and hidden errors that attract each other -/

section FlagGas

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The pairs of a flagged site and a neighbouring site with a hidden error. -/
def contactPairs (σ : V → ColumnState) : Finset (V × V) :=
  {x | G.Adj x.1 x.2 ∧ σ x.1 = .flagged ∧ σ x.2 = .hidden}

/-- The weight `exp (-hF * flags - hH * hidden errors + J * contacts)`. -/
noncomputable def flagWeight (hF hH J : ℝ) (σ : V → ColumnState) : ℝ :=
  Real.exp (-hF * (#{i | σ i = .flagged} : ℕ) - hH * (#{i | σ i = .hidden} : ℕ) +
    J * (#(contactPairs G σ) : ℕ))

/-- **The gas of flags and hidden errors:** the probability law with weights proportional to
`flagWeight`. `hF` and `hH` make flags and hidden errors rare, and `J ≥ 0` is an attraction
between a flag and a hidden error at neighbouring sites. -/
noncomputable def flagGas (hF hH J : ℝ) : Measure (V → ColumnState) :=
  ∑ σ, ENNReal.ofReal (flagWeight G hF hH J σ / ∑ τ, flagWeight G hF hH J τ) • Measure.dirac σ

variable {G} {hF hH J : ℝ}

omit [DecidableEq V] in
/-- The weights are positive. -/
theorem flagWeight_pos (σ : V → ColumnState) : 0 < flagWeight G hF hH J σ := Real.exp_pos _

/-- The normalization is positive. -/
theorem sum_flagWeight_pos : 0 < ∑ τ, flagWeight G hF hH J τ :=
  sum_pos (fun σ _ => flagWeight_pos σ) univ_nonempty

/-- Probabilities in the gas are ratios of sums of weights. -/
theorem flagGas_apply (E : Set (V → ColumnState)) [DecidablePred (· ∈ E)] :
    flagGas G hF hH J E =
      ENNReal.ofReal ((∑ σ with σ ∈ E, flagWeight G hF hH J σ) / ∑ τ, flagWeight G hF hH J τ) := by
  rw [flagGas, _root_.sum_apply, sum_div, sum_filter,
    ENNReal.ofReal_sum_of_nonneg fun σ _ => by
      split_ifs
      · exact (div_pos (flagWeight_pos σ) sum_flagWeight_pos).le
      · exact le_rfl]
  refine sum_congr rfl fun σ _ => ?_
  rw [_root_.smul_apply, Measure.dirac_apply' _ (Set.toFinite E).measurableSet]
  by_cases hσ : σ ∈ E <;> simp [hσ]

instance flagGas.isProbabilityMeasure : IsProbabilityMeasure (flagGas G hF hH J) := by
  classical
  refine ⟨?_⟩
  rw [flagGas_apply]
  simp [(sum_flagWeight_pos (G := G) (hF := hF) (hH := hH) (J := J)).ne']

private theorem filter_update_eq (σ : V → ColumnState) (i : V) {s : ColumnState}
    (hs : s ≠ .ok) : univ.filter (fun j => Function.update σ i .ok j = s) =
      (univ.filter fun j => σ j = s).erase i := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [hs.symm]
  · simp [hj]

/-- Adding a flag at `i` multiplies the weight by at most `exp (-hF + Δ J)`, if `i` has at most
`Δ` neighbours. -/
theorem flagWeight_flagged_le {Δ : ℕ} (hJ : 0 ≤ J) {i : V} (hΔ : G.degree i ≤ Δ)
    {σ : V → ColumnState} (hσ : σ i = .flagged) :
    flagWeight G hF hH J σ ≤
      Real.exp (-hF + Δ * J) * flagWeight G hF hH J (Function.update σ i .ok) := by
  have h1 : #{j | σ j = .flagged} = #{j | Function.update σ i .ok j = .flagged} + 1 := by
    rw [filter_update_eq σ i (by decide), card_erase_add_one (mem_filter.2 ⟨mem_univ i, hσ⟩)]
  have h2 : #{j | σ j = .hidden} = #{j | Function.update σ i .ok j = .hidden} := by
    rw [filter_update_eq σ i (by decide), erase_eq_of_notMem (by simp [hσ])]
  have h3 : #(contactPairs G σ) ≤ #(contactPairs G (Function.update σ i .ok)) + Δ := by
    refine (card_le_card (t := contactPairs G (Function.update σ i .ok) ∪
      (G.neighborFinset i).image fun j => (i, j)) fun x hx => ?_).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_image_le.trans (by simpa using hΔ)) _))
    obtain ⟨ha, hb, hc⟩ := (mem_filter.1 hx).2
    by_cases h : x.1 = i
    · exact mem_union_right _ (mem_image.2 ⟨x.2, by simpa [← h] using ha, by rw [← h]⟩)
    · have h' : x.2 ≠ i := by rintro h'; rw [h', hσ] at hc; cases hc
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ha, by simpa [h] using hb,
        by simpa [h'] using hc⟩)
  have h3' : (#(contactPairs G σ) : ℝ) ≤ #(contactPairs G (Function.update σ i .ok)) + Δ := by
    exact_mod_cast h3
  rw [flagWeight, flagWeight, ← Real.exp_add, Real.exp_le_exp, h1, h2]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h3' hJ]

/-- Adding a hidden error at `i` multiplies the weight by at most `exp (-hH + Δ J)`, if `i` has
at most `Δ` neighbours. -/
theorem flagWeight_hidden_le {Δ : ℕ} (hJ : 0 ≤ J) {i : V} (hΔ : G.degree i ≤ Δ)
    {σ : V → ColumnState} (hσ : σ i = .hidden) :
    flagWeight G hF hH J σ ≤
      Real.exp (-hH + Δ * J) * flagWeight G hF hH J (Function.update σ i .ok) := by
  have h1 : #{j | σ j = .hidden} = #{j | Function.update σ i .ok j = .hidden} + 1 := by
    rw [filter_update_eq σ i (by decide), card_erase_add_one (mem_filter.2 ⟨mem_univ i, hσ⟩)]
  have h2 : #{j | σ j = .flagged} = #{j | Function.update σ i .ok j = .flagged} := by
    rw [filter_update_eq σ i (by decide), erase_eq_of_notMem (by simp [hσ])]
  have h3 : #(contactPairs G σ) ≤ #(contactPairs G (Function.update σ i .ok)) + Δ := by
    refine (card_le_card (t := contactPairs G (Function.update σ i .ok) ∪
      (G.neighborFinset i).image fun j => (j, i)) fun x hx => ?_).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_image_le.trans (by simpa using hΔ)) _))
    obtain ⟨ha, hb, hc⟩ := (mem_filter.1 hx).2
    by_cases h : x.2 = i
    · exact mem_union_right _ (mem_image.2 ⟨x.1, by simpa [← h] using ha.symm, by rw [← h]⟩)
    · have h' : x.1 ≠ i := by rintro h'; rw [h', hσ] at hb; cases hb
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ha, by simpa [h'] using hb,
        by simpa [h] using hc⟩)
  have h3' : (#(contactPairs G σ) : ℝ) ≤ #(contactPairs G (Function.update σ i .ok)) + Δ := by
    exact_mod_cast h3
  rw [flagWeight, flagWeight, ← Real.exp_add, Real.exp_le_exp, h1, h2]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h3' hJ]

/-- If a fault of kind `s` at `i` multiplies every weight by at most `exp x`, its probability
given an event `E` that survives the removal of the fault is at most `sigmoid x`. -/
theorem flagGas_inter_le {i : V} {s : ColumnState} (hs : s ≠ .ok) {x : ℝ}
    (hW : ∀ σ : V → ColumnState, σ i = s →
      flagWeight G hF hH J σ ≤ Real.exp x * flagWeight G hF hH J (Function.update σ i .ok))
    {E : Set (V → ColumnState)} (hE : ∀ σ ∈ E, Function.update σ i .ok ∈ E) :
    flagGas G hF hH J ({σ | σ i = s} ∩ E) ≤
      ENNReal.ofReal (Real.sigmoid x) * flagGas G hF hH J E := by
  classical
  have hZ := sum_flagWeight_pos (G := G) (hF := hF) (hH := hH) (J := J)
  rw [flagGas_apply, flagGas_apply, ← ENNReal.ofReal_mul (Real.sigmoid_nonneg _), ← mul_div_assoc]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hZ.le)
  have h1 : ∑ σ with σ ∈ {σ : V → ColumnState | σ i = s} ∩ E, flagWeight G hF hH J σ ≤
      Real.exp x * ∑ σ with σ ∈ E ∧ ¬σ i = s, flagWeight G hF hH J σ := by
    rw [mul_sum]
    calc _ ≤ ∑ σ with σ ∈ {σ : V → ColumnState | σ i = s} ∩ E,
          Real.exp x * flagWeight G hF hH J (Function.update σ i .ok) :=
          sum_le_sum fun σ hσ => hW σ (mem_filter.1 hσ).2.1
      _ = ∑ σ ∈ ({σ | σ ∈ {σ : V → ColumnState | σ i = s} ∩ E} :
            Finset (V → ColumnState)).image (Function.update · i .ok),
            Real.exp x * flagWeight G hF hH J σ := by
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
            mul_nonneg (Real.exp_pos _).le (flagWeight_pos σ).le
          rintro _ hτ
          obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hτ
          exact mem_filter.2 ⟨mem_univ _, hE σ (mem_filter.1 hσ).2.2, by simpa using hs.symm⟩
  have h2 : ∑ σ with σ ∈ E, flagWeight G hF hH J σ =
      ∑ σ with σ ∈ {σ : V → ColumnState | σ i = s} ∩ E, flagWeight G hF hH J σ +
        ∑ σ with σ ∈ E ∧ ¬σ i = s, flagWeight G hF hH J σ := by
    rw [← sum_filter_add_sum_filter_not _ (fun σ : V → ColumnState => σ i = s), filter_filter,
      filter_filter]
    exact congrArg (· + _) (sum_congr (filter_congr fun σ _ => and_comm) fun _ _ => rfl)
  have hr0 := Real.exp_pos x
  have h3 : Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp
    exact add_comm _ _
  rw [h2, h3, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- **The gas satisfies the joint law.** For an attraction `J ≥ 0` between flags and neighbouring
hidden errors on a finite graph with degrees at most `Δ`, the rates are
`q = sigmoid (-hF + Δ J)` and `p = sigmoid (-hH + Δ J)`. They do not depend on the number of
sites. -/
theorem flaggedStoch_flagGas {Δ : ℕ} (hJ : 0 ≤ J) (hΔ : ∀ i, G.degree i ≤ Δ) :
    FlaggedStoch (flagGas G hF hH J) (fun i => {σ | σ i = .flagged}) (fun i => {σ | σ i = .hidden})
      (ENNReal.ofReal (Real.sigmoid (-hF + Δ * J)))
      (ENNReal.ofReal (Real.sigmoid (-hH + Δ * J))) := by
  have hupd : ∀ (A : Finset V) (s : ColumnState) (i : V) (σ : V → ColumnState), i ∉ A →
      σ ∈ ⋂ j ∈ A, {σ : V → ColumnState | σ j = s} →
      Function.update σ i .ok ∈ ⋂ j ∈ A, {σ : V → ColumnState | σ j = s} := fun A s i σ hi h => by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h ⊢
    intro j hj
    rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
    exact h j hj
  refine .of_conditional (.of_conditional prob_le_one fun B i hi => ?_) fun A B i _ hiA hiB => ?_
  · exact flagGas_inter_le (by decide) (fun σ hσ => flagWeight_hidden_le hJ (hΔ i) hσ)
      fun σ hσ => hupd B _ i σ hi hσ
  · exact flagGas_inter_le (by decide) (fun σ hσ => flagWeight_flagged_le hJ (hΔ i) hσ)
      fun σ hσ => ⟨hupd A _ i σ hiA hσ.1, hupd B _ i σ hiB hσ.2⟩

/-- **The attraction is real.** On two neighbouring sites and for `J > 0`, a flag at one site and
a hidden error at the other occur together strictly more often than if they were independent. So
this law is not covered by `FlaggedStoch.of_iIndepFun`. -/
theorem flagGas_mul_lt_inter (hJ : 0 < J) :
    flagGas (⊤ : SimpleGraph (Fin 2)) hF hH J {σ | σ 0 = .flagged} *
        flagGas (⊤ : SimpleGraph (Fin 2)) hF hH J {σ | σ 1 = .hidden} <
      flagGas (⊤ : SimpleGraph (Fin 2)) hF hH J ({σ | σ 0 = .flagged} ∩ {σ | σ 1 = .hidden}) := by
  classical
  set a := Real.exp (-hF) with ha
  set b := Real.exp (-hH) with hb
  set c := Real.exp J with hc
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < b := Real.exp_pos _
  have hc1 : 1 < c := Real.one_lt_exp_iff.2 hJ
  have hsum : ∀ f : (Fin 2 → ColumnState) → ℝ, ∑ σ, f σ =
      ∑ s : ColumnState, ∑ t : ColumnState, f ![s, t] := fun f => by
    rw [← (finTwoArrowEquiv ColumnState).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have h3 : ∀ f : ColumnState → ℝ, ∑ s, f s = f .ok + f .flagged + f .hidden := fun f => by
    have : (univ : Finset ColumnState) = {.ok, .flagged, .hidden} := by decide
    rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]
  have hW : ∀ (σ : Fin 2 → ColumnState) (n m k : ℕ), #{i | σ i = .flagged} = n →
      #{i | σ i = .hidden} = m → #(contactPairs (⊤ : SimpleGraph (Fin 2)) σ) = k →
      flagWeight (⊤ : SimpleGraph (Fin 2)) hF hH J σ = a ^ n * b ^ m * c ^ k := by
    rintro σ _ _ _ rfl rfl rfl
    rw [flagWeight, ha, hb, hc, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
      ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have w1 := hW ![.ok, .ok] 0 0 0 (by decide) (by decide) (by decide)
  have w2 := hW ![.ok, .flagged] 1 0 0 (by decide) (by decide) (by decide)
  have w3 := hW ![.ok, .hidden] 0 1 0 (by decide) (by decide) (by decide)
  have w4 := hW ![.flagged, .ok] 1 0 0 (by decide) (by decide) (by decide)
  have w5 := hW ![.flagged, .flagged] 2 0 0 (by decide) (by decide) (by decide)
  have w6 := hW ![.flagged, .hidden] 1 1 1 (by decide) (by decide) (by decide)
  have w7 := hW ![.hidden, .ok] 0 1 0 (by decide) (by decide) (by decide)
  have w8 := hW ![.hidden, .flagged] 1 1 1 (by decide) (by decide) (by decide)
  have w9 := hW ![.hidden, .hidden] 0 2 0 (by decide) (by decide) (by decide)
  have e0 : ∑ σ, flagWeight (⊤ : SimpleGraph (Fin 2)) hF hH J σ =
      1 + 2 * a + 2 * b + a ^ 2 + b ^ 2 + 2 * (a * b * c) := by
    simp only [hsum, h3, w1, w2, w3, w4, w5, w6, w7, w8, w9]; ring
  have e1 : ∑ σ with σ ∈ {σ : Fin 2 → ColumnState | σ 0 = .flagged},
      flagWeight (⊤ : SimpleGraph (Fin 2)) hF hH J σ = a + a ^ 2 + a * b * c := by
    rw [sum_filter, hsum]
    simp [h3, w4, w5, w6]
  have e2 : ∑ σ with σ ∈ {σ : Fin 2 → ColumnState | σ 1 = .hidden},
      flagWeight (⊤ : SimpleGraph (Fin 2)) hF hH J σ = b + a * b * c + b ^ 2 := by
    rw [sum_filter, hsum]
    simp [h3, w3, w6, w9]
  have e3 : ∑ σ with σ ∈ {σ : Fin 2 → ColumnState | σ 0 = .flagged} ∩ {σ | σ 1 = .hidden},
      flagWeight (⊤ : SimpleGraph (Fin 2)) hF hH J σ = a * b * c := by
    rw [sum_filter, hsum]
    simp [h3, w6]
  have hc0 : 0 < c := Real.exp_pos _
  set Z := 1 + 2 * a + 2 * b + a ^ 2 + b ^ 2 + 2 * (a * b * c) with hZdef
  have hZ : 0 < Z := by positivity
  have hn : 0 ≤ (a + a ^ 2 + a * b * c) / Z := by positivity
  have hpos : 0 < a * b * c / Z := by positivity
  rw [flagGas_apply, flagGas_apply, flagGas_apply, e0, e1, e2, e3, ← ENNReal.ofReal_mul hn,
    ENNReal.ofReal_lt_ofReal_iff hpos, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hZ hZ) hZ,
    ← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ hZ
  have h5 : 0 < a * b * ((c - 1) * (1 + a + b + a * b * (1 + c))) := by
    have := sub_pos.2 hc1
    positivity
  have h6 : a * b * c * Z - (a + a ^ 2 + a * b * c) * (b + a * b * c + b ^ 2) =
      a * b * ((c - 1) * (1 + a + b + a * b * (1 + c))) := by rw [hZdef]; ring
  linarith

end FlagGas

/-! ## The toric code with the gas on its edges -/

namespace ToricCode

/-- An error that vanishes without a fault is supported on hidden errors outside the flags. -/
private theorem hidden_of_ne_zero {E : Type*} [Fintype E] {e : (E → ColumnState) → E → ZMod 2}
    (he : ∀ σ i, σ i = .ok → e σ i = 0) (σ : E → ColumnState) :
    ∀ i ∉ (univ.filter fun i => σ i = .flagged), e σ i ≠ 0 → σ i = .hidden := fun i hi hne => by
  have h1 : σ i ≠ .flagged := by simpa using hi
  have h2 : σ i ≠ .ok := fun h => hne (he σ i h)
  revert h1 h2
  generalize σ i = s
  cases s <;> simp

/-- **Vanishing failure probability with correlated flags and hidden errors.** Let the edges of the
torus carry the gas `flagGas` with attraction `J ≥ 0` on any graph with degrees at most `Δ`, and let
`q = sigmoid (-hF + Δ J)` and `p = sigmoid (-hH + Δ J)` satisfy `3 (q + 2 √p) < 1`. For each
`ε > 0`, every sufficiently large torus fails with probability at most `ε`, uniformly over these
graphs, the decoders that use the flags, and the errors on flagged edges. -/
theorem exists_forall_toric_flagGas_failure_le {Δ : ℕ} {hF hH J : ℝ} (hJ : 0 ≤ J)
    (hy : 3 * (Real.sigmoid (-hF + Δ * J) + 2 * √(Real.sigmoid (-hH + Δ * J))) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (G : SimpleGraph (Edge L)) [DecidableRel G.Adj], (∀ i, G.degree i ≤ Δ) →
      ∀ {DX DZ : Finset (Edge L) → (Site L → ZMod 2) → Edge L → ZMod 2},
        IsFlagDecoder (code L).HZ DX → IsFlagDecoder (code L).HX DZ →
      ∀ {eX eZ : (Edge L → ColumnState) → Edge L → ZMod 2},
        (∀ σ i, σ i = .ok → eX σ i = 0) → (∀ σ i, σ i = .ok → eZ σ i = 0) →
        flagGas G hF hH J {σ | (code L).LogicalFailure (DX {i | σ i = .flagged})
          (DZ {i | σ i = .flagged}) (eX σ) (eZ σ)} ≤ ENNReal.ofReal ε := by
  have hq := Real.coe_toNNReal _ (Real.sigmoid_nonneg (-hF + Δ * J))
  have hp := Real.coe_toNNReal _ (Real.sigmoid_nonneg (-hH + Δ * J))
  obtain ⟨L₀, h⟩ := exists_forall_toric_flaggedFailure_le
    (q := (Real.sigmoid (-hF + Δ * J)).toNNReal) (p := (Real.sigmoid (-hH + Δ * J)).toNNReal)
    (by rw [hq, hp]; exact hy) hε
  refine ⟨L₀, fun L _ hL G _ hΔ DX DZ hDX hDZ eX eZ hX hZ => ?_⟩
  exact h L hL hDX hDZ (flaggedStoch_flagGas hJ hΔ)
    (A := fun σ => univ.filter fun i => σ i = .flagged) (fun σ i hi => (mem_filter.1 hi).2)
    (hidden_of_ne_zero hX) (hidden_of_ne_zero hZ)

/-- `sigmoid (-x) ≤ 1 / (n + 1)` if `n ≤ exp x`. -/
private theorem sigmoid_neg_le {x n : ℝ} (hn : 0 ≤ n) (h : n ≤ Real.exp x) :
    Real.sigmoid (-x) ≤ 1 / (n + 1) := by
  rw [Real.sigmoid_def, neg_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- `n ≤ exp (m / 5)` if `n ^ 5 ≤ 2.718 ^ m`. -/
private theorem le_exp_div_five {n : ℝ} {m : ℕ} (h : n ^ 5 ≤ (2.718 : ℝ) ^ m) :
    n ≤ Real.exp (m / 5) := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (Real.exp_pos _).le (h.trans ?_)
  rw [← Real.exp_natCast_mul, show ((5 : ℕ) : ℝ) * (m / 5) = m * 1 by push_cast; ring,
    Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) m

private theorem flag_rate_le : Real.sigmoid (-4 + (6 : ℕ) * 0.1) ≤ 1 / 30 := by
  have h0 : (29 : ℝ) ^ 5 ≤ (2.718 : ℝ) ^ 17 := by norm_num
  have h := sigmoid_neg_le (by norm_num) (le_exp_div_five h0)
  have e1 : (-4 + (6 : ℕ) * 0.1 : ℝ) = -((17 : ℕ) / 5) := by norm_num
  have e2 : (1 / (29 + 1) : ℝ) = 1 / 30 := by norm_num
  rwa [e1, ← e2]

private theorem hidden_rate_le : Real.sigmoid (-8.8 + (6 : ℕ) * 0.1) ≤ 1 / 3600 := by
  have h0 : (3599 : ℝ) ^ 5 ≤ (2.718 : ℝ) ^ 41 := by norm_num
  have h := sigmoid_neg_le (by norm_num) (le_exp_div_five h0)
  have e1 : (-8.8 + (6 : ℕ) * 0.1 : ℝ) = -((41 : ℕ) / 5) := by norm_num
  have e2 : (1 / (3599 + 1) : ℝ) = 1 / 3600 := by norm_num
  rwa [e1, ← e2]

private theorem ofReal_eq_coe {x : ℝ} {y : ℝ≥0} (h : (y : ℝ) = x) :
    ENNReal.ofReal x = (y : ℝ≥0∞) := by rw [← h, ENNReal.ofReal_coe_nnreal]

private theorem flaggedStoch_example_rates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ i, G.degree i ≤ 6) :
    FlaggedStoch (flagGas G 4 8.8 0.1) (fun i => {σ | σ i = .flagged})
      (fun i => {σ | σ i = .hidden}) ((1 / 30 : ℝ≥0) : ℝ≥0∞) ((1 / 3600 : ℝ≥0) : ℝ≥0∞) := by
  have a1 : ENNReal.ofReal (1 / 30) = ((1 / 30 : ℝ≥0) : ℝ≥0∞) := ofReal_eq_coe (by push_cast; rfl)
  have a2 : ENNReal.ofReal (1 / 3600) = ((1 / 3600 : ℝ≥0) : ℝ≥0∞) :=
    ofReal_eq_coe (by push_cast; rfl)
  have hJ : (0 : ℝ) ≤ 0.1 := by norm_num
  rw [← a1, ← a2]
  exact (flaggedStoch_flagGas hJ hG).mono (ENNReal.ofReal_le_ofReal flag_rate_le)
    (ENNReal.ofReal_le_ofReal hidden_rate_le)

private theorem example_rate_sum :
    3 * (((1 / 30 : ℝ≥0) : ℝ) + 2 * √((1 / 3600 : ℝ≥0) : ℝ)) = 1 / 5 := by
  have hsq : √(((1 / 3600 : ℝ≥0) : ℝ)) = 1 / 60 := by
    rw [show (((1 / 3600 : ℝ≥0) : ℝ)) = (1 / 60) ^ 2 by push_cast; norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]; push_cast; norm_num

/-- The bound for the rates of `flagGas_example` on a torus of any size. -/
theorem flagGas_rates_le (L : ℕ) [NeZero L] (G : SimpleGraph (Edge L)) [DecidableRel G.Adj]
    (hG : ∀ i, G.degree i ≤ 6) {DX DZ : Finset (Edge L) → (Site L → ZMod 2) → Edge L → ZMod 2}
    (hDX : IsFlagDecoder (code L).HZ DX) (hDZ : IsFlagDecoder (code L).HX DZ)
    {eX eZ : (Edge L → ColumnState) → Edge L → ZMod 2}
    (hX : ∀ σ i, σ i = .ok → eX σ i = 0) (hZ : ∀ σ i, σ i = .ok → eZ σ i = 0) :
    flagGas G 4 8.8 0.1 {σ | (code L).LogicalFailure (DX {i | σ i = .flagged})
      (DZ {i | σ i = .flagged}) (eX σ) (eZ σ)} ≤
      ENNReal.ofReal (4 / 3 * (L : ℝ) * ((1 / 5) ^ L / (1 - 1 / 5))) := by
  have h := toric_measure_flaggedFailure_le_div L hDX hDZ (flaggedStoch_example_rates G hG)
    (by rw [example_rate_sum]; norm_num) (A := fun σ => univ.filter fun i => σ i = .flagged)
    (fun σ i hi => (mem_filter.1 hi).2) (hidden_of_ne_zero hX) (hidden_of_ne_zero hZ)
  rwa [example_rate_sum] at h

/-- **A correlated example.** On the `3 × 3` torus let the 18 edges carry the gas with `hF = 4`,
`hH = 8.8` and attraction `J = 0.1` on any graph with degrees at most `6`. The rates are
`sigmoid (-3.4) ≤ 1/30` and `sigmoid (-8.2) ≤ 1/3600`. For all decoders that use the flags the
failure probability is at most `1/25`. -/
theorem flagGas_example (G : SimpleGraph (Edge 3)) [DecidableRel G.Adj]
    (hG : ∀ i, G.degree i ≤ 6) {DX DZ : Finset (Edge 3) → (Site 3 → ZMod 2) → Edge 3 → ZMod 2}
    (hDX : IsFlagDecoder (code 3).HZ DX) (hDZ : IsFlagDecoder (code 3).HX DZ)
    {eX eZ : (Edge 3 → ColumnState) → Edge 3 → ZMod 2}
    (hX : ∀ σ i, σ i = .ok → eX σ i = 0) (hZ : ∀ σ i, σ i = .ok → eZ σ i = 0) :
    flagGas G 4 8.8 0.1 {σ | (code 3).LogicalFailure (DX {i | σ i = .flagged})
      (DZ {i | σ i = .flagged}) (eX σ) (eZ σ)} ≤ ENNReal.ofReal (1 / 25) := by
  exact (flagGas_rates_le 3 G hG hDX hDZ hX hZ).trans_eq (congrArg ENNReal.ofReal (by norm_num))

/-- Two different edges of the `3 × 3` torus are neighbours if they share a vertex. -/
def sharedVertexGraph : SimpleGraph (Edge 3) where
  Adj i j := i ≠ j ∧ ∃ s : Site 3, starMatrix s i ≠ 0 ∧ starMatrix s j ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hs => hs.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel sharedVertexGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ∃ s : Site 3, starMatrix s i ≠ 0 ∧ starMatrix s j ≠ 0))

/-- Every edge has six neighbours, so `flagGas_example` applies to an interacting gas. -/
theorem sharedVertexGraph_degree (i : Edge 3) : sharedVertexGraph.degree i = 6 := by
  revert i
  decide

end ToricCode

end SKEFTHawking.FaultTolerance
