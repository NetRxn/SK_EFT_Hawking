import SKEFTHawking.MarkovSemigroups.Dobrushin.CovarianceBoundMultisite

/-!
# Dobrushin comparison on finite site sets

The two Gibbs laws may have different singleton specifications. At each site the discrepancy
is measured between spin marginals at the same boundary. The reference specification controls
propagation between different boundaries. One coupling minimizes total disagreement across
all sites, so its estimates apply jointly to local observables.
-/

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory MeasureTheory.Measure Topology Filter ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {I S : Type*} [DecidableEq I] [Fintype I] [MeasurableSpace S]

section Compact
variable [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [BorelSpace S]

omit [CompactSpace S] in
/-- The diagonal part of the canonical coupling alone accounts for all the overlap. -/
lemma comparison_diagonal_bound (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((canonicalMaximalCoupling_compact μ ν) {p | p.1 ≠ p.2}).toReal ≤ tvDist μ ν := by
  let P := canonicalMaximalCoupling_compact μ ν
  have hP : IsProbabilityMeasure P := by
    constructor
    calc
      P Set.univ = (P.map Prod.fst) Set.univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
      _ = 1 := by rw [show P.map Prod.fst = μ from canonicalMaximalCoupling_compact_fst μ ν,
        measure_univ]
  have hd : MeasurableSet (Set.diagonal S) := isClosed_diagonal.measurableSet
  have hmass : overlapMeasure μ ν Set.univ ≤ P (Set.diagonal S) := by
    unfold P canonicalMaximalCoupling_compact overlapMeasure
    rw [add_apply, Measure.map_apply measurable_diag hd]
    apply le_add_right
    exact measure_mono (fun x _ ↦ show x = x from rfl)
  have hreal := ENNReal.toReal_mono (measure_ne_top P _) hmass
  rw [overlapMeasure_mass] at hreal
  change (P (Set.diagonal S)ᶜ).toReal ≤ tvDist μ ν
  rw [tvDist_eq_tvNorm, prob_compl_eq_one_sub hd,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

/-- Properness recovers the full singleton kernel from the updated spin. -/
lemma comparison_condDist_map_update
    (γ : GibbsSpec I S) (z : I) (σ : SpinConfig I S) :
    γ.condDist {z} σ = (marginalAtSite (γ.condDist {z} σ) z).map (Function.update σ z) := by
  have h_update_meas : Measurable (Function.update σ z) :=
    Measurable.of_eval (fun i ↦ by
      by_cases h : i = z
      · subst h; simp only [Function.update_self]; exact measurable_id
      · simp only [Function.update_of_ne h]; exact measurable_const)
  unfold marginalAtSite
  rw [Measure.map_map h_update_meas (measurable_pi_apply z)]
  set Agree := {τ : SpinConfig I S | ∀ x, x ∉ ({z} : Finset I) → τ x = σ x}
  have hid : ∀ τ ∈ Agree, Function.update σ z (τ z) = τ := by
    intro τ hτ; ext w
    by_cases hw : w = z
    · subst hw; simp [Function.update]
    · rw [Function.update_of_ne hw]; exact (hτ w (by simp [hw])).symm
  have hAgree_meas : MeasurableSet Agree := by
    change MeasurableSet {τ : SpinConfig I S | ∀ x, x ∉ ({z} : Finset I) → τ x = σ x}
    have : {τ : SpinConfig I S | ∀ x, x ∉ ({z} : Finset I) → τ x = σ x} =
        ⋂ x ∈ ({z} : Finset I)ᶜ, {τ : SpinConfig I S | τ x = σ x} := by
      ext τ; simp [Finset.mem_compl]
    rw [this]
    exact Finset.measurableSet_biInter _ (fun x _ ↦ by
      change MeasurableSet ((fun (τ : SpinConfig I S) ↦ τ x) ⁻¹' {σ x})
      exact (measurable_pi_apply x) (measurableSet_singleton (σ x)))
  have hcompl : γ.condDist {z} σ Agreeᶜ = 0 := by
    rw [measure_compl hAgree_meas (measure_ne_top _ _), γ.proper {z} σ]; simp
  have hmap_eq : (Function.update σ z ∘ (· z)) =ᵐ[γ.condDist {z} σ] id := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    exact ⟨Agree, mem_ae_iff.mpr hcompl, fun τ hτ ↦ hid τ hτ⟩
  rw [Measure.map_congr hmap_eq, Measure.map_id]

/-- Updating one coordinate from two different singleton specifications preserves each
marginal by its own DLR identity and leaves all other disagreement probabilities unchanged. -/
theorem comparison_update
    (γ γ' : GibbsSpec I S) (z : I) (b : SpinConfig I S → ℝ)
    (hb : ∀ η : SpinConfig I S, tvDist (marginalAtSite (γ.condDist {z} η) z)
        (marginalAtSite (γ'.condDist {z} η) z) ≤ b η)
    (μ₁ μ₂ : Measure (SpinConfig I S))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hb_int : Integrable b μ₂) (P : Measure (SpinConfig I S × SpinConfig I S))
    (hP : IsCoupling P μ₁ μ₂)
    (hdlr₁ : ∀ (A : Set (SpinConfig I S)), MeasurableSet A →
      (μ₁ A).toReal = ∫ σ, (γ.condDist {z} σ A).toReal ∂μ₁)
    (hdlr₂ : ∀ (A : Set (SpinConfig I S)), MeasurableSet A →
      (μ₂ A).toReal = ∫ σ, (γ'.condDist {z} σ A).toReal ∂μ₂) :
    ∃ (Q : Measure (SpinConfig I S × SpinConfig I S)),
      IsCoupling Q μ₁ μ₂ ∧
      (∀ w, w ≠ z → Q {p | p.1 w ≠ p.2 w} = P {p | p.1 w ≠ p.2 w}) ∧
      (Q {p | p.1 z ≠ p.2 z}).toReal ≤
        (∫ η, b η ∂μ₂) + ∑ w : I, influenceCoeff γ z w *
          (P {p | p.1 w ≠ p.2 w}).toReal := by
  classical
  have := hP.isProb
  have hcond_meas (γ : GibbsSpec I S) : Measurable (γ.condDist ({z} : Finset I)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hne_top : ∀ σ, γ.condDist {z} σ A ≠ ⊤ := fun σ ↦
      (measure_lt_top (γ.condDist {z} σ) A).ne
    have heq : (fun σ ↦ γ.condDist {z} σ A) =
        (fun σ ↦ ENNReal.ofReal (γ.condDist {z} σ A).toReal) := by
      ext σ; exact (ENNReal.ofReal_toReal (hne_top σ)).symm
    rw [heq]
    exact ENNReal.measurable_ofReal.comp (γ.measurable_condDist {z} A hA)
  let cmc (σ η : SpinConfig I S) : Measure (S × S) :=
    canonicalMaximalCoupling_compact
      (marginalAtSite (γ.condDist {z} σ) z)
      (marginalAtSite (γ'.condDist {z} η) z)
  let ψ (σ η : SpinConfig I S) : S × S → SpinConfig I S × SpinConfig I S :=
    fun ss ↦ (Function.update σ z ss.1, Function.update η z ss.2)
  have hψ_meas : ∀ (σ η : SpinConfig I S), Measurable (ψ σ η) := by
    intro σ η
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.of_eval (fun i ↦ ?_)
      by_cases hi : i = z
      · -- i = z: (Function.update σ z ss.1) z = ss.1
        have heq : (fun ss : S × S ↦ (ψ σ η ss).1 i) = fun ss ↦ ss.1 := by
          ext ⟨s1, s2⟩; dsimp [ψ]; rw [hi, Function.update_self]
        rw [heq]; exact measurable_fst
      · -- i ≠ z: (Function.update σ z ss.1) i = σ i
        have heq : (fun ss : S × S ↦ (ψ σ η ss).1 i) = fun _ ↦ σ i := by
          ext ⟨s1, s2⟩; dsimp [ψ]; rw [Function.update_of_ne hi]
        rw [heq]; exact measurable_const
    · refine Measurable.of_eval (fun i ↦ ?_)
      by_cases hi : i = z
      · have heq : (fun ss : S × S ↦ (ψ σ η ss).2 i) = fun ss ↦ ss.2 := by
          ext ⟨s1, s2⟩; dsimp [ψ]; rw [hi, Function.update_self]
        rw [heq]; exact measurable_snd
      · have heq : (fun ss : S × S ↦ (ψ σ η ss).2 i) = fun _ ↦ η i := by
          ext ⟨s1, s2⟩; dsimp [ψ]; rw [Function.update_of_ne hi]
        rw [heq]; exact measurable_const
  have hcmc_prob : ∀ (σ η : SpinConfig I S), IsProbabilityMeasure (cmc σ η) := by
    intro σ η
    constructor
    have h := canonicalMaximalCoupling_compact_fst
      (marginalAtSite (γ.condDist {z} σ) z) (marginalAtSite (γ'.condDist {z} η) z)
    calc (cmc σ η) Set.univ
        = ((cmc σ η).map Prod.fst) Set.univ := by
          rw [Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
      _ = (marginalAtSite (γ.condDist {z} σ) z) Set.univ := by rw [h]
      _ = 1 := measure_univ
  let f : SpinConfig I S × SpinConfig I S → Measure (SpinConfig I S × SpinConfig I S) :=
    fun p ↦ (cmc p.1 p.2).map (ψ p.1 p.2)
  have hf_meas : Measurable f := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have hf_eq : ∀ p : SpinConfig I S × SpinConfig I S, f p B =
        ∫⁻ ss, Set.indicator B 1 (ψ p.1 p.2 ss) ∂(cmc p.1 p.2) := by
      intro p
      show (cmc p.1 p.2).map (ψ p.1 p.2) B = _
      rw [Measure.map_apply (hψ_meas p.1 p.2) hB,
          ← lintegral_indicator_one (hψ_meas p.1 p.2 hB)]
      congr 1
    simp_rw [hf_eq]
    have hcmc_meas : Measurable (fun p : SpinConfig I S × SpinConfig I S ↦ cmc p.1 p.2) := by
      have h_marg_meas (γ : GibbsSpec I S) :
          Measurable (fun σ : SpinConfig I S ↦ marginalAtSite (γ.condDist {z} σ) z) :=
        (Measure.measurable_map _ (measurable_pi_apply z)).comp (hcond_meas γ)
      exact canonicalMaximalCoupling_compact_measurable
        ((h_marg_meas γ).comp measurable_fst) ((h_marg_meas γ').comp measurable_snd)
    let κ_cmc : Kernel (SpinConfig I S × SpinConfig I S) (S × S) := ⟨fun p ↦ cmc p.1 p.2, hcmc_meas⟩
    have : IsFiniteKernel κ_cmc :=
      ⟨⟨1, ENNReal.one_lt_top, fun p ↦ by
        simp only [κ_cmc, Kernel.coe_mk]
        have := hcmc_prob p.1 p.2; exact le_of_eq measure_univ⟩⟩
    have hΨ_meas : Measurable (fun (pss : (SpinConfig I S × SpinConfig I S) × (S × S)) ↦
        ψ pss.1.1 pss.1.2 pss.2) := by
      refine Measurable.prodMk ?_ ?_
      · -- (p, ss) ↦ update p.1 z ss.1
        refine Measurable.of_eval (fun i ↦ ?_)
        by_cases hi : i = z
        · -- i = z: (update p.1 z ss.1) z = ss.1
          have : (fun pss : (SpinConfig I S × SpinConfig I S) × (S × S) ↦
              (ψ pss.1.1 pss.1.2 pss.2).1 i) =
              fun pss ↦ pss.2.1 := by
            ext ⟨⟨σ, η⟩, ⟨s1, s2⟩⟩; dsimp [ψ]; rw [hi, Function.update_self]
          rw [this]; exact measurable_snd.fst
        · -- i ≠ z: (update p.1 z ss.1) i = p.1 i
          have : (fun pss : (SpinConfig I S × SpinConfig I S) × (S × S) ↦
              (ψ pss.1.1 pss.1.2 pss.2).1 i) =
              fun pss ↦ pss.1.1 i := by
            ext ⟨⟨σ, η⟩, ⟨s1, s2⟩⟩; dsimp [ψ]; rw [Function.update_of_ne hi]
          rw [this]; exact (measurable_pi_apply i).comp measurable_fst.fst
      · -- (p, ss) ↦ update p.2 z ss.2
        refine Measurable.of_eval (fun i ↦ ?_)
        by_cases hi : i = z
        · have : (fun pss : (SpinConfig I S × SpinConfig I S) × (S × S) ↦
              (ψ pss.1.1 pss.1.2 pss.2).2 i) =
              fun pss ↦ pss.2.2 := by
            ext ⟨⟨σ, η⟩, ⟨s1, s2⟩⟩; dsimp [ψ]; rw [hi, Function.update_self]
          rw [this]; exact measurable_snd.snd
        · have : (fun pss : (SpinConfig I S × SpinConfig I S) × (S × S) ↦
              (ψ pss.1.1 pss.1.2 pss.2).2 i) =
              fun pss ↦ pss.1.2 i := by
            ext ⟨⟨σ, η⟩, ⟨s1, s2⟩⟩; dsimp [ψ]; rw [Function.update_of_ne hi]
          rw [this]; exact (measurable_pi_apply i).comp measurable_fst.snd
    have hg_meas : Measurable (fun (pss : (SpinConfig I S × SpinConfig I S) × (S × S)) ↦
        Set.indicator B (1 : SpinConfig I S × SpinConfig I S → ENNReal)
          (ψ pss.1.1 pss.1.2 pss.2)) :=
      (measurable_one.indicator hB).comp hΨ_meas
    exact @Measurable.lintegral_kernel_prod_right _ (S × S) _ _ κ_cmc _
      (fun p ss ↦ Set.indicator B 1 (ψ p.1 p.2 ss)) hg_meas
  have hf_prob : ∀ p : SpinConfig I S × SpinConfig I S, IsProbabilityMeasure (f p) := by
    intro p
    show IsProbabilityMeasure ((cmc p.1 p.2).map (ψ p.1 p.2))
    have := hcmc_prob p.1 p.2
    exact Measure.isProbabilityMeasure_map (hψ_meas p.1 p.2).aemeasurable
  let Q := P.bind f
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    show (P.bind f) Set.univ = 1
    rw [Measure.bind_apply MeasurableSet.univ hf_meas.aemeasurable]
    simp_rw [show ∀ p, f p Set.univ = 1 from fun p ↦ by
      have := hf_prob p; exact measure_univ]
    simp [measure_univ]
  have h_preserve : ∀ w, w ≠ z → Q {p | p.1 w ≠ p.2 w} = P {p | p.1 w ≠ p.2 w} := by
    intro w hw
    show (P.bind f) {p | p.1 w ≠ p.2 w} = P {p | p.1 w ≠ p.2 w}
    rw [Measure.bind_apply (measurableSet_disagreement w) hf_meas.aemeasurable]
    have hf_wne : ∀ p : SpinConfig I S × SpinConfig I S, f p {q | q.1 w ≠ q.2 w} =
        if p.1 w ≠ p.2 w then 1 else 0 := by
      intro p
      show (cmc p.1 p.2).map (ψ p.1 p.2) {q | q.1 w ≠ q.2 w} = _
      rw [Measure.map_apply (hψ_meas p.1 p.2) (measurableSet_disagreement w)]
      have hpre : ψ p.1 p.2 ⁻¹' {q : SpinConfig I S × SpinConfig I S | q.1 w ≠ q.2 w} =
          if p.1 w ≠ p.2 w then Set.univ else ∅ := by
        ext ⟨s1, s2⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        dsimp [ψ]
        rw [Function.update_of_ne hw, Function.update_of_ne hw]
        split_ifs with h <;> simp [h]
      rw [hpre]
      split_ifs
      · have := hcmc_prob p.1 p.2; exact measure_univ
      · exact measure_empty
    simp_rw [hf_wne]
    rw [show (fun p : SpinConfig I S × SpinConfig I S ↦
          if p.1 w ≠ p.2 w then (1 : ENNReal) else 0) =
        Set.indicator {p | p.1 w ≠ p.2 w} 1 from by
      ext p; simp [Set.indicator_apply, Set.mem_ofPred_eq]]
    exact lintegral_indicator_one (measurableSet_disagreement w)
  -- Integrate the same-boundary error and the reference influence separately.
  have h_contract : (Q {p | p.1 z ≠ p.2 z}).toReal ≤
      (∫ η, b η ∂μ₂) +
        ∑ w : I, influenceCoeff γ z w * (P {p | p.1 w ≠ p.2 w}).toReal := by
    have hQ_zne : Q {p | p.1 z ≠ p.2 z} =
        ∫⁻ p, f p {q | q.1 z ≠ q.2 z} ∂P := by
      show (P.bind f) _ = _
      exact Measure.bind_apply (measurableSet_disagreement z) hf_meas.aemeasurable
    have hf_zne : ∀ p : SpinConfig I S × SpinConfig I S, f p {q | q.1 z ≠ q.2 z} =
        cmc p.1 p.2 {ss | ss.1 ≠ ss.2} := by
      intro p
      show (cmc p.1 p.2).map (ψ p.1 p.2) {q | q.1 z ≠ q.2 z} = _
      rw [Measure.map_apply (hψ_meas p.1 p.2) (measurableSet_disagreement z)]
      congr 1; ext ⟨s1, s2⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq]
      dsimp [ψ]
      simp [Function.update_self]
    let D (w : I) := {p : SpinConfig I S × SpinConfig I S | p.1 w ≠ p.2 w}
    let E (w : I) := (D w).indicator (fun _ ↦ influenceCoeff γ z w)
    have hi (w : I) : Integrable (E w) P :=
      (integrable_const _).indicator (measurableSet_disagreement w)
    have hmeas : Measurable (fun p ↦ f p {q | q.1 z ≠ q.2 z}) :=
      (Measure.measurable_coe (measurableSet_disagreement z)).comp hf_meas
    have hint : Integrable (fun p ↦ (f p (D z)).toReal) P := by
      refine Integrable.of_bound hmeas.ennreal_toReal.aestronglyMeasurable 1 ?_
      exact Eventually.of_forall fun p ↦ by
        have := hf_prob p
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by
          rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hsum := integrable_finsetSum Finset.univ (fun w _ ↦ hi w)
    have hb_map : Integrable b (P.map Prod.snd) := hP.snd_marginal.symm ▸ hb_int
    have hb_pull : Integrable (fun p ↦ b p.2) P :=
      hb_map.comp_measurable measurable_snd
    have hb_eq : (∫ p, b p.2 ∂P) = ∫ η, b η ∂μ₂ := by
      rw [← integral_map measurable_snd.aemeasurable hb_map.aestronglyMeasurable, hP.snd_marginal]
    rw [hQ_zne, ← integral_toReal hmeas.aemeasurable
      (Eventually.of_forall fun p ↦ by have := hf_prob p; exact measure_lt_top _ _)]
    calc
      _ ≤ ∫ p, b p.2 + ∑ w : I, E w p ∂P := by
        apply integral_mono hint (hb_pull.add hsum)
        intro p
        change (f p {q | q.1 z ≠ q.2 z}).toReal ≤ b p.2 + ∑ w : I, E w p
        rw [hf_zne]
        refine (comparison_diagonal_bound _ _).trans ?_
        have htv := tvNorm_triangle
          (marginalAtSite (γ.condDist {z} p.1) z)
          (marginalAtSite (γ.condDist {z} p.2) z)
          (marginalAtSite (γ'.condDist {z} p.2) z)
        simp only [← tvDist_eq_tvNorm] at htv
        refine htv.trans ?_
        rw [add_comm (b p.2)]
        refine add_le_add ((tvDist_marginal_le_influenceCoeff_sum γ z p.1 p.2).trans ?_) (hb _)
        apply Finset.sum_le_sum
        intro w _
        by_cases h : p.1 w = p.2 w <;> simp [E, D, h]
      _ = _ := by
        rw [integral_add hb_pull hsum, hb_eq,
          integral_finsetSum _ (fun w _ ↦ hi w)]
        congr 1
        apply Finset.sum_congr rfl
        intro w _
        unfold E D
        rw [integral_indicator (measurableSet_disagreement w),
          setIntegral_const, smul_eq_mul, mul_comm]
        rfl
  -- Convert each DLR equation using the measurability of its own specification.
  have dlr_toReal_to_enn (γ : GibbsSpec I S) (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ]
      (hdlr_tr : ∀ (A : Set (SpinConfig I S)), MeasurableSet A →
        (μ A).toReal = ∫ σ, (γ.condDist {z} σ A).toReal ∂μ) :
      ∀ (A : Set (SpinConfig I S)), MeasurableSet A →
        ∫⁻ σ, (γ.condDist {z} σ) A ∂μ = μ A := by
    intro A hA
    have h_ae_lt : ∀ᵐ σ ∂μ, (γ.condDist {z} σ) A < ⊤ :=
      Filter.Eventually.of_forall (fun σ ↦ measure_lt_top _ A)
    have h_meas : AEMeasurable (fun σ ↦ (γ.condDist {z} σ) A) μ :=
      ((Measure.measurable_coe hA).comp (hcond_meas γ)).aemeasurable
    have h_lint_real : (∫⁻ σ, (γ.condDist {z} σ) A ∂μ).toReal =
        ∫ σ, (γ.condDist {z} σ A).toReal ∂μ :=
      (integral_toReal h_meas h_ae_lt).symm
    have h_eq_real : (μ A).toReal = (∫⁻ σ, (γ.condDist {z} σ) A ∂μ).toReal := by
      rw [hdlr_tr A hA, h_lint_real]
    have h_lint_ne_top : ∫⁻ σ, (γ.condDist {z} σ) A ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top μ Set.univ) (by
        calc ∫⁻ σ, (γ.condDist {z} σ) A ∂μ
            ≤ ∫⁻ σ, 1 ∂μ := lintegral_mono (fun σ ↦ by
              calc (γ.condDist {z} σ) A ≤ (γ.condDist {z} σ) Set.univ :=
                    measure_mono (Set.subset_univ _)
                _ = 1 := measure_univ)
          _ = μ Set.univ := lintegral_one)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) h_lint_ne_top).mp
      h_eq_real).symm
  have hdlr_enn₁ := dlr_toReal_to_enn γ μ₁ hdlr₁
  have hdlr_enn₂ := dlr_toReal_to_enn γ' μ₂ hdlr₂
  have hf_fst : ∀ p : SpinConfig I S × SpinConfig I S, (f p).map Prod.fst = γ.condDist {z} p.1 := by
    intro p
    show ((cmc p.1 p.2).map (ψ p.1 p.2)).map Prod.fst = γ.condDist {z} p.1
    rw [Measure.map_map measurable_fst (hψ_meas p.1 p.2)]
    have hcomp : Prod.fst ∘ ψ p.1 p.2 = (Function.update p.1 z) ∘ Prod.fst := by
      ext ⟨s1, s2⟩; rfl
    rw [hcomp, ← Measure.map_map
      (Measurable.of_eval (fun i ↦ by
        by_cases h : i = z
        · subst h; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne h]; exact measurable_const))
      measurable_fst]
    rw [canonicalMaximalCoupling_compact_fst]
    exact (comparison_condDist_map_update γ z p.1).symm
  have hf_snd : ∀ p : SpinConfig I S × SpinConfig I S,
      (f p).map Prod.snd = γ'.condDist {z} p.2 := by
    intro p
    show ((cmc p.1 p.2).map (ψ p.1 p.2)).map Prod.snd = γ'.condDist {z} p.2
    rw [Measure.map_map measurable_snd (hψ_meas p.1 p.2)]
    have hcomp : Prod.snd ∘ ψ p.1 p.2 = (Function.update p.2 z) ∘ Prod.snd := by
      ext ⟨s1, s2⟩; rfl
    rw [hcomp, ← Measure.map_map
      (Measurable.of_eval (fun i ↦ by
        by_cases h : i = z
        · subst h; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne h]; exact measurable_const))
      measurable_snd]
    rw [canonicalMaximalCoupling_compact_snd]
    exact (comparison_condDist_map_update γ' z p.2).symm
  have hbind_fst : ∀ (A : Set (SpinConfig I S)), MeasurableSet A →
      (P.bind f).map Prod.fst A = ∫⁻ p, (γ.condDist {z} p.1) A ∂P := by
    intro A hA
    rw [Measure.map_apply measurable_fst hA,
        Measure.bind_apply (measurable_fst hA) hf_meas.aemeasurable]
    exact lintegral_congr (fun p ↦ by
      rw [show f p (Prod.fst ⁻¹' A) = (f p).map Prod.fst A from
        (Measure.map_apply measurable_fst hA).symm, hf_fst])
  have hbind_snd : ∀ (A : Set (SpinConfig I S)), MeasurableSet A →
      (P.bind f).map Prod.snd A = ∫⁻ p, (γ'.condDist {z} p.2) A ∂P := by
    intro A hA
    rw [Measure.map_apply measurable_snd hA,
        Measure.bind_apply (measurable_snd hA) hf_meas.aemeasurable]
    exact lintegral_congr (fun p ↦ by
      rw [show f p (Prod.snd ⁻¹' A) = (f p).map Prod.snd A from
        (Measure.map_apply measurable_snd hA).symm, hf_snd])
  have hlint_fst : ∀ (A : Set (SpinConfig I S)), MeasurableSet A →
      ∫⁻ p, (γ.condDist {z} p.1) A ∂P = μ₁ A := by
    intro A hA
    have hcov : ∫⁻ p, (γ.condDist {z} p.1) A ∂P =
        ∫⁻ σ, (γ.condDist {z} σ) A ∂(P.map Prod.fst) :=
      (lintegral_map ((Measure.measurable_coe hA).comp (hcond_meas γ)) measurable_fst).symm
    rw [hcov, hP.fst_marginal, hdlr_enn₁ A hA]
  have hlint_snd : ∀ (A : Set (SpinConfig I S)), MeasurableSet A →
      ∫⁻ p, (γ'.condDist {z} p.2) A ∂P = μ₂ A := by
    intro A hA
    have hcov : ∫⁻ p, (γ'.condDist {z} p.2) A ∂P =
        ∫⁻ σ, (γ'.condDist {z} σ) A ∂(P.map Prod.snd) :=
      (lintegral_map ((Measure.measurable_coe hA).comp (hcond_meas γ')) measurable_snd).symm
    rw [hcov, hP.snd_marginal, hdlr_enn₂ A hA]
  have hQ_coup : IsCoupling Q μ₁ μ₂ := by
    refine IsCoupling.mk (isProb := hQ_prob) (fst_marginal := ?_) (snd_marginal := ?_)
    · ext A hA; rw [hbind_fst A hA, hlint_fst A hA]
    · ext A hA; rw [hbind_snd A hA, hlint_snd A hA]
  exact ⟨Q, hQ_coup, h_preserve, h_contract⟩

/-- A single coupling satisfies the comparison inequality at every site, before any
assumption on the size of the reference influence matrix. -/
theorem comparison_coupling_integral
    (γ γ' : GibbsSpec I S) (b : I → SpinConfig I S → ℝ)
    (hb : ∀ z (η : SpinConfig I S), tvDist (marginalAtSite (γ.condDist {z} η) z)
        (marginalAtSite (γ'.condDist {z} η) z) ≤ b z η)
    (μ₁ μ₂ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hb_int : ∀ z, Integrable (b z) μ₂)
    (hμ₁ : ∀ z (A : Set (SpinConfig I S)), MeasurableSet A →
      (μ₁ A).toReal = ∫ σ, (γ.condDist {z} σ A).toReal ∂μ₁)
    (hμ₂ : ∀ z (A : Set (SpinConfig I S)), MeasurableSet A →
      (μ₂ A).toReal = ∫ σ, (γ'.condDist {z} σ A).toReal ∂μ₂) :
    ∃ P : Measure (SpinConfig I S × SpinConfig I S), IsCoupling P μ₁ μ₂ ∧ ∀ z,
      (P {p | p.1 z ≠ p.2 z}).toReal ≤
        (∫ η, b z η ∂μ₂) + ∑ w : I, influenceCoeff γ z w * (P {p | p.1 w ≠ p.2 w}).toReal := by
  obtain ⟨ν_min, hν_min_mem, hν_min_opt⟩ := exists_min_disagreement_coupling μ₁ μ₂
  set P := (ν_min : Measure (SpinConfig I S × SpinConfig I S)) with hP_def
  have hP_prob : IsProbabilityMeasure P := ν_min.prop
  have hP_coup : IsCoupling P μ₁ μ₂ :=
    { isProb := hP_prob, fst_marginal := hν_min_mem.1, snd_marginal := hν_min_mem.2 }
  refine ⟨P, hP_coup, fun z ↦ ?_⟩
  obtain ⟨Q_z, hQ_z_coup, hQ_z_preserve, hQ_z_contract⟩ :=
    comparison_update γ γ' z (b z) (hb z) μ₁ μ₂ (hb_int z) P hP_coup (hμ₁ z) (hμ₂ z)
  let ν_Qz : ProbabilityMeasure (SpinConfig I S × SpinConfig I S) := ⟨Q_z, hQ_z_coup.isProb⟩
  have hν_Qz_mem : ν_Qz ∈ CouplingSet μ₁ μ₂ :=
    ⟨hQ_z_coup.fst_marginal, hQ_z_coup.snd_marginal⟩
  have hD_le : totalDisagreement ν_min ≤ totalDisagreement ν_Qz := hν_min_opt ν_Qz hν_Qz_mem
  have h_nondecrease : (P {p | p.1 z ≠ p.2 z}).toReal ≤
      (Q_z {p | p.1 z ≠ p.2 z}).toReal := by
    unfold totalDisagreement at hD_le
    have hP_sum : ∑ w : I,
        ((ν_min : Measure (SpinConfig I S × SpinConfig I S)) {p | p.1 w ≠ p.2 w}).toReal =
        (P {p | p.1 z ≠ p.2 z}).toReal +
          ∑ w ∈ Finset.univ.erase z, (P {p | p.1 w ≠ p.2 w}).toReal := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have hQz_coe : ∀ A, (ν_Qz : Measure (SpinConfig I S × SpinConfig I S)) A = Q_z A := fun _ ↦ rfl
    have hQ_sum : ∑ w : I,
        ((ν_Qz : Measure (SpinConfig I S × SpinConfig I S)) {p | p.1 w ≠ p.2 w}).toReal =
        (Q_z {p | p.1 z ≠ p.2 z}).toReal +
          ∑ w ∈ Finset.univ.erase z, (Q_z {p | p.1 w ≠ p.2 w}).toReal := by
      simp_rw [hQz_coe]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have hrest_eq : ∑ w ∈ Finset.univ.erase z, (Q_z {p | p.1 w ≠ p.2 w}).toReal =
        ∑ w ∈ Finset.univ.erase z, (P {p | p.1 w ≠ p.2 w}).toReal := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [hQ_z_preserve w (Finset.ne_of_mem_erase hw)]
    rw [hP_sum, hQ_sum, hrest_eq] at hD_le
    linarith
  exact le_trans h_nondecrease hQ_z_contract

/-- The simultaneous comparison recurrence for a boundary-independent error at each site. -/
theorem comparison_coupling
    (γ γ' : GibbsSpec I S) (b : I → ℝ)
    (hb : ∀ z (η : SpinConfig I S), tvDist (marginalAtSite (γ.condDist {z} η) z)
        (marginalAtSite (γ'.condDist {z} η) z) ≤ b z)
    (μ₁ μ₂ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∀ z (A : Set (SpinConfig I S)), MeasurableSet A →
      (μ₁ A).toReal = ∫ σ, (γ.condDist {z} σ A).toReal ∂μ₁)
    (hμ₂ : ∀ z (A : Set (SpinConfig I S)), MeasurableSet A →
      (μ₂ A).toReal = ∫ σ, (γ'.condDist {z} σ A).toReal ∂μ₂) :
    ∃ P : Measure (SpinConfig I S × SpinConfig I S), IsCoupling P μ₁ μ₂ ∧ ∀ z,
      (P {p | p.1 z ≠ p.2 z}).toReal ≤
        b z + ∑ w : I, influenceCoeff γ z w * (P {p | p.1 w ≠ p.2 w}).toReal := by
  simpa only [integral_const, probReal_univ, one_smul] using
    comparison_coupling_integral γ γ' (fun z _ ↦ b z) hb μ₁ μ₂
      (fun _ ↦ integrable_const _) hμ₁ hμ₂

end Compact

/-! ## Finite source iteration and its residual -/

/-- Apply the right-recursive power to a vector by summing over the last step first. -/
lemma comparison_power_step (γ : GibbsSpec I S) (n : ℕ) (y : I) (v : I → ℝ) :
    ∑ x, iterateInfluence γ (n + 1) y x * v x =
      ∑ z, iterateInfluence γ n y z * ∑ w, influenceCoeff γ z w * v w := by
  simp only [iterateInfluence, tsum_fintype, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- After `N` steps the residual still carries the actual input vector. -/
theorem comparison_finite_iteration (γ : GibbsSpec I S) (b δ : I → ℝ)
    (hδ : ∀ z, δ z ≤ b z + ∑ w, influenceCoeff γ z w * δ w) (N : ℕ) (y : I) :
    δ y ≤ (∑ n ∈ Finset.range N, ∑ x, iterateInfluence γ n y x * b x) +
      ∑ x, iterateInfluence γ N y x * δ x := by
  induction N with
  | zero => simp [iterateInfluence_zero, ite_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, comparison_power_step, ← Finset.sum_add_distrib]
    refine ih.trans (add_le_add le_rfl (Finset.sum_le_sum ?_))
    intro x _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hδ x) (iterateInfluence_nonneg γ n y x)

section Rows

variable (γ : GibbsSpec I S) (α : ℝ) (hα : 0 ≤ α)
  (hrow : ∀ z, ∑ w, influenceCoeff γ z w ≤ α)

include hα hrow

/-- The row estimate needs neither a column bound nor strict contraction. -/
lemma comparison_power_row (n : ℕ) (y : I) :
    ∑ x, iterateInfluence γ n y x ≤ α ^ n := by
  induction n with
  | zero => simp [iterateInfluence_zero]
  | succ n ih =>
    have step := comparison_power_step γ n y (fun _ ↦ 1)
    simp only [mul_one] at step
    rw [step, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hα)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ ↦
      mul_le_mul_of_nonneg_left (hrow z) (iterateInfluence_nonneg γ n y z)

/-- The remaining error after `N` iterations is at most `α ^ N` for disagreement probabilities. -/
theorem comparison_residual (b δ : I → ℝ)
    (hδ : ∀ z, δ z ≤ b z + ∑ w, influenceCoeff γ z w * δ w)
    (hδ₁ : ∀ z, δ z ≤ 1) (N : ℕ) (y : I) :
    δ y ≤ (∑ n ∈ Finset.range N, ∑ x, iterateInfluence γ n y x * b x) + α ^ N := by
  refine (comparison_finite_iteration γ b δ hδ N y).trans (add_le_add le_rfl ?_)
  refine le_trans (Finset.sum_le_sum ?_) (comparison_power_row γ α hα hrow N y)
  intro x _
  exact mul_le_of_le_one_right (iterateInfluence_nonneg γ N y x) (hδ₁ x)

variable (hα₁ : α < 1)

include hα₁

/-- Geometric domination makes the resolvent well-defined under row contraction. -/
lemma comparison_coefficient_summable (y x : I) :
    Summable (fun n ↦ iterateInfluence γ n y x) := by
  refine Summable.of_nonneg_of_le (fun n ↦ iterateInfluence_nonneg γ n y x) ?_
    (summable_geometric_of_lt_one hα hα₁)
  intro n
  exact (Finset.single_le_sum (f := iterateInfluence γ n y)
    (fun z _ ↦ iterateInfluence_nonneg γ n y z) (Finset.mem_univ x)).trans
      (comparison_power_row γ α hα hrow n y)

/-- The finite-site Neumann series acts on an arbitrary real source. -/
lemma comparison_partial_tendsto (b : I → ℝ) (y : I) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ∑ x, iterateInfluence γ n y x * b x)
      atTop (𝓝 (∑ x, neumannSeriesCoeff γ y x * b x)) := by
  simp_rw [Finset.sum_comm (s := Finset.range _)]
  apply tendsto_finsetSum
  intro x _
  simp_rw [← Finset.sum_mul]
  exact (comparison_coefficient_summable γ α hα hrow hα₁ y x).hasSum.tendsto_sum_nat.mul_const _

/-- Solve a one-sided affine comparison inequality by summing the reference powers. -/
theorem comparison_neumann (b δ : I → ℝ)
    (hδ : ∀ z, δ z ≤ b z + ∑ w, influenceCoeff γ z w * δ w)
    (hδ₁ : ∀ z, δ z ≤ 1) (y : I) :
    δ y ≤ ∑ x, neumannSeriesCoeff γ y x * b x := by
  have ht := (comparison_partial_tendsto γ α hα hrow hα₁ b y).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα hα₁)
  rw [add_zero] at ht
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    (fun N ↦ comparison_residual γ α hα hrow b δ hδ hδ₁ N y)

/-- A uniform envelope gives a bound with no factor from the number of sites. -/
theorem comparison_uniform_bound (b : I → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, b x ≤ B) (y : I) :
    ∑ x, neumannSeriesCoeff γ y x * b x ≤ B / (1 - α) := by
  apply le_of_tendsto_of_tendsto' (comparison_partial_tendsto γ α hα hrow hα₁ b y)
    tendsto_const_nhds
  intro N
  calc
    _ ≤ ∑ n ∈ Finset.range N, α ^ n * B := by
      apply Finset.sum_le_sum
      intro n _
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (comparison_power_row γ α hα hrow n y) hB)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (hb x) (iterateInfluence_nonneg γ n y x)
    _ ≤ (∑' n : ℕ, α ^ n) * B := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((summable_geometric_of_lt_one hα hα₁).sum_le_tsum _ (fun n _ ↦ pow_nonneg hα n)) hB
    _ = B / (1 - α) := by rw [tsum_geometric_of_lt_one hα hα₁, div_eq_mul_inv, mul_comm]

end Rows

/-! ## Comparison for two Gibbs laws -/

section Gibbs
variable [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [BorelSpace S] (γ γ' : GibbsSpec I S) (α : ℝ) (hα : 0 ≤ α) (hα₁ : α < 1)
  (hrow : ∀ z, ∑ w, influenceCoeff γ z w ≤ α)
  (μ ν : Measure (SpinConfig I S)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hμ : IsGibbsMeasure γ μ) (hν : IsGibbsMeasure γ' ν)

include hα hα₁ hrow hμ hν

/-- One coupling controls all disagreements by the reference resolvent. The source at
each site is the mean of the mismatch envelope under the perturbed law. -/
theorem dobrushin_comparison_coupling_integral (e : I → SpinConfig I S → ℝ)
    (he : ∀ z (η : SpinConfig I S), tvDist (marginalAtSite (γ.condDist {z} η) z)
        (marginalAtSite (γ'.condDist {z} η) z) ≤ e z η)
    (hi : ∀ z, Integrable (e z) ν) :
    ∃ P : Measure (SpinConfig I S × SpinConfig I S), IsCoupling P μ ν ∧ ∀ y,
      (P {p | p.1 y ≠ p.2 y}).toReal ≤
        ∑ x, neumannSeriesCoeff γ y x * ∫ η, e x η ∂ν := by
  obtain ⟨P, hP, hδ⟩ := comparison_coupling_integral γ γ' e he μ ν hi
    (fun z ↦ hμ.dlr {z}) (fun z ↦ hν.dlr {z})
  have := hP.isProb
  refine ⟨P, hP, comparison_neumann γ α hα hrow hα₁ (fun x ↦ ∫ η, e x η ∂ν)
    (fun y ↦ (P {p | p.1 y ≠ p.2 y}).toReal) hδ ?_⟩
  intro z
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by
    rw [ENNReal.ofReal_one]; exact prob_le_one)

variable (b : I → ℝ)
  (hb : ∀ z (η : SpinConfig I S), tvDist (marginalAtSite (γ.condDist {z} η) z)
    (marginalAtSite (γ'.condDist {z} η) z) ≤ b z)

include hb

/-- Simultaneous site estimates for a fixed deterministic source vector. -/
theorem dobrushin_comparison_coupling :
    ∃ P : Measure (SpinConfig I S × SpinConfig I S), IsCoupling P μ ν ∧ ∀ y,
      (P {p | p.1 y ≠ p.2 y}).toReal ≤ ∑ x, neumannSeriesCoeff γ y x * b x := by
  simpa only [integral_const, probReal_univ, one_smul] using
    dobrushin_comparison_coupling_integral γ γ' α hα hα₁ hrow μ ν hμ hν
      (fun z _ ↦ b z) hb (fun _ ↦ integrable_const _)

/-- Dobrushin comparison of singleton marginals. Only the reference rows must contract. -/
theorem dobrushin_comparison (y : I) :
    marginalTvDist μ ν y ≤ ∑ x, neumannSeriesCoeff γ y x * b x := by
  obtain ⟨P, hP, hδ⟩ := dobrushin_comparison_coupling γ γ' α hα hα₁ hrow μ ν hμ hν b hb
  exact (marginalTvDist_le_coupling_site_nocount μ ν P hP y).trans (hδ y)

/-- Uniform comparison of singleton marginals, independent of the number of sites. -/
theorem dobrushin_comparison_uniform (B : ℝ) (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B) (y : I) :
    marginalTvDist μ ν y ≤ B / (1 - α) :=
  (dobrushin_comparison γ γ' α hα hα₁ hrow μ ν hμ hν b hb y).trans
    (comparison_uniform_bound γ α hα hrow hα₁ b B hB hbB y)

variable (g : SpinConfig I S → ℝ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hgM : ∀ σ, |g σ| ≤ M)
  (N : Finset I) (hlocal : ∀ σ τ : SpinConfig I S, (∀ w ∈ N, σ w = τ w) → g σ = g τ)

include hg hM hgM hlocal

/-- The common coupling controls an observable with finite support, including overlapping
supports of the observable and the perturbation. -/
theorem dobrushin_comparison_local :
    |∫ σ, g σ ∂μ - ∫ σ, g σ ∂ν| ≤
      2 * M * ∑ y ∈ N, ∑ x, neumannSeriesCoeff γ y x * b x := by
  obtain ⟨P, hP, hδ⟩ := dobrushin_comparison_coupling γ γ' α hα hα₁ hrow μ ν hμ hν b hb
  have hi (ρ : Measure (SpinConfig I S)) [IsProbabilityMeasure ρ] : Integrable g ρ :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (Eventually.of_forall fun σ ↦ by simpa only [Real.norm_eq_abs] using hgM σ)
  refine (CovarianceBoundMultisite.local_integral_sub_le_coupling_Ng
    μ ν P hP g hg M hM hgM (hi μ) (hi ν) N hlocal).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hδ y) (by positivity)

/-- Uniform local comparison scales with the support size. -/
theorem dobrushin_comparison_local_uniform (B : ℝ) (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B) :
    |∫ σ, g σ ∂μ - ∫ σ, g σ ∂ν| ≤ 2 * M * N.card * B / (1 - α) := by
  refine (dobrushin_comparison_local γ γ' α hα hα₁ hrow μ ν hμ hν b hb
    g hg M hM hgM N hlocal).trans ?_
  calc
    _ ≤ 2 * M * ∑ _y ∈ N, B / (1 - α) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
      exact fun y _ ↦ comparison_uniform_bound γ α hα hrow hα₁ b B hB hbB y
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Gibbs

end

end SKEFTHawking.MarkovSemigroups
