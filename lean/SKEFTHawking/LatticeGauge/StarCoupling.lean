import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Random star masks for finite Gibbs tilts

A separate transformation for each mask fixes the exterior and preserves the active
summands. Weighting the conditional law by the probability of that mask produces
an invariant subprobability, even for conditioning on a continuous exterior.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SKEFTHawking.LatticeGauge.CoarseWilson.StarCoupling

variable {Z : Type*} [mZ : MeasurableSpace Z]

private lemma weighted_rect {X : Type*} [MeasurableSpace X]
    {μ : Measure Z} {ν : Measure X} [IsFiniteMeasure ν]
    {κ : Kernel X Z} [IsMarkovKernel κ] {g : Z → X} (hg : Measurable g)
    (h : ν ⊗ₘ κ = μ.map (fun z ↦ (g z, z)))
    {w : Z → ℝ≥0∞} (hw : Measurable w) (hw1 : ∀ z, w z ≤ 1)
    {s : Set X} {t : Set Z} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (ν ⊗ₘ κ.withDensity (fun _ ↦ w)) (s ×ˢ t) = (μ.withDensity w) (g ⁻¹' s ∩ t) := by
  have : IsFiniteKernel (κ.withDensity (fun _ ↦ w)) :=
    Kernel.isFiniteKernel_withDensity_of_bounded κ ENNReal.one_ne_top (fun _ ↦ hw1)
  have hm : Measurable (Function.uncurry (fun _ : X ↦ w)) := hw.comp measurable_snd
  rw [Measure.compProd_withDensity hm, h, withDensity_apply _ (hs.prod ht),
    setLIntegral_map (f := fun a : X × Z ↦ w a.2) (g := fun z ↦ (g z, z))
      (hs.prod ht) hm (hg.prodMk measurable_id),
    withDensity_apply _ ((hs.preimage hg).inter ht)]
  rfl

/-- Transfer weighted invariance to almost every pinned law, simultaneously
for all measurable test sets. -/
theorem pin [StandardBorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (ext : {m : MeasurableSpace Z // m ≤ mZ})
    {w : Z → ℝ≥0∞} (hw : Measurable w) (hw1 : ∀ z, w z ≤ 1)
    {T : Z → Z} (hT : MeasurePreserving T (μ.withDensity w) (μ.withDensity w))
    (fixes : ∀ s, MeasurableSet[ext.val] s → T ⁻¹' s = s) :
    ∀ᵐ z ∂μ, MeasurePreserving T ((condExpKernel μ ext.val z).withDensity w)
      ((condExpKernel μ ext.val z).withDensity w) := by
  let K := (condExpKernel μ ext.val).withDensity (fun _ ↦ w)
  have : IsFiniteKernel K :=
    Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top (fun _ ↦ hw1)
  have he : K.map T =ᵐ[μ.trim ext.property] K := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [Measure.compProd_map hT.measurable]
    apply Measure.ext_prod
    intro s t hs ht
    have hr := @weighted_rect Z mZ Z ext.val μ (μ.trim ext.property)
      _ (condExpKernel μ ext.val) _ id (measurable_id'' ext.property)
      (compProd_trim_condExpKernel (μ := μ) ext.property)
      w hw hw1 s
    rw [Measure.map_apply ((@measurable_id Z ext.val).prodMap hT.measurable) (hs.prod ht)]
    change (μ.trim ext.property ⊗ₘ K) (s ×ˢ (T ⁻¹' t)) = _
    rw [hr hs (ht.preimage hT.measurable), hr hs ht]
    change μ.withDensity w (s ∩ T ⁻¹' t) = μ.withDensity w (s ∩ t)
    rw [← hT.measure_preimage ((ext.property s hs).inter ht).nullMeasurableSet, Set.preimage_inter,
      fixes s hs]
  filter_upwards [ae_eq_of_ae_eq_trim he] with z hz
  refine ⟨hT.measurable, ?_⟩
  have hw' : @Measurable (Z × Z) ℝ≥0∞ (ext.val.prod mZ) _ (Function.uncurry (fun _ : Z ↦ w)) :=
    hw.comp measurable_snd
  simpa only [K, Kernel.map_apply _ hT.measurable, Kernel.withDensity_apply _ hw'] using hz

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Log weights for individual stars. The common lower bound also covers
zero summands. -/
structure Stars (I Z : Type*) [MeasurableSpace Z] where
  B : ℝ
  nonneg : 0 ≤ B
  V : I → Z → ℝ
  measurable : ∀ i, Measurable (V i)
  lower : ∀ i z, -B ≤ V i z
  upper : ∀ i z, V i z ≤ 0

namespace Stars

variable (D : Stars I Z)

/-- Conditional activation rate bound, uniform in the configuration. -/
def rate : ℝ := 1 - Real.exp (-D.B)

omit [Fintype I] [DecidableEq I] in
theorem rate_nonneg : 0 ≤ D.rate :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr D.nonneg))

private def coin (i : I) (b : Bool) (z : Z) : ℝ≥0∞ :=
  let q := Real.exp (-D.B - D.V i z)
  ENNReal.ofReal (if b then 1 - q else q)

/-- Mask mass at fixed field. -/
def weight (a : I → Bool) (z : Z) : ℝ≥0∞ := ∏ i, D.coin i (a i) z

omit [DecidableEq I] in
theorem measurable_weight (a : I → Bool) : Measurable (D.weight a) := by
  unfold weight
  apply Finset.measurable_prod
  intro i _
  have := D.measurable i
  unfold coin
  cases a i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

omit [Fintype I] [DecidableEq I] in
private lemma coin_sum (i : I) (z : Z) : ∑ b, D.coin i b z = 1 := by
  have h : Real.exp (-D.B - D.V i z) ≤ 1 :=
    Real.exp_le_one_iff.mpr (sub_nonpos.mpr (D.lower i z))
  simp only [Fintype.sum_bool, coin, Bool.false_eq_true, ↓reduceIte]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h) (Real.exp_pos _).le, sub_add_cancel,
    ENNReal.ofReal_one]

theorem total (z : Z) : ∑ a, D.weight a z = 1 := by
  simpa only [weight, coin_sum, Finset.prod_const_one] using
    (Fintype.prod_sum (fun i b ↦ D.coin i b z)).symm

theorem weight_le (a : I → Bool) (z : Z) : D.weight a z ≤ 1 :=
  (Finset.single_le_sum (f := fun a ↦ D.weight a z) (fun _ _ ↦ zero_le) (Finset.mem_univ a)).trans
    (D.total z).le

private lemma hits (s : Finset I) (z : Z) :
    (∑ a : I → Bool, if ∀ i ∈ s, a i = true then D.weight a z else 0) =
      ∏ i ∈ s, D.coin i true z := by
  let f := fun i (b : Bool) ↦ if i ∈ s ∧ b = false then 0 else D.coin i b z
  calc
    _ = ∑ a : I → Bool, ∏ i, f i (a i) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with h
      · apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ s
        · simp [f, hi, h i hi]
        · simp [f, hi]
      · push Not at h
        obtain ⟨i, hi, ha⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi, ha])).symm
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [← Finset.prod_subset (Finset.subset_univ s) (f := fun i ↦ ∑ b, f i b)
        (fun i _ hi ↦ by simpa only [f, hi, false_and, ↓reduceIte] using D.coin_sum i z)]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [f, hi]

/-- Joint law on a field and its activation mask. -/
def law (ν : Measure Z) : Measure (Z × (I → Bool)) :=
  Measure.sum fun a ↦ (ν.withDensity (D.weight a)).map (fun z ↦ (z, a))

variable (ν : Measure Z)

private lemma sum_parts :
    (Measure.sum fun a ↦ ν.withDensity (D.weight a)) = ν := by
  have h : (∑' a, D.weight a) = 1 := by
    ext z
    rw [tsum_fintype, Finset.sum_apply]
    exact D.total z
  rw [← withDensity_tsum D.measurable_weight, h, withDensity_one]

/-- Forgetting the mask recovers the input law. -/
theorem first : MeasurePreserving Prod.fst (D.law ν) ν := by
  refine ⟨measurable_fst, ?_⟩
  rw [law, Measure.map_sum measurable_fst.aemeasurable]
  refine Eq.trans ?_ (D.sum_parts ν)
  congr 1
  funext a
  rw [Measure.map_map measurable_fst (show Measurable (fun z : Z ↦ (z, a)) by fun_prop)]
  exact Measure.map_id

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (D.law ν) := by
  constructor
  simpa using (D.first ν).measure_preimage MeasurableSet.univ.nullMeasurableSet

/-- Apply the transformation indexed by the sampled mask. -/
theorem second {T : (I → Bool) → Z → Z}
    (hT : ∀ a, MeasurePreserving (T a) (ν.withDensity (D.weight a)) (ν.withDensity (D.weight a))) :
    MeasurePreserving (fun p ↦ T p.2 p.1) (D.law ν) ν := by
  have hm : Measurable (fun p : Z × (I → Bool) ↦ T p.2 p.1) :=
    measurable_from_prod_countable_left fun a ↦ (hT a).measurable
  refine ⟨hm, ?_⟩
  rw [law, Measure.map_sum hm.aemeasurable]
  refine Eq.trans ?_ (D.sum_parts ν)
  congr 1
  funext a
  rw [Measure.map_map hm (show Measurable (fun z : Z ↦ (z, a)) by fun_prop)]
  exact (hT a).map_eq

/-- All specified stars fire. -/
def active (s : Finset I) : Set (Z × (I → Bool)) := {p | ∀ i ∈ s, p.2 i = true}

omit [DecidableEq I] in
theorem measurable_active (s : Finset I) : MeasurableSet (active (Z := Z) s) :=
  (Set.to_countable {a : I → Bool | ∀ i ∈ s, a i = true}).measurableSet.preimage measurable_snd

private lemma active_mass (s : Finset I) :
    D.law ν (active s) = ∫⁻ z, ∏ i ∈ s, D.coin i true z ∂ν := by
  rw [law, Measure.sum_apply _ (measurable_active s), tsum_fintype]
  simp_rw [← D.hits s]
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Measure.map_apply (show Measurable (fun z : Z ↦ (z, a)) by fun_prop) (measurable_active s)]
    by_cases ha : ∀ i ∈ s, a i = true
    · have he : (fun z : Z ↦ (z, a)) ⁻¹' active s = Set.univ := Set.eq_univ_of_forall fun _ ↦ ha
      simp only [he, ite_eq_left ha, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    · have he : (fun z : Z ↦ (z, a)) ⁻¹' active s = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ ha
      simp [he, ha]
  · intro a _
    split_ifs
    · exact D.measurable_weight a
    · exact measurable_const

/-- Joint activation estimate for every finite set under any input law.
No independence of the underlying fields is required. -/
theorem rare [IsProbabilityMeasure ν] (s : Finset I) :
    (D.law ν).real (active s) ≤ D.rate ^ s.card := by
  have h := D.rate_nonneg
  have hle : D.law ν (active s) ≤ ENNReal.ofReal D.rate ^ s.card := by
    rw [D.active_mass ν]
    calc
      _ ≤ ∫⁻ _ : Z, ∏ _i ∈ s, ENNReal.ofReal D.rate ∂ν := by
        apply lintegral_mono
        intro z
        refine Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal ?_
        exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [D.upper i z])) _
      _ = _ := by simp
  simpa [Measure.real, ENNReal.toReal_pow, ENNReal.toReal_ofReal h] using
    ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hle

/-- Gibbs tilt of the base measure by the sum of the star log weights. -/
def gibbs : Measure Z := ν.tilted fun z ↦ ∑ i, D.V i z

omit [DecidableEq I] in
private lemma measurable_energy : Measurable fun z ↦ ∑ i, D.V i z :=
  Finset.measurable_sum _ fun i _ ↦ D.measurable i

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (D.gibbs ν) := by
  apply isProbabilityMeasure_tilted
  refine (integrable_const (1 : ℝ)).mono' D.measurable_energy.exp.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (Finset.sum_nonpos fun i _ ↦ D.upper i z)

omit [Fintype I] [DecidableEq I] in
private lemma inactive (i : I) (z : Z) :
    ENNReal.ofReal (Real.exp (D.V i z)) * D.coin i false z = ENNReal.ofReal (Real.exp (-D.B)) := by
  simp only [coin, Bool.false_eq_true, ↓reduceIte]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

omit [DecidableEq I] in
private lemma density_eq (a : I → Bool) {x y : Z}
    (h : ∀ i, a i = true → D.V i x = D.V i y) (c : ℝ) :
    ENNReal.ofReal (Real.exp (∑ i, D.V i x) / c) * D.weight a x =
    ENNReal.ofReal (Real.exp (∑ i, D.V i y) / c) * D.weight a y := by
  simp only [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_right_comm _ (ENNReal.ofReal c⁻¹)]
  congr 1
  simp only [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le),
    weight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hi : a i with
  | true => simp only [coin, h i hi]
  | false => rw [D.inactive, D.inactive]

omit [DecidableEq I] in
/-- Each mask transformation preserves its weighted Gibbs measure. The inactive
factors cancel, so only active summands must be individually preserved. -/
theorem weighted (a : I → Bool) {T : Z → Z} (hT : MeasurePreserving T ν ν)
    (h : ∀ z i, a i = true → D.V i (T z) = D.V i z) :
    MeasurePreserving T ((D.gibbs ν).withDensity (D.weight a))
      ((D.gibbs ν).withDensity (D.weight a)) := by
  let c := ∫ z, Real.exp (∑ i, D.V i z) ∂ν
  let f := fun z ↦ ENNReal.ofReal (Real.exp (∑ i, D.V i z) / c)
  have hf : Measurable f := (D.measurable_energy.exp.div_const c).ennreal_ofReal
  change MeasurePreserving T ((ν.withDensity f).withDensity (D.weight a))
    ((ν.withDensity f).withDensity (D.weight a))
  rw [← withDensity_mul ν hf (D.measurable_weight a)]
  refine ⟨hT.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hs.preimage hT.measurable),
    withDensity_apply _ hs]
  have he := setLIntegral_map (μ := ν) hs (hf.mul (D.measurable_weight a)) hT.measurable
  rw [hT.map_eq] at he
  refine Eq.trans ?_ he.symm
  exact lintegral_congr fun z ↦ (D.density_eq a (h z) c).symm

/-- A single mask coupling for almost every pinned Gibbs law. The two fields
are literally the sampled field and its mask-dependent transform. The activation
bound is simultaneous over all subsets, including the empty subset. -/
theorem coupling [StandardBorelSpace Z] [IsProbabilityMeasure ν]
    (ext : {m : MeasurableSpace Z // m ≤ mZ})
    (T : (I → Bool) → Z → Z)
    (base : ∀ a, MeasurePreserving (T a) ν ν)
    (preserves : ∀ a z i, a i = true → D.V i (T a z) = D.V i z)
    (fixes : ∀ a s, MeasurableSet[ext.val] s → T a ⁻¹' s = s) :
    ∀ᵐ z ∂D.gibbs ν,
      let κ := condExpKernel (D.gibbs ν) ext.val z
      IsProbabilityMeasure (D.law κ) ∧
      MeasurePreserving Prod.fst (D.law κ) κ ∧
      MeasurePreserving (fun p ↦ T p.2 p.1) (D.law κ) κ ∧
      Measurable (Prod.snd : Z × (I → Bool) → (I → Bool)) ∧
      ∀ s : Finset I, (D.law κ).real (⋂ i ∈ s, {p | p.2 i = true}) ≤ D.rate ^ s.card := by
  have h := ae_all_iff.mpr fun a ↦ pin ext (D.measurable_weight a) (D.weight_le a)
    (D.weighted ν a (base a) (preserves a)) (fixes a)
  filter_upwards [h] with z hz
  refine ⟨inferInstance, D.first _, D.second _ hz, measurable_snd, fun s ↦ ?_⟩
  have he : (⋂ i ∈ s, {p : Z × (I → Bool) | p.2 i = true}) = active s :=
    Set.ext fun _ ↦ Set.mem_iInter₂
  rw [he]
  exact D.rare _ _

end Stars
end SKEFTHawking.LatticeGauge.CoarseWilson.StarCoupling
