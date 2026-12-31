import SKEFTHawking.LatticeGauge.CoarseWilsonReveal
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Common Haar agreement for a single reveal

A bounded oscillation costs at most a factor `exp a` in density relative to the
reference probability. Couple the guaranteed common part on the diagonal and
use a scaled product for the remainder. Histories need not be discrete. The
reference law may in particular be normalized Haar. Identifying the actual
conditional weights and iterating the reveal remain separate tasks.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

noncomputable section

namespace SKEFTHawking.LatticeGauge.CoarseWilson.HaarAgreement

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X] {a : ℝ}

/-- Log weights indexed by the available history. The additive offset is unrestricted. -/
structure Weight (H X : Type*) [MeasurableSpace H] [MeasurableSpace X] (a : ℝ) where
  logWeight : H → X → ℝ
  measurable : Measurable (Function.uncurry logWeight)
  oscillation : ∀ h x y, logWeight h x ≤ logWeight h y + a

variable (ν : Measure X) [IsProbabilityMeasure ν] (f g : Weight H X a)

/-- Mass sampled in common. -/
def share (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-a))

theorem integrable (h : H) :
    Integrable (fun x ↦ exp (f.logWeight h x)) ν := by
  obtain ⟨y⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure ν
  refine (integrable_const (μ := ν) (exp (f.logWeight h y + a))).mono' ?_ ?_
  · exact (f.measurable.comp measurable_prodMk_left).exp.aestronglyMeasurable
  · exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (f.oscillation h x y)

/-- Both histories' tilts can retain the same fraction of the base law. -/
theorem dominated (h : H) : share a • ν ≤ ν.tilted (f.logWeight h) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, tilted_apply' _ _ hs]
  conv_lhs => rw [← Measure.restrict_apply_univ (μ := ν) s, ← lintegral_const]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  have hi := integrable ν f h
  apply (le_div_iff₀ (integral_exp_pos hi)).mpr
  calc
    _ ≤ exp (-a) * exp (f.logWeight h x + a) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      simpa using integral_mono hi (integrable_const (exp (f.logWeight h x + a)))
        (fun y ↦ exp_le_exp.mpr (f.oscillation h y x))
    _ = _ := by rw [← exp_add]; ring_nf

local instance finiteShare : IsFiniteMeasure (share a • ν) :=
  ν.smul_finite ENNReal.ofReal_ne_top

/-- The part left after removing the shared base measure. -/
def residual : Kernel H X where
  toFun h := ν.tilted (f.logWeight h) - share a • ν
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [Measure.sub_apply hs (dominated ν f _), tilted_apply' _ _ hs]
    have hm : Measurable fun h ↦ ∫ x, exp (f.logWeight h x) ∂ν :=
      f.measurable.exp.stronglyMeasurable.integral_prod_right'.measurable
    exact (Measurable.lintegral_prod_right'
      (f.measurable.exp.div (hm.comp measurable_fst)).ennreal_ofReal).sub measurable_const

theorem residual_mass (h : H) : residual ν f h Set.univ = 1 - share a := by
  have := isProbabilityMeasure_tilted (integrable ν f h)
  change (ν.tilted _ - share a • ν) _ = _
  rw [Measure.sub_apply MeasurableSet.univ (dominated ν f h), smul_apply, smul_eq_mul,
    measure_univ, measure_univ, mul_one]

instance : IsFiniteKernel (residual ν f) :=
  ⟨1, ENNReal.one_lt_top, fun h ↦ by rw [residual_mass]; exact tsub_le_self⟩

/-- History-dependent coupling. At zero oscillation both residuals vanish,
so the scaled product is zero even with the extended inverse convention. -/
def coupling : Kernel H (X × X) where
  toFun h := (1 - share a)⁻¹ • ((residual ν f h).prod (residual ν g h)) +
    (share a • ν).map (fun x ↦ (x, x))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [add_apply, smul_apply, smul_eq_mul, ← Kernel.prod_apply]
    exact (measurable_const.mul (((residual ν f).prod (residual ν g)).measurable_coe hs)).add
      measurable_const

private theorem restore (h : H) :
    (1 - share a)⁻¹ • ((1 - share a) • residual ν f h) + share a • ν =
      ν.tilted (f.logWeight h) := by
  have eq : (1 - share a)⁻¹ • ((1 - share a) • residual ν f h) = residual ν f h := by
    by_cases hz : 1 - share a = 0
    · have hz' := Measure.measure_univ_eq_zero.mp ((residual_mass ν f h).trans hz)
      simp [hz']
    · rw [← mul_smul, ENNReal.inv_mul_cancel hz (by finiteness), one_smul]
  rw [eq]
  exact Measure.sub_add_cancel_of_le (dominated ν f h)

theorem first (h : H) : (coupling ν f g h).fst = ν.tilted (f.logWeight h) := by
  unfold Measure.fst
  change Measure.map _ (_ • (residual ν f h).prod (residual ν g h) +
    (share a • ν).map (fun x ↦ (x, x))) = _
  rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_fst_prod, residual_mass, Measure.map_map measurable_fst
      (show Measurable (fun x : X ↦ (x, x)) by fun_prop),
    show Prod.fst ∘ (fun x : X ↦ (x, x)) = id from rfl,
    Measure.map_id, restore]

theorem second (h : H) : (coupling ν f g h).snd = ν.tilted (g.logWeight h) := by
  unfold Measure.snd
  change Measure.map _ (_ • (residual ν f h).prod (residual ν g h) +
    (share a • ν).map (fun x ↦ (x, x))) = _
  rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_snd_prod, residual_mass, Measure.map_map measurable_snd
      (show Measurable (fun x : X ↦ (x, x)) by fun_prop),
    show Prod.snd ∘ (fun x : X ↦ (x, x)) = id from rfl,
    Measure.map_id, restore]

instance : IsMarkovKernel (coupling ν f g) where
  isProbabilityMeasure h := by
    have := isProbabilityMeasure_tilted (integrable ν f h)
    constructor
    have eq := congrArg (fun μ : Measure X ↦ μ Set.univ) (first ν f g h)
    simpa only [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ, measure_univ] using eq

/-- The history-indexed tilted law, with measurability inherited from the coupling. -/
def tilt : Kernel H X := (coupling ν f f).map Prod.fst

theorem tilt_apply (h : H) : tilt ν f h = ν.tilted (f.logWeight h) := by
  rw [tilt, Kernel.map_apply _ measurable_fst]
  exact first ν f f h

instance : IsMarkovKernel (tilt ν f) where
  isProbabilityMeasure h := by
    rw [tilt_apply]
    exact isProbabilityMeasure_tilted (integrable ν f h)

/-- Retaining history and the first sample gives the prescribed joint law. -/
theorem joint_first (γ : Measure H) [SFinite γ] :
    (γ ⊗ₘ coupling ν f g).map (Prod.map id Prod.fst) = γ ⊗ₘ tilt ν f := by
  rw [← Measure.compProd_map measurable_fst]
  apply congrArg (fun κ : Kernel H X ↦ γ ⊗ₘ κ)
  ext h : 1
  rw [Kernel.map_apply _ measurable_fst, tilt_apply]
  exact first ν f g h

/-- Retaining history and the second sample gives the prescribed joint law. -/
theorem joint_second (γ : Measure H) [SFinite γ] :
    (γ ⊗ₘ coupling ν f g).map (Prod.map id Prod.snd) = γ ⊗ₘ tilt ν g := by
  rw [← Measure.compProd_map measurable_snd]
  apply congrArg (fun κ : Kernel H X ↦ γ ⊗ₘ κ)
  ext h : 1
  rw [Kernel.map_apply _ measurable_snd, tilt_apply]
  exact second ν f g h

variable [MeasurableEq X]

/-- On any history, agreement has at least the mass placed on the diagonal. -/
theorem agreement (h : H) : share a ≤ coupling ν f g h (Set.diagonal X) := by
  change share a ≤ (_ • (residual ν f h).prod (residual ν g h) +
    (share a • ν).map (fun x ↦ (x, x))) _
  rw [add_apply, Measure.map_apply (by fun_prop) measurableSet_diagonal,
    show (fun x : X ↦ (x, x)) ⁻¹' Set.diagonal X = Set.univ by ext; simp [Set.diagonal],
    smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact le_add_self

theorem disagreement (h : H) :
    coupling ν f g h (Set.diagonal X)ᶜ ≤ 1 - share a := by
  rw [prob_compl_eq_one_sub measurableSet_diagonal]
  exact tsub_le_tsub_left (agreement ν f g h) _

/-- The local estimate on each observable branch, in the real-valued form used by
`AdaptiveTrials.estimate`. There is no independence hypothesis on the history. -/
theorem branch (ha : 0 ≤ a) (γ : Measure H) [IsFiniteMeasure γ]
    {E : Set H} (hE : MeasurableSet E) :
    (γ ⊗ₘ coupling ν f g).real (E ×ˢ (Set.diagonal X)ᶜ) ≤
      (1 - exp (-a)) * γ.real E := by
  have hb : share a ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  have h : (γ ⊗ₘ coupling ν f g) (E ×ˢ (Set.diagonal X)ᶜ) ≤ (1 - share a) * γ E := by
    rw [Measure.compProd_apply_prod hE measurableSet_diagonal.compl,
      ← Measure.restrict_apply_univ (μ := γ) E, ← lintegral_const]
    exact lintegral_mono (disagreement ν f g)
  have ht := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hb ENNReal.one_ne_top,
    ENNReal.toReal_one, share, ENNReal.toReal_ofReal (exp_pos _).le] at ht
  exact ht

/-- Pull back the estimate to a trial on a larger probability space. Only the law on
the chosen branch is specified. A test event in the history σ-algebra is the preimage
of a measurable history event. A failure there must witness unequal samples. -/
theorem trial (ha : 0 ≤ a) {W : Type*} [MeasurableSpace W] (γ : Measure W)
    [IsProbabilityMeasure γ] {history : W → H} {pair : W → X × X}
    (hh : Measurable history) (hp : Measurable pair)
    {chosen failed E : Set W} (hc : MeasurableSet chosen)
    (law : (γ.restrict chosen).map (fun w ↦ (history w, pair w)) =
      ((γ.restrict chosen).map history) ⊗ₘ coupling ν f g)
    (miss : ∀ w ∈ chosen, w ∈ failed → (pair w).1 ≠ (pair w).2)
    (hE : MeasurableSet[MeasurableSpace.comap history ‹MeasurableSpace H›] E)
    (inside : E ⊆ chosen) :
    γ.real (E ∩ failed) ≤ (1 - exp (-a)) * γ.real E := by
  obtain ⟨U, hu, rfl⟩ := hE
  have b := branch ν f g ha ((γ.restrict chosen).map history) hu
  rw [← law, measureReal_def, Measure.map_apply (hh.prodMk hp)
    (hu.prod measurableSet_diagonal.compl), ← measureReal_def, measureReal_restrict_apply' hc,
    measureReal_def (μ := (γ.restrict chosen).map history), Measure.map_apply hh hu,
    ← measureReal_def, measureReal_restrict_apply' hc, Set.inter_eq_self_of_subset_left inside] at b
  refine le_trans (measureReal_mono ?_) b
  rintro w ⟨hw, hf⟩
  exact ⟨⟨hw, miss w (inside hw) hf⟩, inside hw⟩

end SKEFTHawking.LatticeGauge.CoarseWilson.HaarAgreement
