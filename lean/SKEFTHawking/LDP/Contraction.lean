import SKEFTHawking.LDP.CramerTheorem

/-!
# The contraction principle

If the measures `μ i` satisfy a large deviation principle with rate `I` and `f` is continuous, the
push-forwards `f_* μ i` satisfy the two large deviation bounds with the rate

    J(y) = inf { I(x) : f(x) = y } ,

which is `contractedRate f I` (`HasLDP.map_lower_bound`, `HasLDP.map_upper_bound`). The full
principle `HasLDP` also asks that `J` be lower semicontinuous. This holds when `I` is good, that is
when its level sets `{I ≤ a}`, `a < ∞`, are compact (`HasLDP.map`), and can fail otherwise
(`not_isContractionPrinciple_exp`).

`IsContractionPrinciple l ε μ I f` says that the push-forwards satisfy `HasLDP` with the contracted
rate. The closure theorem `wave_3b_ldp_alpha_3_contraction_closure` proves it for every large
deviation principle with good rate and every continuous map.

## Main results

* `HasLDP.map`: the contraction principle; `IsGoodRate.contractedRate`: the new rate is good.
* `isGoodRate_cramerRate`: the Cramér rate is good as soon as `exp X` and `exp (-X)` are integrable,
  so the hypothesis holds in Cramér's theorem.
* `isContractionPrinciple_witness`: the distance of the frequency of heads from `1/2`, for a fair
  coin.

## Sources

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer 1998,
  Theorem 4.2.1 and the remark after it on rates that are not good.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SKEFTHawking.LDP

section rate
variable {X Y : Type*}

/-- The contracted rate `J(y) = inf { I(x) : f(x) = y }`, which is `∞` off the range of `f`. -/
def contractedRate (f : X → Y) (I : X → ℝ≥0∞) (y : Y) : ℝ≥0∞ := ⨅ x ∈ f ⁻¹' {y}, I x

/-- The contracted rate at `f x` is at most the rate at `x`. -/
theorem contractedRate_apply_le (f : X → Y) (I : X → ℝ≥0∞) (x : X) :
    contractedRate f I (f x) ≤ I x :=
  biInf_le I (show x ∈ f ⁻¹' {f x} from rfl)

/-- The infimum of the contracted rate over a set is the infimum of the rate over its preimage. -/
theorem biInf_contractedRate (f : X → Y) (I : X → ℝ≥0∞) (S : Set Y) :
    ⨅ y ∈ S, contractedRate f I y = ⨅ x ∈ f ⁻¹' S, I x := by
  refine le_antisymm
    (le_iInf₂ fun x hx => (iInf₂_le (f x) hx).trans (contractedRate_apply_le f I x))
    (le_iInf₂ fun y hy => le_iInf₂ fun x hx => iInf₂_le x ?_)
  rw [mem_preimage, show f x = y from hx]
  exact hy

variable [TopologicalSpace X] [TopologicalSpace Y] {I : X → ℝ≥0∞} {f : X → Y}

/-- A rate function is **good** if its level sets at finite levels are compact. -/
def IsGoodRate (I : X → ℝ≥0∞) : Prop := ∀ a : ℝ≥0, IsCompact {x | I x ≤ a}

/-- A function with compact level sets on a Hausdorff space is lower semicontinuous. -/
theorem IsGoodRate.lowerSemicontinuous [T2Space X] (h : IsGoodRate I) : LowerSemicontinuous I := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  · lift a to ℝ≥0 using ha
    exact (h a).isClosed

/-- **The contraction of a good rate by a continuous map is good**, in particular lower
semicontinuous. -/
theorem IsGoodRate.contractedRate [T2Space Y] (h : IsGoodRate I) (hf : Continuous f) :
    IsGoodRate (contractedRate f I) := by
  intro a
  have e : {y | LDP.contractedRate f I y ≤ a} = ⋂ b : ℝ≥0, ⋂ _ : a < b, f '' {x | I x ≤ b} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_image]
    constructor
    · intro hy b hb
      have h1 : LDP.contractedRate f I y < b := hy.trans_lt (by exact_mod_cast hb)
      simp only [LDP.contractedRate, iInf_lt_iff] at h1
      obtain ⟨x, hx, hxb⟩ := h1
      exact ⟨x, hxb.le, hx⟩
    · intro hy
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨x, hx, hxy⟩ := hy (a + δ) (lt_add_of_pos_right a hδ)
      refine (iInf₂_le x hxy).trans ?_
      simpa using hx
  rw [e]
  refine ((h (a + 1)).image hf).of_isClosed_subset
    (isClosed_iInter fun b => isClosed_iInter fun _ => ((h b).image hf).isClosed) ?_
  exact iInter₂_subset (a + 1) (lt_add_of_pos_right a one_pos)

end rate

section map
variable {ι X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} {f : X → Y}

/-- **Contraction principle, open sets.** No assumption on the rate. -/
theorem HasLDP.map_lower_bound (h : HasLDP l ε μ I) (hf : Continuous f) {G : Set Y}
    (hG : IsOpen G) : -((⨅ y ∈ G, contractedRate f I y : ℝ≥0∞) : EReal) ≤
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log ((μ i).map f G)) l := by
  simp only [biInf_contractedRate, Measure.map_apply hf.measurable hG.measurableSet]
  exact h.lower_bound _ (hG.preimage hf)

/-- **Contraction principle, closed sets.** No assumption on the rate. -/
theorem HasLDP.map_upper_bound (h : HasLDP l ε μ I) (hf : Continuous f) {F : Set Y}
    (hF : IsClosed F) : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log ((μ i).map f F)) l ≤
      -((⨅ y ∈ F, contractedRate f I y : ℝ≥0∞) : EReal) := by
  simp only [biInf_contractedRate, Measure.map_apply hf.measurable hF.measurableSet]
  exact h.upper_bound _ (hF.preimage hf)

/-- **The contraction principle** (Dembo and Zeitouni, Theorem 4.2.1): under a continuous map, a
large deviation principle with good rate `I` becomes one with rate `inf { I(x) : f(x) = y }`. -/
theorem HasLDP.map [T2Space Y] (h : HasLDP l ε μ I) (hI : IsGoodRate I) (hf : Continuous f) :
    HasLDP l ε (fun i => (μ i).map f) (contractedRate f I) where
  lowerSemicontinuous := (hI.contractedRate hf).lowerSemicontinuous
  lower_bound _ hG := h.map_lower_bound hf hG
  upper_bound _ hF := h.map_upper_bound hf hF

/-- The contraction principle holds for the measures `μ i`, the rate `I` and the map `f`: the
push-forwards satisfy the large deviation principle with rate `inf { I(x) : f(x) = y }`. -/
def IsContractionPrinciple (l : Filter ι) (ε : ι → ℝ≥0) (μ : ι → Measure X) (I : X → ℝ≥0∞)
    (f : X → Y) : Prop :=
  HasLDP l ε (fun i => (μ i).map f) (contractedRate f I)

/-- **The contraction principle** holds for every large deviation principle with good rate and every
continuous map into a Hausdorff space. -/
theorem wave_3b_ldp_alpha_3_contraction_closure [T2Space Y] (h : HasLDP l ε μ I)
    (hI : IsGoodRate I) (hf : Continuous f) : IsContractionPrinciple l ε μ I f :=
  h.map hI hf

end map

section examples

/-- **The Cramér rate is good** if `exp X` and `exp (-X)` are integrable: it is at least
`|x| - C`. -/
theorem isGoodRate_cramerRate {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}
    (h1 : Integrable (fun ω => Real.exp (X ω)) μ) (h2 : Integrable (fun ω => Real.exp (-X ω)) μ) :
    IsGoodRate fun x => (cramerRate X μ x).toENNReal := by
  intro a
  have hc : IsClosed {x | (cramerRate X μ x).toENNReal ≤ a} :=
    (lowerSemicontinuous_cramerRate X μ).isClosed_preimage a
  refine (isCompact_Icc (a := -(a + cgf X μ (-1))) (b := a + cgf X μ 1)).of_isClosed_subset hc ?_
  intro x hx
  have hle : cramerRate X μ x ≤ ((a : ℝ) : EReal) := by
    have h3 := EReal.coe_ennreal_le_coe_ennreal_iff.2 (show _ ≤ (a : ℝ≥0∞) from hx)
    exact ((le_max_right 0 _).trans_eq EReal.coe_toENNReal_eq_max.symm).trans h3
  have key (t : ℝ) (ht : Integrable (fun ω => Real.exp (t * X ω)) μ) :
      t * x - cgf X μ t ≤ a :=
    EReal.coe_le_coe_iff.1 ((le_iSup₂_of_le t ht le_rfl).trans hle)
  have k1 := key 1 (by simpa using h1)
  have k2 := key (-1) (by simpa using h2)
  exact ⟨by linarith, by linarith⟩

/-- The rate of a fair coin is good. -/
theorem isGoodRate_fair_coin : IsGoodRate fun x : ℝ =>
    if x ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (Real.log 2 - Real.binEntropy x) else ∞ := by
  have hP := isProbabilityMeasure_coinLaw (p := 1 / 2) (by norm_num) (by norm_num)
  rw [hasLDP_fair_coin.unique (hasLDP_meanLaw fun t => integrable_coinLaw _ _)]
  exact isGoodRate_cramerRate (integrable_coinLaw _ _) (integrable_coinLaw _ _)

/-- The contraction of the rate of a fair coin by `x ↦ |x - 1/2|`. Each `y ∈ (0, 1/2]` has the two
preimages `1/2 ± y`, where the rates agree. -/
theorem contractedRate_fair_coin (y : ℝ) :
    contractedRate (fun x : ℝ => |x - 1 / 2|) (fun x =>
      if x ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (Real.log 2 - Real.binEntropy x) else ∞) y =
    if y ∈ Icc (0 : ℝ) (1 / 2) then
      ENNReal.ofReal (Real.log 2 - Real.binEntropy (1 / 2 + y)) else ∞ := by
  split_ifs with hy
  · apply le_antisymm
    · refine (iInf₂_le (1 / 2 + y) (by simp [abs_of_nonneg hy.1])).trans (le_of_eq ?_)
      exact ite_eq_left ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · refine le_iInf₂ fun x hx => ?_
      beta_reduce
      split_ifs
      · rcases (abs_eq hy.1).1 (show |x - 1 / 2| = y from hx) with h | h
        · rw [show x = 1 / 2 + y by linarith]
        · rw [← Real.binEntropy_one_sub x, show 1 - x = 1 / 2 + y by linarith]
      · exact le_top
  · refine top_unique (le_iInf₂ fun x hx => ?_)
    have hx' : |x - 1 / 2| = y := hx
    refine (ite_eq_right fun h => ?_).ge
    exact hy ⟨hx' ▸ abs_nonneg _, hx' ▸ abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- **Example**: for a fair coin, the distance from `1/2` of the frequency of heads satisfies the
large deviation principle with the contracted rate, which is `log 2 - H(1/2 + y)` on `[0, 1/2]` by
`contractedRate_fair_coin`. -/
theorem isContractionPrinciple_witness :
    IsContractionPrinciple atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) (meanLaw (coinLaw (1 / 2)))
      (fun x => if x ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (Real.log 2 - Real.binEntropy x) else ∞)
      (fun x => |x - 1 / 2|) :=
  wave_3b_ldp_alpha_3_contraction_closure hasLDP_fair_coin isGoodRate_fair_coin (by fun_prop)

/-- A fixed probability measure that charges every nonempty open set satisfies the large deviation
principle at speed `n` with rate `0`. -/
theorem hasLDP_const_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] :
    HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) (fun _ => ν) (fun _ => 0) where
  lowerSemicontinuous := lowerSemicontinuous_const
  lower_bound G hG := by
    rcases G.eq_empty_or_nonempty with rfl | hne
    · simp
    have h0 : ν G ≠ 0 := (hG.measure_pos ν hne).ne'
    have hlim : Tendsto (fun n : ℕ => ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (ν G))
        atTop (𝓝 0) := by
      rw [ENNReal.log_pos_real h0 (measure_ne_top _ _)]
      simp only [← EReal.coe_mul]
      have h1 := (NNReal.tendsto_coe.2 (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0))).mul_const
        (Real.log (ν G).toReal)
      rw [NNReal.coe_zero, zero_mul] at h1
      exact (continuous_coe_real_ereal.tendsto _).comp h1
    rw [hlim.liminf_eq, biInf_const hne]
    simp
  upper_bound F _ := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < ((n : ℝ≥0)⁻¹ : ℝ≥0) := by positivity
      rw [measure_empty, ENNReal.log_zero, EReal.coe_mul_bot_of_pos hn']
      exact bot_le
    · refine limsup_le_of_le (by isBoundedDefault) (.of_forall fun n => ?_)
      rw [biInf_const hne]
      refine (mul_log_mono _ (prob_le_one (μ := ν) (s := F))).trans ?_
      simp

/-- **Goodness of the rate cannot be dropped** from the contraction principle. A fixed Gaussian
satisfies the large deviation principle with rate `0`, whose level sets are not compact. Its
contraction by `exp` is `0` on `(0, ∞)` and `∞` at `0`, so it is not lower semicontinuous. -/
theorem not_isContractionPrinciple_exp :
    HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) (fun _ => gaussianReal 0 1) (fun _ => 0) ∧
      ¬ IsContractionPrinciple atTop (fun n : ℕ => (n : ℝ≥0)⁻¹) (fun _ => gaussianReal 0 1)
        (fun _ => 0) Real.exp := by
  have hpos : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  refine ⟨hasLDP_const_zero _, fun h => ?_⟩
  have hc := h.lowerSemicontinuous.isClosed_preimage 0
  have h0 : (0 : ℝ) ∈ contractedRate Real.exp (fun _ => 0) ⁻¹' Iic 0 :=
    hc.mem_of_tendsto (Real.tendsto_exp_atBot) (.of_forall fun x => contractedRate_apply_le _ _ x)
  have h1 : contractedRate Real.exp (fun _ => 0) 0 = ∞ := by
    refine top_unique (le_iInf₂ fun x hx => absurd (show Real.exp x = 0 from hx) ?_)
    exact (Real.exp_pos x).ne'
  rw [mem_preimage, h1] at h0
  simp at h0

end examples

end SKEFTHawking.LDP
