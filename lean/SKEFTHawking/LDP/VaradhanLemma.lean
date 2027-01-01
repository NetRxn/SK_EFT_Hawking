/-
Copyright (c) 2027 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in docs/references/lattice-gauge-dobrushin/LICENSE.
-/
import SKEFTHawking.LDP.Principle

/-!
# Varadhan's lemma

If the measures `μ i` satisfy the large deviation principle with inverse speed `ε i → 0` and rate
`I`, then for a continuous function `F` that is bounded above

    ε i * log ∫ exp (F / ε i) dμ i → sup_x (F x - I x) .

The two bounds are proved separately, in `EReal`, for measures on any topological space whose open
sets are measurable.

## Main results

* `HasLDP.varadhan_lower`: the lower bound, for lower semicontinuous `F`, without `ε i → 0` and
  without a bound on `F`.
* `HasLDP.varadhan_upper_of_tail`: the upper bound for continuous `F`, when the part of the integral
  over `{M ≤ F}` is negligible on the exponential scale for large `M`.
* `HasLDP.varadhan_upper`, `HasLDP.varadhan`: the upper bound and the limit for continuous `F`
  bounded above.

The rate is not assumed good. In Dembo and Zeitouni the upper bound is proved for upper
semicontinuous `F`, and a compact level set of `I` is used. Here `F` is continuous, and the space is
cut into finitely many closed sets on which `F` varies by at most `η`, and the set where `F` is very
negative.

## Sources

* S. R. S. Varadhan, Comm. Pure Appl. Math. 19, 261 (1966).
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer 1998,
  Theorem 4.3.1 and Lemmas 4.3.4, 4.3.6.

The citations are from memory.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SKEFTHawking.LDP

section scale

/-- On the exponential scale: `e * log m ≤ r` means `m ≤ exp (r / e)`. -/
theorem mul_log_le_coe_iff {e : ℝ≥0} (he : 0 < e) {m : ℝ≥0∞} {r : ℝ} :
    ((e : ℝ) : EReal) * ENNReal.log m ≤ r ↔ m ≤ ENNReal.ofReal (Real.exp (r / e)) := by
  have he' : (0 : EReal) < ((e : ℝ) : EReal) := EReal.coe_pos.2 (NNReal.coe_pos.2 he)
  rw [← ENNReal.log_le_log_iff, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.coe_div, EReal.le_div_iff_mul_le he' (EReal.coe_ne_top _), mul_comm]

/-- On the exponential scale: `r ≤ e * log m` means `exp (r / e) ≤ m`. -/
theorem coe_le_mul_log_iff {e : ℝ≥0} (he : 0 < e) {m : ℝ≥0∞} {r : ℝ} :
    (r : EReal) ≤ ((e : ℝ) : EReal) * ENNReal.log m ↔ ENNReal.ofReal (Real.exp (r / e)) ≤ m := by
  have he' : (0 : EReal) < ((e : ℝ) : EReal) := EReal.coe_pos.2 (NNReal.coe_pos.2 he)
  rw [← ENNReal.log_le_log_iff, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.coe_div, EReal.div_le_iff_le_mul he' (EReal.coe_ne_top _)]

end scale

variable {ι X : Type*} [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X}
  {I : X → ℝ≥0∞} {F : X → ℝ}

/-- The logarithmic Laplace functional `e * log ∫ exp (F / e) dν` at inverse speed `e`. For `e = 0`
and a probability measure `ν` it is zero. -/
def logLaplace (e : ℝ≥0) (ν : Measure X) (F : X → ℝ) : EReal :=
  ((e : ℝ) : EReal) * ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (F x / e)) ∂ν)

variable [TopologicalSpace X]

/-- **Varadhan's lemma, lower bound** (Dembo and Zeitouni, Lemma 4.3.4). -/
theorem HasLDP.varadhan_lower [OpensMeasurableSpace X] (h : HasLDP l ε μ I)
    (hF : LowerSemicontinuous F) :
    ⨆ x, ((F x : EReal) - I x) ≤ liminf (fun i => logLaplace (ε i) (μ i) F) l := by
  refine iSup_le fun x => ?_
  rcases eq_or_ne (I x) ∞ with hI | hI
  · simp [hI]
  lift I x to ℝ≥0 using hI with t ht
  have hlim : Tendsto (fun δ : ℝ => ((F x - δ + (-t - δ) : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((F x - t : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have : Continuous fun δ : ℝ => F x - δ + (-t - δ) := by fun_prop
    simpa [sub_eq_add_neg] using this.tendsto 0
  have e : (F x : EReal) - ((t : ℝ≥0∞) : EReal) = ((F x - t : ℝ) : EReal) := by
    rw [EReal.coe_sub]; rfl
  rw [e]
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  set G := F ⁻¹' Ioi (F x - δ) with hG
  have hGo : IsOpen G := hF.isOpen_preimage _
  have hxG : x ∈ G := by simp [hG, hδ']
  have h1 : ((-t - δ : ℝ) : EReal) <
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := by
    refine lt_of_lt_of_le ?_ (h.lower_bound G hGo)
    have h2 : (((⨅ y ∈ G, I y : ℝ≥0∞) : EReal)) ≤ ((t : ℝ) : EReal) := by
      have h3 : ⨅ y ∈ G, I y ≤ (t : ℝ≥0∞) := ht ▸ biInf_le I hxG
      exact (EReal.coe_ennreal_le_coe_ennreal_iff.2 h3).trans_eq rfl
    refine lt_of_lt_of_le ?_ (EReal.neg_le_neg_iff.2 h2)
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
    linarith
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h.eventually_pos, eventually_lt_of_lt_liminf h1] with i hi h2
  rw [logLaplace, coe_le_mul_log_iff hi]
  calc ENNReal.ofReal (Real.exp ((F x - δ + (-t - δ)) / ε i))
      = ENNReal.ofReal (Real.exp ((F x - δ) / ε i)) *
          ENNReal.ofReal (Real.exp ((-t - δ) / ε i)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_div]
    _ ≤ ENNReal.ofReal (Real.exp ((F x - δ) / ε i)) * μ i G := by
        gcongr
        exact (coe_le_mul_log_iff hi).1 h2.le
    _ = ∫⁻ _ in G, ENNReal.ofReal (Real.exp ((F x - δ) / ε i)) ∂μ i := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in G, ENNReal.ofReal (Real.exp (F y / ε i)) ∂μ i := by
        refine setLIntegral_mono' hGo.measurableSet fun y hy => ?_
        have hy' : F x - δ < F y := hy
        gcongr
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The part of the integral over a closed set on which `F ≤ c` and `d ≤ I`: on the exponential
scale it is at most `c - d`. -/
theorem HasLDP.eventually_setLIntegral_le (h : HasLDP l ε μ I) {S : Set X} (hS : IsClosed S)
    {c d w : ℝ} (hc : ∀ x ∈ S, F x ≤ c) (hd : ∀ x ∈ S, (d : EReal) ≤ I x) (hw : c - d < w) :
    ∀ᶠ i in l, ∫⁻ x in S, ENNReal.ofReal (Real.exp (F x / ε i)) ∂μ i ≤
      ENNReal.ofReal (Real.exp (w / ε i)) := by
  have h1 : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) l < ((w - c : ℝ) : EReal) :=
    (h.upper_bound S hS).trans_lt ((EReal.neg_le_neg_iff.2 (coe_le_biInf hd)).trans_lt
      (by rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith))
  filter_upwards [h.eventually_pos, eventually_lt_of_limsup_lt h1] with i hi h2
  calc ∫⁻ x in S, ENNReal.ofReal (Real.exp (F x / ε i)) ∂μ i
      ≤ ∫⁻ _ in S, ENNReal.ofReal (Real.exp (c / ε i)) ∂μ i := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        have := hc x hx
        gcongr
    _ = ENNReal.ofReal (Real.exp (c / ε i)) * μ i S := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (Real.exp (c / ε i)) * ENNReal.ofReal (Real.exp ((w - c) / ε i)) := by
        gcongr
        exact (mul_log_le_coe_iff hi).1 h2.le
    _ = ENNReal.ofReal (Real.exp (w / ε i)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring

/-- **Varadhan's lemma, upper bound, with a tail condition** (Dembo and Zeitouni, Lemma 4.3.6 and
condition (4.3.2)). `F` is continuous, and for every level `z` there is an `M` such that the
integral over `{M ≤ F}` is at most `exp (z / ε i)` on the exponential scale. The rate need not be
good. -/
theorem HasLDP.varadhan_upper_of_tail [OpensMeasurableSpace X] (h : HasLDP l ε μ I)
    (hε : Tendsto ε l (𝓝 0)) (hF : Continuous F)
    (htail : ∀ z : ℝ, ∃ M : ℝ, ∀ᶠ i in l,
      ∫⁻ x in {x | M ≤ F x}, ENNReal.ofReal (Real.exp (F x / ε i)) ∂μ i ≤
        ENNReal.ofReal (Real.exp (z / ε i))) :
    limsup (fun i => logLaplace (ε i) (μ i) F) l ≤ ⨆ x, ((F x : EReal) - I x) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  obtain ⟨z', hz1, hz2⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  rw [EReal.coe_lt_coe_iff] at hz2
  set η := (z - z') / 3 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set w := z' + 2 * η with hw
  have hzw : z = w + η := by rw [hw, hη]; ring
  have hI (x : X) : ((F x - z' : ℝ) : EReal) ≤ I x := by
    have h1 := (le_iSup (fun x => ((F x : EReal) - I x)) x).trans hz1.le
    rw [EReal.coe_sub]
    exact EReal.sub_le_of_le_add (by
      rw [add_comm]
      exact (EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).1 h1)
  obtain ⟨M, hM⟩ := htail w
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - w) / η)
  rw [div_lt_iff₀ hη0] at hN
  set B : ℕ → Set X := fun k => {x | M - (k + 1) * η ≤ F x ∧ F x ≤ M - k * η} with hB
  have hBc (k : ℕ) : IsClosed (B k) :=
    (isClosed_le continuous_const hF).inter (isClosed_le hF continuous_const)
  have hband : ∀ᶠ i in l, ∀ k ∈ Finset.range N,
      ∫⁻ x in B k, ENNReal.ofReal (Real.exp (F x / ε i)) ∂μ i ≤
        ENNReal.ofReal (Real.exp (w / ε i)) := by
    refine (Finset.eventually_all _).2 fun k _ => ?_
    refine h.eventually_setLIntegral_le (hBc k) (c := M - k * η) (d := M - (k + 1) * η - z')
      (fun x hx => hx.2) (fun x hx => ?_) (by rw [hw]; linarith)
    exact (EReal.coe_le_coe_iff.2 (by linarith [hx.1])).trans (hI x)
  have hlow := h.eventually_setLIntegral_le (F := F) (S := {x | F x ≤ M - N * η})
    (isClosed_le hF continuous_const) (c := M - N * η) (d := 0) (w := w) (fun x hx => hx)
    (fun x _ => by simpa using EReal.coe_ennreal_nonneg (I x)) (by linarith)
  have hcount : ∀ᶠ i in l, (ε i : ℝ) * Real.log (N + 2) ≤ η := by
    have h1 := (NNReal.tendsto_coe.2 hε).mul_const (Real.log (N + 2))
    rw [NNReal.coe_zero, zero_mul] at h1
    exact (h1.eventually (gt_mem_nhds hη0)).mono fun _ hi => hi.le
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h.eventually_pos, hM, hband, hlow, hcount] with i hi h1 h2 h3 h4
  have hi' : (0 : ℝ) < ε i := NNReal.coe_pos.2 hi
  rw [logLaplace, mul_log_le_coe_iff hi]
  set f : X → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (F x / ε i)) with hf
  set b := ENNReal.ofReal (Real.exp (w / ε i)) with hb
  have hcover : (univ : Set X) ⊆
      ({x | M ≤ F x} ∪ {x | F x ≤ M - N * η}) ∪ ⋃ k ∈ Finset.range N, B k := by
    intro x _
    by_cases hx1 : M ≤ F x
    · exact .inl (.inl hx1)
    by_cases hx2 : F x ≤ M - N * η
    · exact .inl (.inr hx2)
    push Not at hx1 hx2
    have h0 : 0 ≤ (M - F x) / η := div_nonneg (by linarith) hη0.le
    have h5 := Nat.floor_le h0
    have h6 := Nat.lt_floor_add_one ((M - F x) / η)
    rw [le_div_iff₀ hη0] at h5
    rw [div_lt_iff₀ hη0] at h6
    refine .inr (mem_iUnion₂.2 ⟨⌊(M - F x) / η⌋₊, ?_, by linarith, by linarith⟩)
    rw [Finset.mem_range, Nat.floor_lt h0, div_lt_iff₀ hη0]
    linarith
  have hsum : ∫⁻ x, f x ∂μ i ≤ ((N : ℝ≥0∞) + 2) * b := by
    have hν {S : Set X} (hS : MeasurableSet S) : (μ i).withDensity f S = ∫⁻ x in S, f x ∂μ i :=
      withDensity_apply _ hS
    rw [← setLIntegral_univ, ← hν MeasurableSet.univ]
    refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
    have h7 : (μ i).withDensity f ({x | M ≤ F x} ∪ {x | F x ≤ M - N * η}) ≤ b + b := by
      refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
      · rw [hν (isClosed_le continuous_const hF).measurableSet]; exact h1
      · rw [hν (isClosed_le hF continuous_const).measurableSet]; exact h3
    have h8 : (μ i).withDensity f (⋃ k ∈ Finset.range N, B k) ≤ N * b := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have h9 := Finset.sum_le_card_nsmul (Finset.range N) (fun k => (μ i).withDensity f (B k)) b
        fun k hk => by rw [hν (hBc k).measurableSet]; exact h2 k hk
      rwa [Finset.card_range, nsmul_eq_mul] at h9
    refine (add_le_add h7 h8).trans (le_of_eq ?_)
    ring
  refine hsum.trans ?_
  have h10 : ((N : ℝ≥0∞) + 2) ≤ ENNReal.ofReal (Real.exp (η / ε i)) := by
    have h11 : (N : ℝ) + 2 ≤ Real.exp (η / ε i) := by
      rw [← Real.log_le_iff_le_exp (by positivity), le_div_iff₀ hi', mul_comm]
      exact h4
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h11)
    rw [ENNReal.ofReal_add (by positivity) zero_le_two, ENNReal.ofReal_natCast]
    simp
  refine (mul_le_mul_left h10 b).trans (le_of_eq ?_)
  rw [hb, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hzw]
  congr 2
  ring

/-- **Varadhan's lemma, upper bound**, for continuous `F` bounded above. The rate need not be
good. -/
theorem HasLDP.varadhan_upper [OpensMeasurableSpace X] (h : HasLDP l ε μ I)
    (hε : Tendsto ε l (𝓝 0)) (hF : Continuous F) (hb : BddAbove (range F)) :
    limsup (fun i => logLaplace (ε i) (μ i) F) l ≤ ⨆ x, ((F x : EReal) - I x) := by
  refine h.varadhan_upper_of_tail hε hF fun z => ?_
  obtain ⟨M, hM⟩ := hb
  refine ⟨M + 1, .of_forall fun i => ?_⟩
  have h1 : {x | M + 1 ≤ F x} = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have h2 : M + 1 ≤ F x := hx
    linarith [hM (mem_range_self x)]
  simp [h1]

/-- **Varadhan's lemma** (Varadhan 1966; Dembo and Zeitouni, Theorem 4.3.1): under a large deviation
principle with inverse speed `ε i → 0` and rate `I`, for continuous `F` bounded above,
`ε i * log ∫ exp (F / ε i) dμ i` tends to `sup (F - I)`. -/
theorem HasLDP.varadhan [OpensMeasurableSpace X] (h : HasLDP l ε μ I)
    (hε : Tendsto ε l (𝓝 0)) (hF : Continuous F) (hb : BddAbove (range F)) :
    Tendsto (fun i => logLaplace (ε i) (μ i) F) l (𝓝 (⨆ x, ((F x : EReal) - I x))) :=
  tendsto_of_le_liminf_of_limsup_le (h.varadhan_lower hF.lowerSemicontinuous)
    (h.varadhan_upper hε hF hb)

end SKEFTHawking.LDP
