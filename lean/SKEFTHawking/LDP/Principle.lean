/-
Copyright (c) 2026 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in docs/references/lattice-gauge-dobrushin/LICENSE.

Portions adapted, with changes, from Tau Ceti:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
The adapted declarations and the changes are listed under "Sources" below; the license text is the
same Apache 2.0 text named above.
-/
import Mathlib

/-!
# Large deviation principles for families of measures

A large deviation principle, for measures `μ i` on a topological space, with the usual lower bound
on open sets and upper bound on closed sets. A function is *the rate function of* a family only
through `HasLDP`; the rate function takes values in `[0, ∞]` and is unique (`HasLDP.unique`).

## Main results

* `HasLDP`, `HasLDP.unique`, `HasLDP.iInf_eq_zero`: definition, uniqueness, and infimum `0` for
  probability measures.
* `HasLDP.eq_zero_of_frequently`: the rate vanishes at every point whose neighbourhoods keep a
  fixed amount of mass infinitely often, in particular at a point the measures concentrate on.
* `cramer_upper`, `cramer_lower`, `cramer_closed`: Cramér's upper bound for the mean of `n`
  independent copies of an integrable variable, valid for every `n ≥ 1`, with the rate defined as
  the Legendre transform of the cumulant generating function; `cramer_limsup` is the closed-set
  half of the principle. The open-set half, for variables with finite exponential moments, is
  `cramer_liminf` in `SKEFTHawking.LDP.CramerTheorem`.
* `cramerRate_mean`: that rate vanishes at the mean.
* `hasLDP_mean_gaussian`: the full principle for means of independent Gaussians, with rate
  `(x - m)² / (2v)`.

## Sources

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer 1998:
  §1.2 (definition), Theorem 2.2.3 (Cramér), Lemma 4.1.4 (uniqueness).
* Tau Ceti, https://github.com/TauCetiProject/TauCeti, commit
  `c564c6809e20ce0e993ffd41f1f2b6197a11b1ac`, directory `TauCeti/Probability/LargeDeviations/`.
  Adapted from it: `HasLDP`, `HasLDP.eventually_pos` and `mul_log_mono` (`Basic.lean` and its
  helper files; restated outside the module system),
  `HasLDP.le_of_hasLDP`, `HasLDP.unique` and `HasLDP.iInf_eq_zero` (`RateFunction.lean`; proofs
  reworked for this Mathlib version), the statement and lower bound of
  `hasLDP_mean_gaussian`, and `gaussian_low` (`Gaussian.lean`; reworked, helper lemmas inlined).
  `hasLaw_mean_gaussian` is a special case of a result there, with a different proof. The other declarations were written here.
  The subject is textbook and Tau Ceti covers more of it, including Cramér's upper bound without a
  moment assumption; the argument for integrable variables here is separate.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SKEFTHawking.LDP
variable {ι X : Type*} {l : Filter ι} {ε : ι → ℝ≥0}

/-- The family `μ i`, `i` along `l`, satisfies a **large deviation principle** with inverse speed `ε`
(so speed `1 / ε i`) and rate function `I`: `-inf_G I ≤ liminf ε i * log (μ i G)` for open `G`, and
`limsup ε i * log (μ i F) ≤ -inf_F I` for closed `F`, with `I` lower semicontinuous. It is meant for `ε → 0` along a nontrivial `l`; neither is
part of the definition, and the results below assume them where they are used. -/
structure HasLDP [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    (μ : ι → Measure X) (I : X → ℝ≥0∞) : Prop where
  lowerSemicontinuous : LowerSemicontinuous I
  lower_bound : ∀ G : Set X, IsOpen G →
    -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l
  upper_bound : ∀ F : Set X, IsClosed F →
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤
      -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal)

/-- `e * log` is monotone for a nonnegative real `e`. -/
theorem mul_log_mono (e : ℝ≥0) {a b : ℝ≥0∞} (h : a ≤ b) :
    ((e : ℝ) : EReal) * ENNReal.log a ≤ ((e : ℝ) : EReal) * ENNReal.log b :=
  mul_le_mul_of_nonneg_left (ENNReal.log_monotone h) (EReal.coe_nonneg.2 e.coe_nonneg)

/-- A real lower bound on `I` over `F` passes to the infimum, in `EReal`. -/
theorem coe_le_biInf {F : Set X} {I : X → ℝ≥0∞} {a : ℝ}
    (h : ∀ x ∈ F, (a : EReal) ≤ I x) : (a : EReal) ≤ ((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) := by
  rcases le_total a 0 with ha | ha
  · exact (EReal.coe_le_coe_iff.2 ha).trans (EReal.coe_ennreal_nonneg _)
  · have e : (a : EReal) = (ENNReal.ofReal a : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left ha]
    rw [e, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact le_iInf₂ fun x hx => EReal.coe_ennreal_le_coe_ennreal_iff.1 (e ▸ h x hx)

section general
variable [TopologicalSpace X] [MeasurableSpace X] {μ : ι → Measure X} {I J : X → ℝ≥0∞}

/-- The inverse speed is eventually positive: at inverse speed `0` the empty set would have
logarithmic mass `0` instead of `-∞`. -/
theorem HasLDP.eventually_pos (h : HasLDP l ε μ I) : ∀ᶠ i in l, 0 < ε i := by
  by_contra hc
  have hf : ∃ᶠ i in l, ε i = 0 := (not_eventually.1 hc).mono fun i hi => by simpa using hi
  have h2 : (0 : EReal) ≤ limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i ∅)) l :=
    le_limsup_of_frequently_le' (hf.mono fun i hi => by simp [hi])
  simpa using h2.trans (h.upper_bound ∅ isClosed_empty)

/-- One inequality of uniqueness. -/
theorem HasLDP.le_of_hasLDP [RegularSpace X] [l.NeBot] (hI : HasLDP l ε μ I)
    (hJ : HasLDP l ε μ J) (x : X) : J x ≤ I x := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  obtain ⟨C, hCx, hCc, hCJ⟩ := exists_mem_nhds_isClosed_subset
    ((hJ.lowerSemicontinuous.isOpen_preimage a).mem_nhds ha)
  have hrate : -(I x : EReal) ≤ -((⨅ y ∈ C, J y : ℝ≥0∞) : EReal) :=
    calc -(I x : EReal)
        ≤ -((⨅ y ∈ interior C, I y : ℝ≥0∞) : EReal) :=
          EReal.neg_le_neg_iff.2 <| EReal.coe_ennreal_le_coe_ennreal_iff.2 <|
            biInf_le _ (mem_interior_iff_mem_nhds.2 hCx)
      _ ≤ liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i (interior C))) l :=
          hI.lower_bound _ isOpen_interior
      _ ≤ liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i C)) l :=
          liminf_le_liminf (.of_forall fun i => mul_log_mono _ (measure_mono interior_subset))
      _ ≤ limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i C)) l := liminf_le_limsup
      _ ≤ _ := hJ.upper_bound _ hCc
  exact (le_iInf₂ fun y hy => (Set.mem_Ioi.1 (Set.mem_preimage.1 (hCJ hy))).le).trans
    (EReal.coe_ennreal_le_coe_ennreal_iff.1 (EReal.neg_le_neg_iff.1 hrate))

/-- **The rate function is unique** in a regular space: a family has at most one at a given speed. -/
theorem HasLDP.unique [RegularSpace X] [l.NeBot] (hI : HasLDP l ε μ I) (hJ : HasLDP l ε μ J) :
    I = J :=
  funext fun x => le_antisymm (hJ.le_of_hasLDP hI x) (hI.le_of_hasLDP hJ x)

/-- **The rate vanishes where mass persists.** If every neighbourhood of `m` has mass at least some
`c > 0` infinitely often, then `I m = 0`. -/
theorem HasLDP.eq_zero_of_frequently [RegularSpace X] (h : HasLDP l ε μ I) (hε : Tendsto ε l (𝓝 0))
    {m : X} (hm : ∀ C ∈ 𝓝 m, ∃ c : ℝ≥0∞, 0 < c ∧ ∃ᶠ i in l, c ≤ μ i C) : I m = 0 := by
  by_contra h0
  obtain ⟨a, ha0, ha⟩ := exists_between (pos_iff_ne_zero.2 h0)
  obtain ⟨C, hCx, hCc, hCI⟩ := exists_mem_nhds_isClosed_subset
    ((h.lowerSemicontinuous.isOpen_preimage a).mem_nhds ha)
  obtain ⟨c, hc, hf⟩ := hm C hCx
  -- a bounded-below mass has zero exponential rate
  have hc1 : min c 1 ≠ 0 := (lt_min hc one_pos).ne'
  have hct : min c 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hlim : Tendsto (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (min c 1)) l (𝓝 0) := by
    rw [ENNReal.log_pos_real hc1 hct]
    simp only [← EReal.coe_mul]
    have h1 := (NNReal.tendsto_coe.2 hε).mul_const (Real.log (min c 1).toReal)
    rw [NNReal.coe_zero, zero_mul] at h1
    exact (continuous_coe_real_ereal.tendsto _).comp h1
  have hsup : (0 : EReal) ≤ limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i C)) l := by
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨b', hb1, hb2⟩ := exists_between hb
    refine hb1.trans_le (le_limsup_of_frequently_le' ?_)
    exact (hf.and_eventually (hlim.eventually (lt_mem_nhds hb2))).mono fun i hi =>
      hi.2.le.trans (mul_log_mono _ ((min_le_left _ _).trans hi.1))
  have h1 := hsup.trans (h.upper_bound C hCc)
  have h2 : (a : EReal) ≤ ((⨅ x ∈ C, I x : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_iInf₂ fun y hy => (hCI hy).le)
  have h3 : (0 : EReal) < a := EReal.coe_ennreal_pos.2 ha0
  have h4 := h3.trans_le h2
  rw [EReal.le_neg, neg_zero] at h1
  exact absurd h1 (not_le.2 h4)

/-- For probability measures the rate function has infimum `0`. -/
theorem HasLDP.iInf_eq_zero [l.NeBot] (h : HasLDP l ε μ I)
    (hμ : ∀ᶠ i in l, IsProbabilityMeasure (μ i)) : ⨅ x, I x = 0 := by
  have hlim : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i univ)) l = 0 := by
    refine (limsup_congr ?_).trans (limsup_const (0 : EReal))
    filter_upwards [hμ] with i hi
    simp [measure_univ]
  have hinf : ((⨅ x ∈ (univ : Set X), I x : ℝ≥0∞) : EReal) ≤ 0 := by
    simpa [hlim] using h.upper_bound univ isClosed_univ
  simpa using le_antisymm hinf (EReal.coe_ennreal_nonneg _)

/-- If the measures converge to total mass on every neighbourhood of `m`, the rate vanishes at `m`:
the rate function vanishes at the limit of a law of large numbers. -/
theorem HasLDP.eq_zero_of_tendsto_one [RegularSpace X] [l.NeBot] (h : HasLDP l ε μ I)
    (hε : Tendsto ε l (𝓝 0)) {m : X} (hm : ∀ C ∈ 𝓝 m, Tendsto (fun i => μ i C) l (𝓝 1)) :
    I m = 0 :=
  h.eq_zero_of_frequently hε fun C hC => ⟨2⁻¹, by simp, (((hm C hC).eventually
    (lt_mem_nhds ENNReal.one_half_lt_one)).mono fun _ hi => hi.le).frequently⟩

end general


/-- The same for an extended real lower bound. -/
theorem coe_le_biInf' {F : Set X} {I : X → ℝ≥0∞} {a : EReal}
    (h : ∀ x ∈ F, a ≤ I x) : a ≤ ((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) :=
  EReal.ge_of_forall_gt_iff_ge.1 fun _ hz => coe_le_biInf fun x hx => hz.le.trans (h x hx)

open Real
section cramer
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The Cramér rate: Legendre transform of the cumulant generating function, in `EReal`,
with the supremum over the `t` where `exp (t X)` is integrable (elsewhere the cgf is `+∞`). -/
noncomputable def cramerRate (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) : EReal :=
  ⨆ t ∈ integrableExpSet X μ, ((t * x - cgf X μ t : ℝ) : EReal)

/-- Jensen: `t E[X] ≤ cgf t`. -/
theorem mul_mean_le_cgf [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) {t : ℝ}
    (ht : Integrable (fun ω => exp (t * X ω)) μ) : t * μ[X] ≤ cgf X μ t := by
  have h := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hX.const_mul t) ht
  rw [integral_const_mul] at h
  exact (Real.le_log_iff_exp_le (mgf_pos ht)).2 h

/-- Chernoff bound at every admissible `t` (either sign) for an iid sample mean. -/
theorem chernoff_all [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hme : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hint : Integrable (X 0) μ)
    {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : μ[X 0] ≤ x) {t : ℝ} (ht : t ∈ integrableExpSet (X 0) μ) :
    μ.real {ω | x ≤ (∑ i ∈ Finset.range n, X i ω) / n} ≤ exp (-(n * (t * x - cgf (X 0) μ t))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_total 0 t with h0 | h0
  · have hi : ∀ i, Integrable (fun ω => exp (t * X i ω)) μ := fun i =>
      ((hid i).comp (u := fun y => exp (t * y)) (by fun_prop)).integrable_iff.2 ht
    have hm : ∀ i, AEMeasurable (X i) μ := fun i => (hid i).aemeasurable_fst
    have hsum : Integrable (fun ω => exp (t * (∑ i ∈ Finset.range n, X i) ω)) μ :=
      hind.integrable_exp_mul_sum hme fun i _ => hi i
    have h := measure_ge_le_exp_cgf (μ := μ) (X := ∑ i ∈ Finset.range n, X i) (n * x) h0 hsum
    rw [hind.cgf_sum₀ hm fun i _ => hi i] at h
    have hc : ∀ i, cgf (X i) μ t = cgf (X 0) μ t := fun i => by
      simp only [cgf, mgf_congr_of_identDistrib _ _ (hid i)]
    simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_apply] at h
    have hs : {ω | x ≤ (∑ i ∈ Finset.range n, X i ω) / n} =
        {ω | n * x ≤ ∑ i ∈ Finset.range n, X i ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, le_div_iff₀ hn', mul_comm]
    rw [hs]; refine h.trans (le_of_eq ?_); congr 1; ring
  · have hj := mul_mean_le_cgf hint ht
    have : t * x ≤ t * μ[X 0] := mul_le_mul_of_nonpos_left hx h0
    refine measureReal_le_one.trans (one_le_exp ?_)
    nlinarith

/-- **Cramér upper bound, finite `n`, upper tail.** No limit, and no moment
condition beyond integrability. -/
theorem cramer_upper [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hme : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hint : Integrable (X 0) μ)
    {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : μ[X 0] ≤ x) :
    μ {ω | x ≤ (∑ i ∈ Finset.range n, X i ω) / n} ≤
      EReal.exp (-((n : EReal) * cramerRate (X 0) μ x)) := by
  set p := μ {ω | x ≤ (∑ i ∈ Finset.range n, X i ω) / n} with hp
  have hnE : (0 : EReal) < n := by exact_mod_cast hn
  have key : cramerRate (X 0) μ x ≤ (-ENNReal.log p) / (n : EReal) := by
    refine iSup₂_le fun t ht => ?_
    rw [EReal.le_div_iff_mul_le hnE (EReal.natCast_ne_top n)]
    have h := chernoff_all hind hme hid hint hn hx ht
    have h2 : p ≤ EReal.exp ((-(n * (t * x - cgf (X 0) μ t)) : ℝ) : EReal) := by
      rw [EReal.exp_coe, hp, ← ENNReal.ofReal_toReal (measure_ne_top μ {ω | x ≤ (∑ i ∈ Finset.range n, X i ω) / n})]
      exact ENNReal.ofReal_le_ofReal h
    have h3 : ENNReal.log p ≤ ((-(n * (t * x - cgf (X 0) μ t)) : ℝ) : EReal) := by
      simpa using ENNReal.log_monotone h2
    rw [EReal.le_neg]
    refine h3.trans (le_of_eq ?_)
    rw [EReal.coe_neg, mul_comm (n : ℝ), EReal.coe_mul]; rfl
  rw [EReal.le_div_iff_mul_le hnE (EReal.natCast_ne_top n), mul_comm] at key
  have := EReal.exp_monotone (EReal.le_neg_of_le_neg key)
  simpa using this

/-- The rate of a Gaussian of mean `m`, variance `v > 0` is `(x - m)² / (2 v)`. -/
theorem cramerRate_gaussian {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal m v) μ) (x : ℝ) :
    cramerRate X μ x = (((x - m) ^ 2 / (2 * v) : ℝ) : EReal) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hint : ∀ t, t ∈ integrableExpSet X μ := fun t => by
    have := integrable_exp_mul_gaussianReal (μ := m) (v := v) t
    rw [← hX.map_eq] at this
    exact this.comp_aemeasurable hX.aemeasurable
  apply le_antisymm
  · refine iSup₂_le fun t _ => ?_
    rw [cgf_gaussianReal hX t, EReal.coe_le_coe_iff, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - m - v * t)]
  · refine le_trans (le_of_eq ?_) (le_iSup₂_of_le ((x - m) / v) (hint _) le_rfl)
    rw [cgf_gaussianReal hX, EReal.coe_eq_coe_iff]; field_simp; ring

/-- Lower tail, by reflection. -/
theorem cramer_lower [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hme : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ≤ μ[X 0]) :
    μ {ω | (∑ i ∈ Finset.range n, X i ω) / n ≤ x} ≤
      EReal.exp (-((n : EReal) * cramerRate (-X 0) μ (-x))) := by
  have h := cramer_upper (X := fun i => -X i) (μ := μ)
    (hind.comp (fun _ y => -y) fun _ => measurable_neg) (fun i => (hme i).neg)
    (fun i => (hid i).comp measurable_neg) hint.neg hn (x := -x)
    (by simp only [Pi.neg_apply, integral_neg]; linarith)
  refine le_trans (le_of_eq ?_) h
  congr 1; ext ω
  simp [neg_div]

/-- iid Gaussian sample mean: explicit bound. -/
theorem gaussian_mean_tail [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun X μ) (hme : ∀ i, Measurable (X i))
    (hX : ∀ i, HasLaw (X i) (gaussianReal m v) μ) {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : m ≤ x) :
    μ {ω | x ≤ (∑ i ∈ Finset.range n, X i ω) / n} ≤
      ENNReal.ofReal (exp (-(n * ((x - m) ^ 2 / (2 * v))))) := by
  have hm : μ[X 0] = m := by rw [(hX 0).integral_eq, integral_id_gaussianReal]
  have hi : Integrable (X 0) μ := (hX 0).hasGaussianLaw.integrable
  have h := cramer_upper hind hme (fun i => ⟨(hX i).aemeasurable, (hX 0).aemeasurable,
    (hX i).map_eq.trans (hX 0).map_eq.symm⟩) hi hn (hm.le.trans hx)
  rw [cramerRate_gaussian hv (hX 0)] at h
  refine h.trans (le_of_eq ?_)
  rw [← EReal.exp_coe]; congr 1


/-- Reflecting the variable and the point leaves the Cramér rate unchanged. -/
theorem cramerRate_neg (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    cramerRate (-X) μ (-x) = cramerRate X μ x := by
  have hset (t : ℝ) : t ∈ integrableExpSet (-X) μ ↔ -t ∈ integrableExpSet X μ := by
    simp [integrableExpSet]
  apply le_antisymm
  · refine iSup₂_le fun t ht => le_iSup₂_of_le (-t) ((hset t).1 ht) (le_of_eq ?_)
    rw [cgf_neg]; congr 1; ring
  · refine iSup₂_le fun t ht => le_iSup₂_of_le (-t) ((hset _).2 (by simpa using ht)) (le_of_eq ?_)
    rw [cgf_neg]; congr 1; ring_nf

/-- The Cramér rate is nonnegative (take `t = 0`). -/
theorem cramerRate_nonneg [IsProbabilityMeasure μ] (X : Ω → ℝ) (x : ℝ) : 0 ≤ cramerRate X μ x :=
  le_iSup₂_of_le 0 (by simp [integrableExpSet]) (by simp)

/-- **The Cramér rate vanishes at the mean**, by Jensen's inequality. -/
theorem cramerRate_mean [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) :
    cramerRate X μ (μ[X]) = 0 :=
  le_antisymm (iSup₂_le fun t ht => by
    exact_mod_cast sub_nonpos.2 (mul_mean_le_cgf hX ht)) (cramerRate_nonneg X _)

/-- Two one-sided tail bounds, at the points of a closed set `F`, bound the mass of `F`. -/
theorem measure_closed_le_two_mul {ν : Measure ℝ} {F : Set ℝ} (hF : IsClosed F) (m : ℝ) {b : ℝ≥0∞}
    (hup : ∀ x ∈ F, m ≤ x → ν (Ici x) ≤ b) (hlow : ∀ x ∈ F, x ≤ m → ν (Iic x) ≤ b) :
    ν F ≤ 2 * b := by
  have h1 : ν (F ∩ Ici m) ≤ b := by
    rcases (F ∩ Ici m).eq_empty_or_nonempty with h | h
    · simp [h]
    have hb : BddBelow (F ∩ Ici m) := ⟨m, fun x hx => hx.2⟩
    have hmem := (hF.inter isClosed_Ici).csInf_mem h hb
    exact (measure_mono fun x hx => csInf_le hb hx).trans (hup _ hmem.1 hmem.2)
  have h2 : ν (F ∩ Iic m) ≤ b := by
    rcases (F ∩ Iic m).eq_empty_or_nonempty with h | h
    · simp [h]
    have hb : BddAbove (F ∩ Iic m) := ⟨m, fun x hx => hx.2⟩
    have hmem := (hF.inter isClosed_Iic).csSup_mem h hb
    exact (measure_mono fun x hx => le_csSup hb hx).trans (hlow _ hmem.1 hmem.2)
  calc ν F ≤ ν (F ∩ Ici m ∪ F ∩ Iic m) := measure_mono fun x hx => by
        rcases le_total m x with h | h
        exacts [.inl ⟨hx, h⟩, .inr ⟨hx, h⟩]
    _ ≤ b + b := (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = 2 * b := (two_mul b).symm

/-- **Cramér upper bound for closed sets, at every `n ≥ 1`**: if the rate is at least `a` on the closed
set `F`, the mean of `n` copies lies in `F` with probability at most `2 exp (-n a)`. -/
theorem cramer_closed [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hme : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) {n : ℕ} (hn : 0 < n) {F : Set ℝ} (hF : IsClosed F) {a : EReal}
    (ha : ∀ x ∈ F, a ≤ cramerRate (X 0) μ x) :
    μ.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) F ≤ 2 * EReal.exp (-((n : EReal) * a)) := by
  have hm : Measurable fun ω => (∑ i ∈ Finset.range n, X i ω) / n :=
    (Finset.measurable_fun_sum _ fun i _ => hme i).div_const _
  have hmono (x : ℝ) (hx : x ∈ F) : EReal.exp (-((n : EReal) * cramerRate (X 0) μ x)) ≤
      EReal.exp (-((n : EReal) * a)) :=
    EReal.exp_monotone (EReal.neg_le_neg_iff.2
      (mul_le_mul_of_nonneg_left (ha x hx) (by exact_mod_cast n.zero_le)))
  refine measure_closed_le_two_mul hF (μ[X 0]) (fun x hx h => ?_) fun x hx h => ?_
  · rw [Measure.map_apply hm measurableSet_Ici]
    exact (cramer_upper hind hme hid hint hn h).trans (hmono x hx)
  · rw [Measure.map_apply hm measurableSet_Iic]
    refine (cramer_lower hind hme hid hint hn h).trans ?_
    rw [cramerRate_neg]; exact hmono x hx

/-- Bounds `ν n F ≤ 2 exp (-n a)` for all real `a ≤ I` on `F` give the closed-set upper bound. -/
theorem limsup_le_of_two_mul_exp {ν : ℕ → Measure ℝ} {I : ℝ → ℝ≥0∞} {F : Set ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ a : ℝ, (∀ x ∈ F, (a : EReal) ≤ I x) →
      ν n F ≤ 2 * EReal.exp (-((n : EReal) * a))) :
    limsup (fun n : ℕ => ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (ν n F)) atTop ≤
      -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) := by
  rw [EReal.le_neg]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  rw [EReal.le_neg]
  have hzF : ∀ x ∈ F, (z : EReal) ≤ I x := fun x hx =>
    hz.le.trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hx))
  have hlim : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log 2 - z : ℝ) : EReal)) atTop
      (𝓝 ((-z : ℝ) : EReal)) := by
    have h1 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log 2) |>.sub_const z
    rw [zero_mul, zero_sub] at h1
    exact (continuous_coe_real_ereal.tendsto _).comp h1
  rw [← EReal.coe_neg, ← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (mul_log_mono _ (h n hn z hzF)).trans (le_of_eq ?_)
  have e2 : ENNReal.log 2 = ((Real.log 2 : ℝ) : EReal) := by
    simpa using ENNReal.log_ofReal_of_pos (x := 2) two_pos
  have e3 : -((n : EReal) * (z : EReal)) = ((-(n * z) : ℝ) : EReal) := by
    rw [EReal.coe_neg, EReal.coe_mul]; rfl
  rw [ENNReal.log_mul_add, EReal.log_exp, e2, e3, ← EReal.coe_add, ← EReal.coe_mul,
    EReal.coe_eq_coe_iff, NNReal.coe_inv, NNReal.coe_natCast]
  field_simp
  ring

/-- **The closed-set half of the large deviation principle in Cramér's theorem**, for integrable
independent copies. -/
theorem cramer_limsup [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hme : ∀ i, Measurable (X i)) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) {F : Set ℝ} (hF : IsClosed F) :
    limsup (fun n : ℕ => ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (μ.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) F)) atTop ≤
      -((⨅ x ∈ F, (cramerRate (X 0) μ x).toENNReal : ℝ≥0∞) : EReal) :=
  limsup_le_of_two_mul_exp fun _ hn _ ha => cramer_closed hind hme hid hint hn hF fun x hx =>
    (ha x hx).trans_eq (EReal.coe_toENNReal (cramerRate_nonneg _ _))
end cramer

section gaussian
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The mean of `n ≥ 1` independent Gaussians of mean `m` and variance `v` has law
`gaussianReal m (v / n)`. -/
theorem hasLaw_mean_gaussian {Y : ℕ → Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal m v) P) {n : ℕ} (hn : 0 < n) :
    P.map (fun ω => (∑ i ∈ Finset.range n, Y i ω) / n) = gaussianReal m ((n : ℝ≥0)⁻¹ * v) := by
  have hP := hind.isProbabilityMeasure
  have hsum : ∀ k : ℕ, HasLaw (fun ω => ∑ i ∈ Finset.range k, Y i ω)
      (gaussianReal (k * m) (k * v)) P := by
    intro k
    induction k with
    | zero => exact ⟨by fun_prop, by simp⟩
    | succ k ih =>
      have hi : IndepFun (∑ i ∈ Finset.range k, Y i) (Y k) P :=
        hind.indepFun_finsetSum_of_notMem₀ (fun i => (hY i).aemeasurable) (by simp)
      have e : (fun ω => ∑ i ∈ Finset.range k, Y i ω) = ∑ i ∈ Finset.range k, Y i := by
        ext; simp
      rw [e] at ih
      have h := gaussianReal_add_gaussianReal_of_indepFun hi ih (hY k)
      have e' : (fun ω => ∑ i ∈ Finset.range (k + 1), Y i ω) =
          (∑ i ∈ Finset.range k, Y i) + Y k := by
        ext; simp [Finset.sum_range_succ]
      refine ⟨?_, ?_⟩
      · rw [e']; exact ih.aemeasurable.add (hY k).aemeasurable
      · rw [e', h]; congr 1 <;> push_cast <;> ring
  rw [(gaussianReal_div_const (hsum n) n).map_eq]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  congr 1
  · field_simp
  · ext; push_cast; field_simp

/-- Gaussian lower bound on an interval of radius `δ`. -/
theorem gaussian_low {l : Filter ι} {ε : ι → ℝ≥0} [l.NeBot] (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < ε i) {x δ : ℝ} (hδ : 0 < δ) :
    ((-((|x - m| + δ) ^ 2 / (2 * v)) : ℝ) : EReal) ≤
      liminf (fun i => ((ε i : ℝ) : EReal) *
        ENNReal.log (gaussianReal m (ε i * v) (Icc (x - δ) (x + δ)))) l := by
  have hv' : (0 : ℝ) < v := by positivity
  let g : ℝ → ℝ := fun e => e * Real.log (2 * δ) - e * Real.log (2 * π * v) / 2 -
    e * Real.log e / 2 - (|x - m| + δ) ^ 2 / (2 * v)
  have hg : Continuous g := by
    have := Real.continuous_mul_log
    fun_prop
  have hlim : Tendsto (fun i => ((g (ε i) : ℝ) : EReal)) l
      (𝓝 ((-((|x - m| + δ) ^ 2 / (2 * v)) : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have h := (hg.tendsto 0).comp (NNReal.tendsto_coe.2 hε)
    have h0 : g 0 = -((|x - m| + δ) ^ 2 / (2 * v)) := by simp [g]
    rwa [h0] at h
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hpos] with i hi
  have hi' : (0 : ℝ) < ε i := NNReal.coe_pos.2 hi
  have hvar : ε i * v ≠ 0 := mul_ne_zero hi.ne' hv
  set c : ℝ := (√(2 * π * (ε i * v : ℝ≥0)))⁻¹ *
    Real.exp (-(|x - m| + δ) ^ 2 / (2 * (ε i * v : ℝ≥0))) with hc
  have hvar' : (0 : ℝ) < (ε i * v : ℝ≥0) := by positivity
  have hc0 : 0 < c := by positivity
  have hmass : ENNReal.ofReal (c * (2 * δ)) ≤ gaussianReal m (ε i * v) (Icc (x - δ) (x + δ)) := by
    rw [gaussianReal_apply _ hvar, ENNReal.ofReal_mul hc0.le,
      show ENNReal.ofReal (2 * δ) = volume (Icc (x - δ) (x + δ)) by
        rw [Real.volume_Icc]; congr 1; ring, ← setLIntegral_const]
    refine setLIntegral_mono (measurable_gaussianPDF _ _) fun y hy => ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, hc]
    have hy' : |y - m| ≤ |x - m| + δ := by
      have h1 : |y - x| ≤ δ := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      calc |y - m| ≤ |y - x| + |x - m| := abs_sub_le y x m
        _ ≤ _ := by linarith
    have h2 : (y - m) ^ 2 ≤ (|x - m| + δ) ^ 2 := by
      rw [← sq_abs (y - m)]; exact pow_le_pow_left₀ (abs_nonneg _) hy' 2
    gcongr
  refine le_trans (le_of_eq ?_) (mul_log_mono (ε i) hmass)
  rw [ENNReal.log_ofReal_of_pos (by positivity), ← EReal.coe_mul, EReal.coe_eq_coe_iff,
    Real.log_mul hc0.ne' (by positivity), hc, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp, NNReal.coe_mul,
    show 2 * π * ((ε i : ℝ) * v) = (2 * π * v) * ε i by ring,
    Real.log_mul (by positivity) hi'.ne']
  simp only [g]
  field_simp
  ring

/-- **Large deviation principle for Gaussian means**: speed `n` and rate `(x - m)² / (2v)`. -/
theorem hasLDP_mean_gaussian {Y : ℕ → Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hind : iIndepFun Y P) (hY : ∀ i, HasLaw (Y i) (gaussianReal m v) P) :
    HasLDP atTop (fun n : ℕ => (n : ℝ≥0)⁻¹)
      (fun n => P.map fun ω => (∑ i ∈ Finset.range n, Y i ω) / n)
      (fun x => ENNReal.ofReal ((x - m) ^ 2 / (2 * v))) := by
  have hP := hind.isProbabilityMeasure
  have hcont : Continuous fun x : ℝ => ENNReal.ofReal ((x - m) ^ 2 / (2 * v)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  -- a measurable copy, to which the Cramér bound applies
  obtain ⟨Ω', mΩ', P', Z, hme, hZ, hindZ, hP'⟩ := exists_iid ℕ (gaussianReal m v)
  have hrate (x : ℝ) : cramerRate (Z 0) P' x =
      (ENNReal.ofReal ((x - m) ^ 2 / (2 * v)) : EReal) := by
    rw [cramerRate_gaussian hv (hZ 0), EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ≥0)⁻¹ :=
    (eventually_gt_atTop 0).mono fun n hn => by positivity
  refine ⟨hcont.lowerSemicontinuous, fun G hG => ?_, fun F hF => ?_⟩
  · have hlaw : liminf (fun n : ℕ => ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (P.map (fun ω => (∑ i ∈ Finset.range n, Y i ω) / n) G)) atTop =
        liminf (fun n : ℕ => ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (gaussianReal m ((n : ℝ≥0)⁻¹ * v) G)) atTop :=
      liminf_congr ((eventually_gt_atTop 0).mono fun n hn => by
        rw [hasLaw_mean_gaussian hind hY hn])
    rw [hlaw, EReal.neg_le]
    refine coe_le_biInf' fun x hx => ?_
    rw [EReal.neg_le]
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (hG.mem_nhds hx)
    have hlim : Tendsto (fun δ : ℝ => ((-((|x - m| + δ) ^ 2 / (2 * v)) : ℝ) : EReal)) (𝓝[>] 0)
        (𝓝 ((-((x - m) ^ 2 / (2 * v)) : ℝ) : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto _).comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      have : Continuous fun δ : ℝ => -((|x - m| + δ) ^ 2 / (2 * v)) := by fun_prop
      simpa [sq_abs] using this.tendsto 0
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_neg]
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    refine (gaussian_low m hv tendsto_inv_atTop_nhds_zero_nat hpos hδ.1).trans
      (liminf_le_liminf (.of_forall fun n => mul_log_mono _ (measure_mono ?_)))
    rw [← Real.closedBall_eq_Icc]
    exact (Metric.closedBall_subset_ball hδ.2).trans hball
  · refine limsup_le_of_two_mul_exp fun n hn a ha => ?_
    rw [hasLaw_mean_gaussian hind hY hn, ← hasLaw_mean_gaussian hindZ hZ hn]
    exact cramer_closed hindZ hme (fun i => ⟨(hZ i).aemeasurable, (hZ 0).aemeasurable,
      (hZ i).map_eq.trans (hZ 0).map_eq.symm⟩) (hZ 0).hasGaussianLaw.integrable hn hF
      fun x hx => (ha x hx).trans_eq (hrate x).symm
end gaussian

end SKEFTHawking.LDP
