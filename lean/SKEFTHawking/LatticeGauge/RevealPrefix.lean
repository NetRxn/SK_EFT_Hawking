import SKEFTHawking.LatticeGauge.CoarseWilson

/-!
# Fixed-length prefixes for all-good reveals

Each sign mismatch forces a simple marked walk of a prescribed length. Joint
rarity for this one length suffices, without independence or a sum over escape
times. The finite Wilson estimate assumes resampling and the conditional reveals.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SKEFTHawking.LatticeGauge.CoarseWilson

open WilsonSlab
open GaussianField (FinLatticeSites)

variable {S : Finset Site} {N d k a n : ℕ} {W : Type*} [MeasurableSpace W] {ρ : ℝ}

/-- Descent from an interior mark yields a prefix with exactly `k + 1` distinct marks. -/
theorem marked_prefix {D : Site → Prop} {rank : Site → ℕ}
    (step : ∀ u, D u → radius u < d → ∃ v ∈ neighbors u, D v ∧ rank v < rank u)
    {x : Site} (hx : D x) (hs : x ∈ S) (hr : radius x + k ≤ d) :
    ∃ l ∈ walks S k, l.toFinset.card = k + 1 ∧ ∀ y ∈ l, D y := by
  suffices h : ∃ l ∈ walks S k, l.Nodup ∧ l.length = k + 1 ∧
      ∀ y ∈ l, D y ∧ rank y ≤ rank x by
    obtain ⟨l, hl, hn, he, hm⟩ := h
    exact ⟨l, hl, (List.toFinset_card_of_nodup hn).trans he, fun y hy ↦ (hm y hy).1⟩
  induction k generalizing x S with
  | zero =>
    exact ⟨[x], Finset.mem_image.mpr ⟨x, hs, rfl⟩, by simp, rfl, by simpa using hx⟩
  | succ k ih =>
    obtain ⟨v, hv, hm, ht⟩ := step x hx (by omega)
    have hdist : radius v ≤ radius x + 1 := by
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [radius] <;> omega
    obtain ⟨l, hl, hn, he, hy⟩ := ih hm hv (by omega)
    have hnot : x ∉ l := fun h ↦ ht.not_ge (hy x h).2
    refine ⟨x :: l, Finset.mem_biUnion.mpr ⟨x, hs, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩,
      List.nodup_cons.mpr ⟨hnot, hn⟩, by simp [he], ?_⟩
    intro y h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hx, le_rfl⟩
    · exact ⟨(hy y h).1, (hy y h).2.trans ht.le⟩

/-- All sites are good. Only the cardinality of the starts and the available depth enter. -/
theorem Reveal.odd_prefix {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
    {ν : Measure Z} {Y : Z → unitary (Matrix ι ι ℂ)}
    (c : Reveal W ν Y S N d (fun _ ↦ True) ρ)
    (hY : StronglyMeasurable fun z ↦ (Y z : Matrix ι ι ℂ))
    (hρ : 0 ≤ ρ) (hs : ∀ x ∈ S, radius x ≤ a) (hd : a + k ≤ d) :
    OddBound ν Y (S.card * ρ * (8 * ρ) ^ k) := by
  classical
  have : IsProbabilityMeasure c.law := c.prob
  let P := (walks S k).filter fun l ↦ l.toFinset.card = k + 1
  let E := fun p : ↥P ↦ ⋂ i ∈ p.val.toFinset, c.marked i
  refine odd_of_coupling c.first c.second hY (E := ⋃ p, E p) ?_ ?_ ?_
  · exact MeasurableSet.iUnion fun p ↦
      p.val.toFinset.measurableSet_biInter fun i _ ↦ c.measurable i
  · filter_upwards [c.start, c.step] with w hstart hstep
    intro hw
    by_contra h
    obtain ⟨u, hu, hm, _⟩ := hstart h
    obtain ⟨l, hl, hc, hy⟩ := marked_prefix (D := fun v ↦ w ∈ c.marked v)
      (rank := c.rank w) hstep hm hu ((Nat.add_le_add_right (hs u hu) k).trans hd)
    exact hw (Set.mem_iUnion.mpr ⟨⟨l, Finset.mem_filter.mpr ⟨hl, hc⟩⟩,
      Set.mem_iInter₂.mpr fun i hi ↦ hy i (List.mem_toFinset.mp hi)⟩)
  · have hc : P.card ≤ S.card * 8 ^ k :=
      (Finset.card_filter_le _ _).trans (walks_card S k)
    calc
      _ ≤ ∑ p : ↥P, c.law.real (E p) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _p : ↥P, ρ ^ (k + 1) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        simpa only [(Finset.mem_filter.mp p.property).2] using
          c.rare p.val.toFinset (fun _ _ ↦ trivial)
      _ = P.card * ρ ^ (k + 1) := by simp
      _ ≤ (S.card * (8 : ℝ) ^ k) * ρ ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := by rw [mul_pow, pow_succ]; ring

variable {L : ℕ} [Fintype (LatticeLink 3 L)] {o : FinLatticeSites 3 L} {R : ℕ}

/-- Resampling data with conditional reveals in which every site is good. -/
structure PrefixData (W : Type*) [MeasurableSpace W] (μ : Measure (Field L))
    (o : FinLatticeSites 3 L) (R n d : ℕ) (S : Finset Site) (ρ : ℝ) where
  κ : Fin n → Kernel (Field L) (Field L)
  markov : ∀ j, IsMarkovKernel (κ j)
  resample : Resamples μ o κ
  N : ℕ
  reveal : ∀ᵐ H ∂μ, ∀ j, ∀ᵐ z ∂κ j H, Nonempty (Reveal W
    (condExpKernel (κ j H) (exterior o j.val R).val z) (link (vertical o j.val (0, 0)))
    S N d (fun _ ↦ True) ρ)

/-- A uniform conditional prefix estimate gives a product bound on the actual loop. -/
theorem PrefixData.bound {μ : Measure (Field L)} [IsProbabilityMeasure μ]
    (t : PrefixData W μ o R n d S ρ) (hR : 2 * R ≤ L) (hn : n ≤ L)
    (hρ : 0 ≤ ρ) (hs : ∀ x ∈ S, radius x ≤ a) (hd : a + k ≤ d) :
    |∫ H, loop o R n H ∂μ| ≤ (S.card * ρ * (8 * ρ) ^ k) ^ n := by
  have : ∀ j, IsMarkovKernel (t.κ j) := t.markov
  have hm (l : LatticeLink 3 L) :
      StronglyMeasurable fun z ↦ (link l z : Matrix (Fin 2) (Fin 2) ℂ) :=
    (show Continuous (fun z : Field L ↦ (z l).val) from
      continuous_subtypeVal.comp (continuous_apply l)).stronglyMeasurable
  rw [t.resample _ (continuous_loop o R n)]
  simp_rw [refresh_loop o R hn]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := (S.card * ρ * (8 * ρ) ^ k) ^ n) ?_).trans
    (by simp)
  filter_upwards [t.reveal] with H hH
  rw [Real.norm_eq_abs]
  refine (abs_wilson_le (fun j ↦ t.κ j H) (fun j ↦ link (vertical o j.val (R, 0)))
    (fun j ↦ link (vertical o j.val (0, 0))) (star (across o n R H)) (across o 0 R H)
    (fun _ ↦ hm _) (fun _ ↦ hm _) (fun _ ↦ S.card * ρ * (8 * ρ) ^ k)
    (fun _ ↦ by positivity) ?_).trans (by simp)
  intro j M
  refine slab_le _ _ _ (exterior o j.val R) (visible o j.val hR) (hm _) ?_ M
  filter_upwards [hH j] with z hz
  exact hz.some.odd_prefix (hm _) hρ hs hd

/-- Empty bad events give the original transmission interface at its prescribed threshold. -/
def PrefixData.toTransmission {μ : Measure (Field L)} [IsProbabilityMeasure μ]
    (t : PrefixData W μ o R n d S ρ) (hρ : 0 ≤ ρ) (hq : ρ ≤ 1 / 16)
    (hc : S.card ≤ 16) (hs : ∀ x ∈ S, radius x ≤ a) : Transmission W μ o R n d a where
  κ := t.κ
  markov := t.markov
  resample := t.resample
  starts := S
  size := hc
  near := hs
  N := t.N
  bad := fun _ ↦ ∅
  measurable := fun _ ↦ MeasurableSet.empty
  joint := by
    intro u
    rcases u.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have he : (⋂ _i ∈ u, (∅ : Set (Field L))) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ Set.mem_iInter₂.mp h i hi
      rw [he, measureReal_empty]
      positivity
  reveal := by
    filter_upwards [t.reveal] with H hH
    intro j
    filter_upwards [hH j] with z hz
    obtain ⟨c⟩ := hz
    exact ⟨{ c with rare := fun u _ ↦
        (c.rare u (fun _ _ ↦ trivial)).trans (pow_le_pow_left₀ hρ hq u.card) }⟩

/-- Uniform rate from the height bound at width one and the prefix bound beyond it. -/
def prefixRate (βv ρ : ℝ) : ℝ :=
  min (1 - bias (16 * βv)) ((1 - 8 * ρ) / 2)

theorem prefixRate_pos (βv : ℝ) (h : 8 * ρ < 1) : 0 < prefixRate βv ρ := by
  refine lt_min (sub_pos.mpr ?_) (by linarith)
  rw [bias, div_lt_iff₀ (by positivity)]
  linarith

/-- At width `m + 2`, at most eight starts give an exponent of `m + 1`.
The exponential envelope works even when the rarity parameter vanishes. -/
theorem PrefixData.exp_bound {μ : Measure (Field L)} [IsProbabilityMeasure μ]
    (t : PrefixData W μ o R n (R - 1) S ρ) (hr : 2 ≤ R) (hR : 2 * R ≤ L) (hn : n ≤ L)
    (hρ : 0 ≤ ρ) (hq : 8 * ρ < 1) (hc : S.card ≤ 8) (hs : ∀ x ∈ S, radius x ≤ 1) :
    |∫ H, loop o R n H ∂μ| ≤ Real.exp (-((1 - 8 * ρ) / 2) * R * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  refine (t.bound hR hn hρ hs (k := m) (by omega)).trans ?_
  rw [mul_comm _ (n : ℝ), Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (8 * ρ) ^ (m + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hρ) (by positivity)
    _ ≤ Real.exp ((m + 1 : ℕ) * (8 * ρ - 1)) := by
      rw [Real.exp_natCast_mul]
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp (8 * ρ - 1)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hq.le)]

/-- Conditional finite anisotropic area estimate. Only widths at least two require
resampling and all-good reveals. No existence of these data is asserted here. -/
theorem prefix_area_law [NeZero L] (βh : ℝ) {βv : ℝ} (hv : 0 ≤ βv)
    (hr : 0 < R) (hR : 2 * R ≤ L) (hn : n ≤ L) (hρ : 0 ≤ ρ) (hq : 8 * ρ < 1)
    (large : 2 ≤ R → ∃ T : Finset Site, T.card ≤ 8 ∧ (∀ x ∈ T, radius x ≤ 1) ∧
      Nonempty (PrefixData W (gaugeLaw L βh βv) o R n (R - 1) T ρ)) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ Real.exp (-prefixRate βv ρ * R * n) := by
  by_cases h : 2 ≤ R
  · obtain ⟨T, hc, hs, ⟨t⟩⟩ := large h
    refine (t.exp_bound h hR hn hρ hq hc hs).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity))
      (by positivity)
  have he : R = 1 := by omega
  subst R
  refine (height_bound βh hv o hr hR hn).trans ?_
  rw [Nat.cast_one, mul_one, mul_comm _ (n : ℝ), Real.exp_natCast_mul]
  have hb : 0 ≤ bias (16 * βv) := by
    have hh := Real.one_le_exp_iff.mpr (show 0 ≤ 16 * βv by positivity)
    exact div_nonneg (sub_nonneg.mpr hh) (by positivity)
  apply pow_le_pow_left₀ hb
  have hl : prefixRate βv ρ ≤ 1 - bias (16 * βv) := min_le_left _ _
  linarith [Real.add_one_le_exp (-prefixRate βv ρ)]

end SKEFTHawking.LatticeGauge.CoarseWilson
