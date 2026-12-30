import SKEFTHawking.LatticeGauge.CompactGroupStrongCouplingDecay

/-!
# Antipodal single-link influence

A cap estimate for opposite exponential tilts, applied to the target marginal of the
unfixed finite Wilson specification. Each neighbor has its own pair of boundaries.
The five remaining incident plaquettes cancel using the matrices I, R, R⁻¹, I, −I
with R + R⁻¹ = −I. The lower bound is one-sided and gives no sharp threshold.
This concerns worst-case single-link total variation only.
-/

open MeasureTheory Filter Finset
open SKEFTHawking.MarkovSemigroups

noncomputable section

namespace SKEFTHawking.LatticeGauge.Antipodal

variable {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S]
  [CompactSpace S] (μ : Measure S) [IsProbabilityMeasure μ] {u : S → ℝ}

/-- The normalized exponential tilt is a probability for every real field strength. -/
theorem tilt_prob (hu : Continuous u) (k : ℝ) :
    IsProbabilityMeasure (μ.tilted fun q ↦ k * u q) :=
  isProbabilityMeasure_tilted
    ((Real.continuous_exp.comp (continuous_const.mul hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- Actual event-supremum TV of the two normalized laws. -/
def separation (hu : Continuous u) (k : ℝ) : ℝ :=
  letI := tilt_prob μ hu k
  letI := tilt_prob μ hu (-k)
  MarkovSemigroups.tvDist (μ.tilted fun q ↦ k * u q) (μ.tilted fun q ↦ -k * u q)

variable [μ.IsOpenPosMeasure]

/-- Wrong-side probability is controlled by the mass of a single positive cap. -/
lemma wrong_side (hu : Continuous u) (hp : ∃ q, 1 / 2 < u q) {k : ℝ} (hk : 0 ≤ k)
    {A : Set S} (hA : MeasurableSet A) (hs : ∀ q ∈ A, u q ≤ 0) :
    (μ.tilted fun q ↦ k * u q).real A ≤
      Real.exp (-(k * (1 / 2))) / μ.real {q | 1 / 2 < u q} := by
  let B := {q | 1 / 2 < u q}
  have hb : IsOpen B := isOpen_lt continuous_const hu
  have hm : 0 < μ.real B :=
    ENNReal.toReal_pos (hb.measure_pos μ hp).ne' (measure_ne_top _ _)
  let f := fun q ↦ Real.exp (k * u q)
  have hi : Integrable f μ :=
    (Real.continuous_exp.comp (continuous_const.mul hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hl : Real.exp (k * (1 / 2)) * μ.real B ≤ ∫ q, f q ∂μ := by
    refine le_trans (setIntegral_ge_of_const_le_real hb.measurableSet (measure_ne_top _ _)
      (fun q hq ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hq) hk))
      hi.integrableOn) ?_
    exact setIntegral_le_integral hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hZ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hm) hl
  have hn : (∫ q in A, f q ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫ _ in A, (1 : ℝ) ∂μ := setIntegral_mono_on hi.integrableOn
        (integrable_const _) hA fun q hq ↦ Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hk (hs q hq))
      _ ≤ ∫ _, (1 : ℝ) ∂μ := setIntegral_le_integral (integrable_const _)
        (ae_of_all _ fun _ ↦ zero_le_one)
      _ = 1 := by simp
  rw [measureReal_def, tilted_apply_eq_ofReal_integral, integral_div,
    ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hZ.le),
    Real.exp_neg, ← one_div, div_div]
  exact div_le_div₀ zero_le_one hn (mul_pos (Real.exp_pos _) hm) hl

/-- The two tails vanish without requiring reflection symmetry or a density formula. -/
theorem separation_tendsto (hu : Continuous u)
    (hp : ∃ q, 1 / 2 < u q) (hm : ∃ q, 1 / 2 < -u q) :
    Tendsto (separation μ hu) atTop (nhds 1) := by
  let A := {q | 0 ≤ u q}
  have hA : MeasurableSet A := measurableSet_le measurable_const hu.measurable
  have he : Tendsto (fun k : ℝ ↦ Real.exp (-(k * (1 / 2)))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (he.div_const (μ.real {q | 1 / 2 < u q}))).sub
    (he.div_const (μ.real {q | 1 / 2 < -u q}))
  simp only [zero_div, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with k hk
    let := tilt_prob μ hu k
    let := tilt_prob μ hu (-k)
    have h₁ := wrong_side μ hu hp hk hA.compl (fun q hq ↦ le_of_not_ge hq)
    rw [probReal_compl_eq_one_sub hA] at h₁
    have h₂ := wrong_side μ (u := fun q ↦ -u q) hu.neg hm hk hA
      (fun q hq ↦ neg_nonpos.mpr hq)
    simp only [show ∀ q, k * -u q = -k * u q from fun q ↦ by rw [neg_mul, mul_neg]] at h₂
    refine le_trans ?_ (abs_toReal_sub_le_tvDist (μ.tilted fun q ↦ k * u q)
      (μ.tilted fun q ↦ -k * u q) A hA)
    apply le_trans _ (le_abs_self _)
    exact sub_le_sub (sub_le_comm.mp h₁) h₂
  · filter_upwards with k
    let := tilt_prob μ hu k
    let := tilt_prob μ hu (-k)
    exact tvDist_le_one _ _

section Wilson

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [HasHaarProbability G]
  {n d N : ℕ} [HasGaugeTrace G n] [Fintype (LatticeLink d N)]
  {P : Finset (LatticePlaquette d N)} {β : ℝ}

/-- Project the glued Wilson conditional to the updated link. A boundary-dependent
positive prefactor cancels against the partition function. -/
theorem singleton_tilt (x : LatticeLink d N) (σ : GaugeConnection G d N)
    (hw : Measurable (fun U ↦ boltzmannWeight G n d N β U P))
    {f : G → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 < c)
    (hwσ : ∀ U, gibbsConditionalWeight G n d N P β {x} σ U = c * Real.exp (f (U x))) :
    marginalAtSite (gibbsCondMeasure G n d N P β {x} σ) x = (haarG G).tilted f := by
  let π : GaugeConnection G d N → G := fun U ↦ U x
  have hπ : Measurable π := measurable_pi_apply x
  have hmap : (productHaar G d N).map π = haarG G :=
    (measurePreserving_eval (fun _ : LatticeLink d N ↦ haarG G) x).map_eq
  have he : Measurable (fun q ↦ Real.exp (f q)) := (Real.continuous_exp.comp hf).measurable
  have hZ : gibbsConditionalZ G n d N P β {x} σ =
      c * ∫ q, Real.exp (f q) ∂haarG G := by
    unfold gibbsConditionalZ
    simp_rw [hwσ]
    rw [integral_const_mul]
    conv_rhs => rw [← hmap, integral_map hπ.aemeasurable he.aestronglyMeasurable]
    rfl
  let glue := fun U ↦ gluedConfig G d N {x} U σ
  have hg : Measurable glue := measurable_gluedConfig G d N {x} σ
  have hx : ∀ U, π (glue U) = π U := by simp [π, glue, gluedConfig]
  refine Measure.ext fun A hA ↦ ?_
  change ((gibbsCondMeasure G n d N P β {x} σ).map π) A = _
  unfold gibbsCondMeasure
  rw [Measure.map_apply hπ hA, withDensity_apply _ (hπ hA),
    tilted_apply' _ _ hA]
  erw [setLIntegral_map (hπ hA) (hw.div_const _).ennreal_ofReal hg]
  have ht : ∀ U, boltzmannWeight G n d N β (glue U) P = c * Real.exp (f (π U)) := hwσ
  have ha : glue ⁻¹' (π ⁻¹' A) = π ⁻¹' A := by
    ext U
    simp only [Set.mem_preimage, hx]
    rfl
  erw [ha, hZ]
  simp_rw [ht, mul_div_mul_left _ _ hc.ne']
  conv_rhs => rw [← hmap, setLIntegral_map hA (he.div_const _).ennreal_ofReal hπ]
  rw [hmap]
  rfl

end Wilson

section Geometry

variable {N : ℕ}

private lemma shift_ne (hN : 2 < N) (s : GaussianField.FinLatticeSites 4 N) (j : Fin 4) :
    siteShift 4 N s j ≠ s := by
  intro h
  have hone : (1 : ZMod N) = 0 := by
    simpa [siteShift] using congrFun h j
  have : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using hone)
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) this

private lemma boundary_injective (hN : 2 < N) (p : LatticePlaquette 4 N) :
    Function.Injective p.boundaryLinks := by
  have hd := p.h_lt.ne
  have h1 := shift_ne hN p.site p.dir1
  have h2 := shift_ne hN p.site p.dir2
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [LatticePlaquette.boundaryLinks, hd, hd.symm, h1, h2, h1.symm, h2.symm]

variable [Fintype (LatticePlaquette 4 N)]

/-- Six incident plaquettes, indexed by a transverse axis and a choice of base. -/
theorem incident_card (hN : 2 < N) (x : LatticeLink 4 N) :
    (univ.filter fun p : LatticePlaquette 4 N ↦ x ∈ univ.image p.boundaryLinks).card = 6 := by
  refine le_antisymm (plaquettes_per_link_le' x univ) ?_
  let D := (univ.erase x.dir) ×ˢ (univ : Finset Bool)
  have hd : D.card = 6 := by simp [D, card_erase_of_mem]
  let code := fun p : LatticePlaquette 4 N ↦
    (if p.dir1 = x.dir then p.dir2 else p.dir1, decide (p.site = x.site))
  rw [← hd]
  apply card_le_card_of_surjOn code
  rintro ⟨j, b⟩ hj
  have hjx : j ≠ x.dir := (mem_erase.mp (mem_product.mp hj).1).1
  let s := Function.update x.site j (x.site j - 1)
  have hs : siteShift 4 N s j = x.site := by
    ext i
    by_cases hi : i = j <;> simp [siteShift, s, hi]
  have hn : s ≠ x.site := fun h ↦ shift_ne hN s j (hs.trans h.symm)
  rcases hjx.lt_or_gt with h | h
  · cases b
    · refine ⟨⟨s, j, x.dir, h⟩, mem_filter.mpr ⟨mem_univ _, mem_image.mpr
        ⟨1, mem_univ _, ?_⟩⟩, ?_⟩
      · simp [LatticePlaquette.boundaryLinks, hs]
      · simp [code, hjx, hn]
    · refine ⟨⟨x.site, j, x.dir, h⟩, mem_filter.mpr ⟨mem_univ _, mem_image.mpr
        ⟨3, mem_univ _, rfl⟩⟩, ?_⟩
      simp [code, hjx]
  · cases b
    · refine ⟨⟨s, x.dir, j, h⟩, mem_filter.mpr ⟨mem_univ _, mem_image.mpr
        ⟨2, mem_univ _, ?_⟩⟩, ?_⟩
      · simp [LatticePlaquette.boundaryLinks, hs]
      · simp [code, hn]
    · refine ⟨⟨x.site, x.dir, j, h⟩, mem_filter.mpr ⟨mem_univ _, mem_image.mpr
        ⟨0, mem_univ _, rfl⟩⟩, ?_⟩
      simp [code]

/-- The union deletes the target link itself from each incident boundary. -/
def adjacent (x : LatticeLink 4 N) : Finset (LatticeLink 4 N) :=
  (univ.filter fun p : LatticePlaquette 4 N ↦ x ∈ univ.image p.boundaryLinks).biUnion
    fun p ↦ (univ.image p.boundaryLinks).erase x

theorem mem_adjacent {x y : LatticeLink 4 N} :
    y ∈ adjacent x ↔ y ≠ x ∧ sharesPlaquette 4 N univ x y := by
  simp only [adjacent, mem_biUnion, mem_filter, mem_erase, mem_image, mem_univ, true_and,
    sharesPlaquette]
  grind

theorem adjacent_symm {x y : LatticeLink 4 N} (h : y ∈ adjacent x) : x ∈ adjacent y := by
  obtain ⟨hne, p, hp, i, j, hi, hj⟩ := mem_adjacent.mp h
  exact mem_adjacent.mpr ⟨hne.symm, p, hp, j, i, hj, hi⟩

/-- The other three links on each of the six plaquettes are pairwise disjoint. -/
theorem adjacent_card (hN : 2 < N) (x : LatticeLink 4 N) : (adjacent x).card = 18 := by
  unfold adjacent
  rw [card_biUnion]
  · refine (sum_congr rfl (g := fun _ ↦ 3) ?_).trans ?_
    · intro p hp
      rw [card_erase_of_mem (mem_filter.mp hp).2,
        card_image_of_injective _ (boundary_injective hN p)]
      simp
    · rw [sum_const, incident_card hN]
      rfl
  · intro p hp q hq hpq
    refine disjoint_left.mpr fun y hy hy' ↦ hpq ?_
    obtain ⟨hne, hyp⟩ := mem_erase.mp hy
    exact card_le_one.mp (shared_plaquettes_le_one hN x y hne.symm univ)
      p (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2, hyp⟩)
      q (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2, (mem_erase.mp hy').2⟩)

end Geometry

/-- A regular finite adjacency lower bound survives arbitrary positive diagonal weighting.
The minimizing site of the weights suffices, even if the influence is asymmetric. -/
theorem weighted_bound {I : Type*} [Fintype I] [Nonempty I] (J : I → Finset I)
    {r : ℕ} (hr : ∀ i, (J i).card = r) {C : I → I → ℝ} (hn : ∀ i j, 0 ≤ C i j)
    {T α : ℝ} (hC : ∀ i, ∀ j ∈ J i, T ≤ C i j)
    {w : I → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ i, ∑ j, C i j * w j ≤ α * w i) : r * T ≤ α := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ w univ_nonempty
  apply (mul_le_mul_iff_left₀ (hw i)).mp
  calc
    _ = ∑ _ ∈ J i, T * w i := by rw [sum_const, hr, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ j ∈ J i, C i j * w j := sum_le_sum fun j hj ↦
      mul_le_mul (hC i j hj) (hi j (mem_univ j)) (hw i).le (hn i j)
    _ ≤ ∑ j, C i j * w j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun j _ _ ↦ mul_nonneg (hn i j) (hw j).le
    _ ≤ _ := h i

/-- The defining representation of SU(2). -/
abbrev Spin := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- Half the real trace, so the normalized coupling is twice the Wilson coefficient. -/
def scalar (g : Spin) : ℝ := gaugeReTr Spin 2 g / 2

lemma scalar_continuous : Continuous scalar :=
  (continuous_gaugeReTr Spin 2 (specialUnitaryGroup_rep_continuous 2)).div_const 2

private def minus : Spin :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    norm_num [Matrix.det_neg]⟩

/-- Normalized Haar probability and the points ±I give both positive caps. -/
theorem haar_separation :
    Tendsto (separation (specialUnitaryHaar 2) scalar_continuous) atTop (nhds 1) := by
  apply separation_tendsto
  · refine ⟨1, ?_⟩
    change 1 / 2 < (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2
    norm_num
  · refine ⟨minus, ?_⟩
    change 1 / 2 < -((Matrix.trace (-1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2)
    norm_num

variable {N : ℕ} [NeZero N]

/-- Enumerate all positively oriented plaquettes once. -/
local instance boxPlaquettes : Fintype (LatticePlaquette 4 N) :=
  Fintype.ofEquiv (GaussianField.FinLatticeSites 4 N × {ij : Fin 4 × Fin 4 // ij.1 < ij.2})
    { toFun := fun a ↦ ⟨a.1, a.2.val.1, a.2.val.2, a.2.property⟩
      invFun := fun p ↦ (p.site, ⟨(p.dir1, p.dir2), p.h_lt⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The actual full-plaquette periodic specification, with no small-coupling premise. -/
def wilson (N : ℕ) [NeZero N] (β : ℝ) (hβ : 0 ≤ β) : GibbsSpec (LatticeLink 4 N) Spin :=
  let hu : ∀ g : Spin, gaugeReTr Spin 2 g ≤ ↑(2 : ℕ) := fun g ↦ by
    rw [specialUnitaryGroup_gaugeReTr_eq]
    exact unitaryGroup_gaugeReTr_le 2 _
  let hl : ∀ g : Spin, -↑(2 : ℕ) ≤ gaugeReTr Spin 2 g := fun g ↦ by
    rw [specialUnitaryGroup_gaugeReTr_eq]
    exact unitaryGroup_gaugeReTr_neg_le 2 _
  let hr := specialUnitaryGroup_rep_continuous 2
  let hw := measurable_boltzmannWeight_of_rep Spin 2 4 N hr β univ
  ymGibbsSpec Spin 2 4 N univ β
    (gibbsConditionalZ_pos Spin 2 4 N β hβ univ hu hl hw) hw
    (gibbsConditionalWeight_integrable Spin 2 4 N β hβ univ hu hw)
    (measurable_gibbsCondMeasure_toReal Spin 2 4 N hr β hβ univ hu hl)

private lemma scalar_inv (q : Spin) : scalar q⁻¹ = scalar q := by
  change (Matrix.trace q.val.conjTranspose).re / 2 = (Matrix.trace q.val).re / 2
  simp

private lemma scalar_comm (q a : Spin) : scalar (q * a) = scalar (a * q) := by
  change (Matrix.trace (q.val * a.val)).re / 2 = (Matrix.trace (a.val * q.val)).re / 2
  rw [Matrix.trace_mul_comm]

private lemma scalar_rev (q a : Spin) : scalar (q⁻¹ * a⁻¹) = scalar (q * a) := by
  rw [← mul_inv_rev, scalar_inv, scalar_comm]

private def oriented (i j : Fin 4) (a : Spin) : Spin :=
  if (i < 2 ↔ j < 2) then a else a⁻¹

omit [NeZero N] in
private lemma two_links (p : LatticePlaquette 4 N) (i j : Fin 4) (hij : i ≠ j)
    (U : GaugeConnection Spin 4 N) (q a : Spin)
    (h : ∀ t, U (p.boundaryLinks t) =
      if t = i then q else if t = j then oriented i j a else 1) :
    scalar (plaquetteHolonomy U p) = scalar (q * a) := by
  simp only [plaquetteHolonomy, h]
  fin_cases i <;> fin_cases j <;>
    simp_all [oriented, scalar_rev, scalar_comm a q, scalar_comm a⁻¹ q⁻¹]

/-- A third turn with real trace −1. Together with its inverse it sums to −I. -/
private def thirdTurn : Spin :=
  ⟨!![((-1 + Complex.I) / 2), ((1 + Complex.I) / 2);
      ((-1 + Complex.I) / 2), ((-1 - Complex.I) / 2)], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ _
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        norm_num [h2, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply]
    · apply Complex.ext <;> norm_num [Matrix.det_fin_two]⟩

private lemma scalar_minus (q : Spin) : scalar (q * minus) = -scalar q := by
  change (Matrix.trace (q.val * (-1))).re / 2 = -((Matrix.trace q.val).re / 2)
  simp [neg_div]

private lemma cancel_turn (q : Spin) :
    scalar (q * thirdTurn) + scalar (q * thirdTurn⁻¹) = -scalar q := by
  have ht : thirdTurn.val + thirdTurn.val.conjTranspose = -1 := by
    have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ _
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [h2, thirdTurn, Matrix.one_apply]
  change (Matrix.trace (q.val * thirdTurn.val)).re / 2 +
    (Matrix.trace (q.val * thirdTurn.val.conjTranspose)).re / 2 = -((Matrix.trace q.val).re / 2)
  rw [← add_div, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, ht]
  simp [neg_div]

/-- Assign five unit matrices whose total response to any target matrix vanishes. -/
private lemma cancel_five {α : Type*} (s : Finset α) (hs : s.card = 5) :
    ∃ a : α → Spin, ∀ q : Spin, ∑ p ∈ s, scalar (q * a p) = 0 := by
  classical
  let e := s.equivFinOfCardEq hs
  let v : Fin 5 → Spin := ![1, thirdTurn, thirdTurn⁻¹, 1, minus]
  refine ⟨fun p ↦ if hp : p ∈ s then v (e ⟨p, hp⟩) else 1, fun q ↦ ?_⟩
  rw [← sum_attach]
  calc
    _ = ∑ i, scalar (q * v i) :=
      Fintype.sum_equiv e _ _ fun p ↦ by simp [p.property]
    _ = 0 := by
      simp [Fin.sum_univ_succ, v, scalar_minus]
      linarith [cancel_turn q]

private def incident (x : LatticeLink 4 N) : Finset (LatticePlaquette 4 N) :=
  univ.filter fun p ↦ x ∈ univ.image p.boundaryLinks

private lemma unique_incident (hN : 2 < N) {x z : LatticeLink 4 N} (hz : z ≠ x)
    {p r : LatticePlaquette 4 N} (hp : p ∈ incident x) (hr : r ∈ incident x)
    (hzp : z ∈ univ.image p.boundaryLinks) (hzr : z ∈ univ.image r.boundaryLinks) : p = r :=
  card_le_one.mp (shared_plaquettes_le_one hN x z hz.symm univ)
    p (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2, hzp⟩)
    r (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2, hzr⟩)

/-- Fix a neighbor and vary only that link. Each of the other five plaquettes
receives one oriented matrix, independently of the varying sign. -/
private lemma boundaries (hN : 2 < N) {x y : LatticeLink 4 N} (hy : y ∈ adjacent x) :
    ∃ σ : Spin → GaugeConnection Spin 4 N,
      (∀ z, z ≠ y → σ 1 z = σ minus z) ∧
      ∀ b U, ∑ p ∈ incident x,
        scalar (plaquetteHolonomy (gluedConfig Spin 4 N {x} U (σ b)) p) =
          scalar (U x * b) := by
  classical
  obtain ⟨hyx, p₀, _, i₀, j₀, hi₀, hj₀⟩ := mem_adjacent.mp hy
  have hp₀ : p₀ ∈ incident x :=
    mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨i₀, mem_univ _, hi₀⟩⟩
  have h5 : ((incident x).erase p₀).card = 5 := by
    rw [card_erase_of_mem hp₀, show (incident x).card = 6 from incident_card hN x]
  obtain ⟨a, ha⟩ := cancel_five _ h5
  have hex : ∀ p : LatticePlaquette 4 N, ∃ i : Fin 4, p ∈ incident x → p.boundaryLinks i = x := by
    intro p
    by_cases hp : p ∈ incident x
    · obtain ⟨i, _, hi⟩ := mem_image.mp (mem_filter.mp hp).2
      exact ⟨i, fun _ ↦ hi⟩
    · exact ⟨0, fun h ↦ (hp h).elim⟩
  choose i hi using hex
  let j := fun p ↦ if p = p₀ then j₀ else i p + 1
  have hij : ∀ p ∈ incident x, i p ≠ j p := by
    intro p hp
    by_cases h : p = p₀
    · subst p
      simp only [j, ite_eq_left rfl]
      intro he
      exact hyx (hj₀.symm.trans (he ▸ hi p₀ hp))
    · simp [j, h]
  let key := fun p : LatticePlaquette 4 N ↦ p.boundaryLinks (j p)
  let val := fun b p ↦ if p = p₀ then b else a p
  let σ : Spin → GaugeConnection Spin 4 N := fun b z ↦
    if h : ∃ p ∈ incident x, key p = z then
      oriented (i h.choose) (j h.choose) (val b h.choose) else 1
  refine ⟨σ, ?_, ?_⟩
  · intro z hz
    unfold σ
    split
    next h =>
      have hne : h.choose ≠ p₀ := by
        intro he
        apply hz
        rw [← h.choose_spec.2, he]
        simpa [key, j] using hj₀
      simp [val, hne]
    · rfl
  intro b U
  have hh : ∀ p ∈ incident x,
      scalar (plaquetteHolonomy (gluedConfig Spin 4 N {x} U (σ b)) p) =
        scalar (U x * val b p) := by
    intro p hp
    apply two_links p (i p) (j p) (hij p hp)
    intro t
    by_cases ht : t = i p
    · simp [ht, hi p hp, gluedConfig]
    have hn : p.boundaryLinks t ≠ x := fun e ↦
      ht (boundary_injective hN p (e.trans (hi p hp).symm))
    simp only [gluedConfig, mem_singleton, ite_eq_right hn, ite_eq_right ht, σ]
    split
    next h =>
      have he : h.choose = p := unique_incident hN hn h.choose_spec.1 hp
        (mem_image.mpr ⟨_, mem_univ _, h.choose_spec.2⟩) (mem_image_of_mem _ (mem_univ _))
      have he' := h.choose_spec.2
      rw [he] at he' ⊢
      rw [ite_eq_left (boundary_injective hN p he'.symm)]
    next h =>
      rw [ite_eq_right (show t ≠ j p from fun e ↦ h ⟨p, hp, by rw [e]⟩)]
  rw [sum_congr rfl hh, ← sum_erase_add _ _ hp₀]
  have hz : ∑ p ∈ (incident x).erase p₀, scalar (U x * val b p) = 0 := by
    refine (sum_congr rfl ?_).trans (ha (U x))
    intro p hp
    simp [val, (mem_erase.mp hp).1]
  rw [hz]
  simp [val]

/-- All nonincident terms cancel in the normalized singleton law. -/
private lemma wilson_marginal {β : ℝ} (hβ : 0 ≤ β) (x : LatticeLink 4 N)
    (σ : GaugeConnection Spin 4 N) (v : Spin → ℝ) (hv : Continuous v)
    (hs : ∀ U, ∑ p ∈ incident x,
      scalar (plaquetteHolonomy (gluedConfig Spin 4 N {x} U σ) p) = v (U x)) :
    marginalAtSite ((wilson N β hβ).condDist {x} σ) x =
      (specialUnitaryHaar 2).tilted (fun q ↦ 2 * β * v q) := by
  let rest := univ.filter fun p : LatticePlaquette 4 N ↦ x ∉ univ.image p.boundaryLinks
  let E := ∑ p ∈ rest, β * wilsonPlaquetteCost Spin 2 (plaquetteHolonomy σ p)
  let c := -((incident x).card * (β * 2) + E)
  refine singleton_tilt (n := 2) (P := univ) (β := β) x σ
    (measurable_boltzmannWeight_of_rep Spin 2 4 N (specialUnitaryGroup_rep_continuous 2) β univ)
    (continuous_const.mul hv) (Real.exp_pos c) ?_
  intro U
  let W := gluedConfig Spin 4 N {x} U σ
  let cost := fun p ↦ β * wilsonPlaquetteCost Spin 2 (plaquetteHolonomy W p)
  have he : ∑ p ∈ rest, cost p = E := by
    refine sum_congr rfl fun p hp ↦ ?_
    have hh : ∀ i, W (p.boundaryLinks i) = σ (p.boundaryLinks i) := by
      intro i
      apply gluedConfig_eq_outside
      intro h
      exact (mem_filter.mp hp).2 (mem_image.mpr ⟨i, mem_univ _, mem_singleton.mp h⟩)
    simp only [cost, plaquetteHolonomy, hh]
  have hi : ∑ p ∈ incident x, cost p =
      (incident x).card * (β * 2) - 2 * β * v (U x) := by
    have hm : ∀ p, cost p = β * 2 - 2 * β * scalar (plaquetteHolonomy W p) := by
      intro p
      unfold cost wilsonPlaquetteCost scalar
      push_cast
      ring
    simp_rw [hm]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← hs U]
  rw [← Real.exp_add]
  change Real.exp (-(∑ p, cost p)) = _
  rw [← sum_filter_add_sum_filter_not univ
    (fun p : LatticePlaquette 4 N ↦ x ∈ univ.image p.boundaryLinks)]
  change Real.exp (-((∑ p ∈ incident x, cost p) + ∑ p ∈ rest, cost p)) = _
  rw [hi, he]
  unfold c
  congr 1
  ring

private lemma witness_le {I S : Type*} [DecidableEq I] [MeasurableSpace S]
    (γ : GibbsSpec I S) (x y : I) (σ τ : SpinConfig I S)
    (hd : ∀ z, z ≠ y → σ z = τ z) {ν ρ : Measure S}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hσ : marginalAtSite (γ.condDist {x} σ) x = ν)
    (hτ : marginalAtSite (γ.condDist {x} τ) x = ρ) :
    MarkovSemigroups.tvDist ν ρ ≤ influenceCoeff γ x y := by
  subst ν ρ
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact tvDist_le_one _ _
  · exact ⟨σ, τ, hd, rfl⟩

/-- For each neighbor there are two boundary configurations differing only there
whose target-link marginals are exactly the two opposite normalized Haar tilts. -/
theorem antipodal_marginals (hN : 2 < N) {β : ℝ} (hβ : 0 ≤ β)
    {x y : LatticeLink 4 N} (hy : y ∈ adjacent x) :
    ∃ σ τ : GaugeConnection Spin 4 N, (∀ z, z ≠ y → σ z = τ z) ∧
      marginalAtSite ((wilson N β hβ).condDist {x} σ) x =
        (specialUnitaryHaar 2).tilted (fun q ↦ 2 * β * scalar q) ∧
      marginalAtSite ((wilson N β hβ).condDist {x} τ) x =
        (specialUnitaryHaar 2).tilted (fun q ↦ -(2 * β) * scalar q) := by
  obtain ⟨σ, hd, hs⟩ := boundaries hN hy
  refine ⟨σ 1, σ minus, hd, ?_, ?_⟩
  · exact wilson_marginal hβ x (σ 1) scalar scalar_continuous (by simpa using hs 1)
  · have h := wilson_marginal hβ x (σ minus) (fun q ↦ -scalar q) scalar_continuous.neg
      (by simpa only [scalar_minus] using hs minus)
    simpa only [mul_neg, neg_mul] using h

/-- Every off-diagonal plaquette neighbor attains at least the opposite-tilt TV. -/
theorem influence_lower (hN : 2 < N) {β : ℝ} (hβ : 0 ≤ β)
    {x y : LatticeLink 4 N} (hy : y ∈ adjacent x) :
    separation (specialUnitaryHaar 2) scalar_continuous (2 * β) ≤
      influenceCoeff (wilson N β hβ) x y := by
  obtain ⟨σ, τ, hd, hσ, hτ⟩ := antipodal_marginals hN hβ hy
  let := tilt_prob (specialUnitaryHaar 2) scalar_continuous (2 * β)
  let := tilt_prob (specialUnitaryHaar 2) scalar_continuous (-(2 * β))
  exact witness_le (wilson N β hβ) x y σ τ hd hσ hτ

/-- A weighted row or column estimate must pay the full degree times the pair TV.
Only adjacency is symmetric. No symmetry of the influence matrix is required. -/
theorem weighted_wilson (hN : 2 < N) {β : ℝ} (hβ : 0 ≤ β)
    {w : LatticeLink 4 N → ℝ} (hw : ∀ x, 0 < w x) {α : ℝ}
    (h : (∀ x, ∑ y, influenceCoeff (wilson N β hβ) x y * w y ≤ α * w x) ∨
         (∀ x, ∑ y, influenceCoeff (wilson N β hβ) y x * w y ≤ α * w x)) :
    18 * separation (specialUnitaryHaar 2) scalar_continuous (2 * β) ≤ α := by
  let : Nonempty (LatticeLink 4 N) := ⟨⟨0, 0⟩⟩
  have hn := influenceCoeff_nonneg (wilson N β hβ)
  rcases h with h | h
  · simpa using weighted_bound adjacent (adjacent_card hN) hn
      (fun _ _ hy ↦ influence_lower hN hβ hy) hw h
  · simpa using weighted_bound adjacent (adjacent_card hN) (fun i j ↦ hn j i)
      (fun _ _ hy ↦ influence_lower hN hβ (adjacent_symm hy)) hw h

/-- Eventual failure of either strictly contractive weighted estimate, uniformly in the
periodic side length, including weights chosen after seeing the volume and coupling. -/
theorem eventually_no_weighted :
    ∀ᶠ β : ℝ in atTop, ∀ (N : ℕ) [NeZero N], 2 < N → ∀ hβ : 0 ≤ β,
      ∀ w : LatticeLink 4 N → ℝ, (∀ x, 0 < w x) → ∀ α : ℝ, α < 1 →
        ¬ ((∀ x, ∑ y, influenceCoeff (wilson N β hβ) x y * w y ≤ α * w x) ∨
           (∀ x, ∑ y, influenceCoeff (wilson N β hβ) y x * w y ≤ α * w x)) := by
  have ht := haar_separation.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (1 / 18 : ℝ) < 1))]
    with β h
  change 1 / 18 < separation (specialUnitaryHaar 2) scalar_continuous (2 * β) at h
  intro N _ hN hβ w hw α hα hb
  linarith [weighted_wilson hN hβ hw hb]

/-- The repository's single-link Dobrushin condition therefore fails at large Wilson
coefficient on every four-dimensional periodic SU(2) box of side at least three. -/
theorem eventually_no_dobrushin :
    ∀ᶠ β : ℝ in atTop, ∀ (N : ℕ) [NeZero N], 2 < N → ∀ hβ : 0 ≤ β,
      IsEmpty (DobrushinCondition (wilson N β hβ)) := by
  filter_upwards [eventually_no_weighted] with β hb
  intro N _ hN hβ
  constructor
  intro h
  apply hb N hN hβ (fun _ ↦ 1) (fun _ ↦ zero_lt_one) h.α h.hα_lt
  left
  intro x
  simpa [tsum_fintype] using h.row_bound x

end SKEFTHawking.LatticeGauge.Antipodal
