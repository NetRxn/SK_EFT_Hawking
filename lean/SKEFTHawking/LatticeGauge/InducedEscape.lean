import SKEFTHawking.LatticeGauge.RevealPrefix
import SKEFTHawking.LatticeGauge.StarLayerReveal
import SKEFTHawking.LatticeGauge.StarPotential

/-!
# Shortest marked escapes on the coarse square

A shortest escape in the marked subgraph has no two-step shortcut. This leaves at
most five choices after the initial edge. Joint rarity is needed only for sets
of the prescribed prefix size.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SKEFTHawking.LatticeGauge.CoarseWilson

open WilsonSlab
open GaussianField (FinLatticeSites)

variable {S : Finset Site} {N d k a n : ℕ} {W : Type*} [MeasurableSpace W] {ρ : ℝ}

namespace InducedEscape

/-- Successors of `x` that cannot be reached from `p` in zero or one step. -/
def onward (p x : Site) : Finset Site :=
  neighbors x \ insert p (neighbors p)

private theorem translate (p x y : Site) :
    y - p ∈ neighbors (x - p) ↔ y ∈ neighbors x := by
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  omega

theorem onward_card {p x : Site} (hx : x ∈ neighbors p) : (onward p x).card ≤ 5 := by
  have h : x - p ∈ neighbors 0 := by simpa using (translate p p x).mpr hx
  have hc : (onward 0 (x - p)).card ≤ 5 := by
    generalize x - p = z at *
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine le_trans (Finset.card_le_card_of_injOn (fun y ↦ y - p) ?_ ?_) hc
  · intro y hy
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hy
    refine Finset.mem_sdiff.mpr ⟨(translate p x y).mpr h₁, fun h₃ ↦ h₂ ?_⟩
    rw [← sub_self p] at h₃
    simpa only [Finset.mem_insert, translate, sub_left_inj] using h₃
  · exact fun _ _ _ _ e ↦ sub_left_inj.mp e

/-- Enumerate from a current site and a set of permitted first steps. -/
def paths (x : Site) (T : Finset Site) : ℕ → Finset (List Site)
  | 0 => {[x]}
  | k + 1 => T.biUnion fun y ↦ (paths y (onward x y) k).image (x :: ·)

theorem paths_card (x : Site) (T : Finset Site) (ht : T ⊆ neighbors x) (k : ℕ) :
    (paths x T (k + 1)).card ≤ T.card * 5 ^ k := by
  induction k generalizing x T with
  | zero =>
    rw [paths]
    refine Finset.card_biUnion_le.trans ?_
    simp [paths]
  | succ k ih =>
    rw [paths]
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _y ∈ T, 5 * 5 ^ k := Finset.sum_le_sum fun y hy ↦
        Finset.card_image_le.trans ((ih y (onward x y) Finset.sdiff_subset).trans
          (Nat.mul_le_mul_right _ (onward_card (ht hy))))
      _ = _ := by simp [pow_succ']

/-- Candidate prefixes with starts in `S`. -/
def candidates (S : Finset Site) (k : ℕ) := S.biUnion fun x ↦ paths x (neighbors x) k

theorem candidates_card (hS : S.card ≤ 3) (k : ℕ) : (candidates S k).card ≤ 5 ^ (k + 1) := by
  cases k with
  | zero =>
    refine Finset.card_biUnion_le.trans ?_
    simp [paths]
    omega
  | succ k =>
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _x ∈ S, 8 * 5 ^ k := by
        refine Finset.sum_le_sum fun x _ ↦ (paths_card x _ (by rfl) k).trans ?_
        apply Nat.mul_le_mul_right
        have h : (neighbors 0).card ≤ 8 := by decide
        refine le_trans (Finset.card_le_card_of_injOn (fun y ↦ y - x) ?_ ?_) h
        · intro y hy
          simpa using (translate x x y).mpr hy
        · intro y _ z _ e
          exact sub_left_inj.mp e
      _ ≤ _ := by
        simp only [Finset.sum_const, smul_eq_mul, pow_succ]
        nlinarith [Nat.zero_le (5 ^ k), Nat.mul_le_mul_right (8 * 5 ^ k) hS]


variable {D : Site → Prop} {x : Site}

/-- A marked path of exactly the specified number of edges to the outer collar. -/
def reaches (D : Site → Prop) (d : ℕ) : ℕ → Site → Prop
  | 0, x => D x ∧ d ≤ radius x
  | n + 1, x => D x ∧ ∃ y ∈ neighbors x, reaches D d n y

private theorem escape {x : Site} {rank : Site → ℕ}
    (step : ∀ u, D u → radius u < d → ∃ v ∈ neighbors u, D v ∧ rank v < rank u)
    (hx : D x) : ∃ n, reaches D d n x := by
  by_cases h : radius x < d
  · obtain ⟨y, hy, hm, hr⟩ := step x hx h
    obtain ⟨n, hn⟩ := escape step hm
    exact ⟨n + 1, hx, y, hy, hn⟩
  · exact ⟨0, hx, le_of_not_gt h⟩
termination_by rank x

private theorem marked {m : ℕ} (h : reaches D d m x) : D x := by
  cases m <;> exact h.1

private theorem shortest_prefix {T : Finset Site}
    (h : reaches D d n x) (hmin : ∀ m, reaches D d m x → n ≤ m)
    (allowed : ∀ y ∈ neighbors x, ∀ m, reaches D d m y → m < n → y ∈ T)
    (hr : radius x + k ≤ d) :
    ∃ l ∈ paths x T k, l.Nodup ∧ l.length = k + 1 ∧
      ∀ y ∈ l, ∃ m ≤ n, reaches D d m y := by
  induction k generalizing x T n with
  | zero =>
    exact ⟨[x], by simp [paths], by simp, rfl, by simpa using
      (show ∃ m ≤ n, reaches D d m x from ⟨n, le_rfl, h⟩)⟩
  | succ k ih =>
    cases n with
    | zero =>
      have := h.2
      omega
    | succ n =>
      obtain ⟨hx, y, hy, he⟩ := h
      have ht := allowed y hy n he (by omega)
      have dist : radius y ≤ radius x + 1 := by
        simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [radius] <;> omega
      have tailMin : ∀ m, reaches D d m y → n ≤ m := fun m hm ↦
        Nat.le_of_succ_le_succ (hmin (m + 1) ⟨hx, y, hy, hm⟩)
      have noShortcut : ∀ z ∈ neighbors y, ∀ m, reaches D d m z → m < n → z ∈ onward x y := by
        intro z hz m hm hmn
        refine Finset.mem_sdiff.mpr ⟨hz, fun hbad ↦ ?_⟩
        rcases Finset.mem_insert.mp hbad with rfl | hadj
        · have := hmin m hm
          omega
        · have := hmin (m + 1) ⟨hx, z, hadj, hm⟩
          omega
      obtain ⟨l, hl, hn, hlen, hs⟩ := ih he tailMin noShortcut (by omega)
      have hnot : x ∉ l := by
        intro hmem
        obtain ⟨m, hm, hreach⟩ := hs x hmem
        have := hmin m hreach
        omega
      refine ⟨x :: l, Finset.mem_biUnion.mpr ⟨y, ht, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩,
        List.nodup_cons.mpr ⟨hnot, hn⟩, by simp [hlen], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨n + 1, le_rfl, hx, y, hy, he⟩
      obtain ⟨m, hm, hreach⟩ := hs z hmem
      exact ⟨m, by omega, hreach⟩

/-- Minimize the number of steps among all marked escapes, ignoring the original ranks. -/
theorem marked_start {rank : Site → ℕ}
    (step : ∀ u, D u → radius u < d → ∃ v ∈ neighbors u, D v ∧ rank v < rank u)
    (hx : D x) (hs : x ∈ S) (hr : radius x + k ≤ d) :
    ∃ l ∈ candidates S k, l.toFinset.card = k + 1 ∧ ∀ y ∈ l, D y := by
  classical
  have h := escape step hx
  obtain ⟨l, hl, hn, he, hm⟩ := shortest_prefix (T := neighbors x)
    (Nat.find_spec h) (fun _ ↦ Nat.find_min' h) (fun _ hy _ _ _ ↦ hy) hr
  refine ⟨l, Finset.mem_biUnion.mpr ⟨x, hs, hl⟩, (List.toFinset_card_of_nodup hn).trans he, ?_⟩
  intro y hy
  obtain ⟨m, _, hreach⟩ := hm y hy
  exact marked hreach

end InducedEscape

/-- All sites are good. Only the cardinality of the starts and the available depth enter. -/
theorem Reveal.odd_induced {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
    {ν : Measure Z} {Y : Z → unitary (Matrix ι ι ℂ)}
    (c : Reveal W ν Y S N d (fun _ ↦ True) ρ)
    (hY : StronglyMeasurable fun z ↦ (Y z : Matrix ι ι ℂ))
    (hρ : 0 ≤ ρ) (hS : S.card ≤ 3) (hs : ∀ x ∈ S, radius x ≤ a) (hd : a + k ≤ d) :
    OddBound ν Y ((5 * ρ) ^ (k + 1)) := by
  classical
  have : IsProbabilityMeasure c.law := c.prob
  let P := (InducedEscape.candidates S k).filter fun l ↦ l.toFinset.card = k + 1
  let E := fun p : ↥P ↦ ⋂ i ∈ p.val.toFinset, c.marked i
  refine odd_of_coupling c.first c.second hY (E := ⋃ p, E p) ?_ ?_ ?_
  · exact MeasurableSet.iUnion fun p ↦
      p.val.toFinset.measurableSet_biInter fun i _ ↦ c.measurable i
  · filter_upwards [c.start, c.step] with w hstart hstep
    intro hw
    by_contra h
    obtain ⟨u, hu, hm, _⟩ := hstart h
    obtain ⟨l, hl, hc, hy⟩ := InducedEscape.marked_start (D := fun v ↦ w ∈ c.marked v)
      (rank := c.rank w) hstep hm hu ((Nat.add_le_add_right (hs u hu) k).trans hd)
    exact hw (Set.mem_iUnion.mpr ⟨⟨l, Finset.mem_filter.mpr ⟨hl, hc⟩⟩,
      Set.mem_iInter₂.mpr fun i hi ↦ hy i (List.mem_toFinset.mp hi)⟩)
  · have hc : P.card ≤ 5 ^ (k + 1) :=
      (Finset.card_filter_le _ _).trans (InducedEscape.candidates_card hS k)
    calc
      _ ≤ ∑ p : ↥P, c.law.real (E p) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _p : ↥P, ρ ^ (k + 1) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        simpa only [(Finset.mem_filter.mp p.property).2] using
          c.rare p.val.toFinset (fun _ _ ↦ trivial)
      _ = P.card * ρ ^ (k + 1) := by simp
      _ ≤ (5 : ℝ) ^ (k + 1) * ρ ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := by rw [mul_pow]

variable {L : ℕ} [Fintype (LatticeLink 3 L)] {o : FinLatticeSites 3 L} {R : ℕ}

/-- A uniform conditional prefix estimate gives a product bound on the actual loop. -/
theorem PrefixData.induced_bound {μ : Measure (Field L)} [IsProbabilityMeasure μ]
    (t : PrefixData W μ o R n d S ρ) (hR : 2 * R ≤ L) (hn : n ≤ L)
    (hρ : 0 ≤ ρ) (hS : S.card ≤ 3) (hs : ∀ x ∈ S, radius x ≤ a) (hd : a + k ≤ d) :
    |∫ H, loop o R n H ∂μ| ≤ ((5 * ρ) ^ (k + 1)) ^ n := by
  have : ∀ j, IsMarkovKernel (t.κ j) := t.markov
  have hm (l : LatticeLink 3 L) :
      StronglyMeasurable fun z ↦ (link l z : Matrix (Fin 2) (Fin 2) ℂ) :=
    (show Continuous (fun z : Field L ↦ (z l).val) from
      continuous_subtypeVal.comp (continuous_apply l)).stronglyMeasurable
  rw [t.resample _ (continuous_loop o R n)]
  simp_rw [refresh_loop o R hn]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ((5 * ρ) ^ (k + 1)) ^ n) ?_).trans
    (by simp)
  filter_upwards [t.reveal] with H hH
  rw [Real.norm_eq_abs]
  refine (abs_wilson_le (fun j ↦ t.κ j H) (fun j ↦ link (vertical o j.val (R, 0)))
    (fun j ↦ link (vertical o j.val (0, 0))) (star (across o n R H)) (across o 0 R H)
    (fun _ ↦ hm _) (fun _ ↦ hm _) (fun _ ↦ (5 * ρ) ^ (k + 1))
    (fun _ ↦ by positivity) ?_).trans (by simp)
  intro j M
  refine slab_le _ _ _ (exterior o j.val R) (visible o j.val hR) (hm _) ?_ M
  filter_upwards [hH j] with z hz
  exact hz.some.odd_induced (hm _) hρ hS hs hd


namespace InducedEscape

open StarBoundary

/-- The physical star activation upper bound from the two incident plaquettes. -/
def activation (βv : ℝ) : ℝ := 1 - Real.exp (-(8 * βv))

private theorem activation_nonneg {βv : ℝ} (hv : 0 ≤ βv) : 0 ≤ activation βv :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

theorem subcritical {βv : ℝ} (h : βv < Real.log (5 / 4) / 8) : 5 * activation βv < 1 := by
  rw [activation, Real.exp_neg, inv_eq_one_div]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8), ← Real.exp_lt_exp,
    Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4), mul_comm βv] at h
  have := Real.exp_pos (8 * βv)
  field_simp
  linarith

/-- Explicit finite Wilson estimate for every nonnegative vertical coupling.
It gives decay when the branching factor times the activation bound is below one. -/
theorem loop_bound [NeZero L] (βh : ℝ) {βv : ℝ} (hv : 0 ≤ βv)
    (hr : 2 ≤ R) (hR : 2 * R ≤ L) (hn : n ≤ L) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ ((5 * activation βv) ^ (R - 1)) ^ n := by
  let t : PrefixData (StarLayerReveal.Sample L) (gaugeLaw L βh βv) o R n (R - 1)
      starts (activation βv) := {
    κ := fun i ↦ layerKernel βv ((vertical o i.val (0, 0)).site 2)
    markov := fun _ ↦ inferInstance
    resample := gaugeLaw_resamples o βh βv hn
    N := horizon o (R - 1) n
    reveal := by
      filter_upwards with H
      intro i
      exact StarLayerReveal.pinned (βv := βv) (B := 8 * βv) o i H (by positivity)
        (fun x z ↦ StarPotential.score_bounds hv x H z) le_rfl (by omega) (by omega) hR
        (fun _ ↦ True) }
  simpa only [show R - 2 + 1 = R - 1 by omega] using
    t.induced_bound hR hn (activation_nonneg hv) (by decide) starts_spec.2 (k := R - 2) (by omega)

/-- A single positive finite-volume rate works for all admissible sizes and all
horizontal couplings. At width one the estimate uses the separate height bound. -/
theorem uniform_area_law {βv : ℝ} (hv : 0 ≤ βv) (h : βv < Real.log (5 / 4) / 8) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L] [Fintype (LatticeLink 3 L)]
      (βh : ℝ) (o : FinLatticeSites 3 L) (R n : ℕ), 0 < R → 2 * R ≤ L → n ≤ L →
      |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ Real.exp (-c * R * n) := by
  have hq := subcritical h
  have hρ := activation_nonneg hv
  let c := min (1 - bias (16 * βv)) ((1 - 5 * activation βv) / 2)
  have hc : 0 < c := by
    refine lt_min (sub_pos.mpr ?_) (by linarith)
    rw [bias, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨c, hc, ?_⟩
  intro L _ _ βh o R n hr hR hn
  by_cases hw : 2 ≤ R
  · refine (loop_bound βh hv hw hR hn).trans ?_
    rw [mul_comm _ (n : ℝ), Real.exp_natCast_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ Real.exp ((R - 1 : ℕ) * (5 * activation βv - 1)) := by
        rw [Real.exp_natCast_mul]
        apply pow_le_pow_left₀ (by positivity)
        linarith [Real.add_one_le_exp (5 * activation βv - 1)]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_sub hr, Nat.cast_one]
        have hc' : c ≤ (1 - 5 * activation βv) / 2 := min_le_right _ _
        have hr' : (2 : ℝ) ≤ R := by exact_mod_cast hw
        nlinarith [mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) R)]
  have he : R = 1 := by omega
  subst R
  refine (height_bound βh hv o hr hR hn).trans ?_
  rw [Nat.cast_one, mul_one, mul_comm _ (n : ℝ), Real.exp_natCast_mul]
  have hb : 0 ≤ bias (16 * βv) := by
    have hh := Real.one_le_exp_iff.mpr (show 0 ≤ 16 * βv by positivity)
    exact div_nonneg (sub_nonneg.mpr hh) (by positivity)
  apply pow_le_pow_left₀ hb
  have hl : c ≤ 1 - bias (16 * βv) := min_le_left _ _
  linarith [Real.add_one_le_exp (-c)]

end InducedEscape

end SKEFTHawking.LatticeGauge.CoarseWilson
