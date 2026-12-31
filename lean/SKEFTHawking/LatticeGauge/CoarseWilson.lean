import SKEFTHawking.LatticeGauge.WilsonSlab
import Mathlib.Probability.Kernel.Condexp

/-!
# From a pinned spin to a Wilson bound

Work at fixed horizontal field first. The near endpoint is measurable outside the pinned
region. A scalar odd test at the other endpoint controls the operator norm with no dimension
loss. The geometric argument uses the unwrapped square grid of coarse corners.

For the actual SU(2) gauge law the height bound follows directly by averaging signs
on one rail. The area estimate additionally requires vertical resampling, a joint
rarity bound and coupled pinned laws with local propagation and joint mark control.
Their existence for large horizontal coupling remains open.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SKEFTHawking.LatticeGauge.CoarseWilson

open WilsonSlab

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {Z : Type*} [mZ : MeasurableSpace Z]

local notation "Mat" => Matrix ι ι ℂ
local notation "U" => unitary (Matrix ι ι ℂ)

/-- Test just the second endpoint, with arbitrary exterior data already fixed. -/
def OddBound (ν : Measure Z) (Y : Z → U) (b : ℝ) : Prop :=
  ∀ f : U → ℝ, Continuous f → (∀ u, f (-u) = -f u) → (∀ u, |f u| ≤ 1) →
    |∫ z, f (Y z) ∂ν| ≤ b

/-- Apply one norming real functional to the adjoint mean. -/
theorem norm_mean_le (ν : Measure Z) [IsProbabilityMeasure ν] (Y : Z → U)
    (hY : StronglyMeasurable fun z ↦ (Y z : Mat)) {b : ℝ} (h : OddBound ν Y b) :
    ‖∫ z, star (Y z : Mat) ∂ν‖ ≤ b := by
  obtain ⟨g, hg, he⟩ := exists_dual_vector'' ℝ (∫ z, star (Y z : Mat) ∂ν)
  have hi : Integrable (fun z ↦ star (Y z : Mat)) ν :=
    Integrable.of_bound hY.star.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by simp)
  have hb (u : U) : |g (star (u : Mat))| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans (by simpa using hg)
  have ht := h (fun u ↦ g (star (u : Mat)))
    (g.continuous.comp continuous_subtypeVal.star)
    (by intro u; change g (star (-(u : Mat))) = _; rw [star_neg, map_neg]) hb
  rw [g.integral_comp_comm hi, he] at ht
  simpa using ht

variable [StandardBorelSpace Z]

/-- The outside σ-algebra need only reveal the first endpoint. A bound on all scalar
odd tests under almost every conditional law suffices for every input matrix. -/
theorem slab_le (ν : Measure Z) [IsProbabilityMeasure ν] (X Y : Z → U)
    (ext : {m : MeasurableSpace Z // m ≤ mZ})
    (hX : StronglyMeasurable[ext.val] fun z ↦ (X z : Mat))
    (hY : StronglyMeasurable fun z ↦ (Y z : Mat)) {b : ℝ}
    (pin : ∀ᵐ z ∂ν, OddBound (condExpKernel ν ext.val z) Y b) (M : Mat) :
    ‖slab ν X Y M‖ ≤ b * ‖M‖ := by
  have hm : ext.val ≤ mZ := ext.property
  let A := fun z ↦ (X z : Mat) * M
  let B := fun z ↦ star (Y z : Mat)
  have ha : StronglyMeasurable[ext.val] A := hX.mul stronglyMeasurable_const
  have hb : Integrable B ν :=
    Integrable.of_bound hY.star.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by simp [B])
  have hab : Integrable (fun z ↦ A z * B z) ν := by
    refine Integrable.of_bound (((ha.mono hm).mul hY.star).aestronglyMeasurable) ‖M‖ ?_
    exact ae_of_all _ fun z ↦ by
      change ‖(X z : Mat) * M * ((star (Y z) : U) : Mat)‖ ≤ _
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hp := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ Mat) ha hab hb
  change ‖∫ z, A z * B z ∂ν‖ ≤ _
  rw [← integral_condExp hm]
  refine (norm_integral_le_of_norm_le_const (C := b * ‖M‖) ?_).trans_eq (by simp)
  filter_upwards [hp, condExp_ae_eq_integral_condExpKernel hm hb, pin] with z hz he hz'
  change ν[fun z ↦ A z * B z | ext.val] z = A z * ν[B | ext.val] z at hz
  rw [hz, he, mul_comm b]
  refine (norm_mul_le _ _).trans ?_
  rw [show ‖A z‖ = ‖M‖ from CStarRing.norm_coe_unitary_mul _ _]
  exact mul_le_mul_of_nonneg_left (norm_mean_le _ Y hY hz') (norm_nonneg _)

/-- Coordinates in an unwrapped square of coarse lattice corners, relative to the target. -/
abbrev Site := ℤ × ℤ

def radius (x : Site) : ℕ := max x.1.natAbs x.2.natAbs

/-- Axial and diagonal moves in the square grid, excluding a stationary move. -/
def neighbors (x : Site) : Finset Site :=
  { (x.1 - 1, x.2 - 1), (x.1 - 1, x.2), (x.1 - 1, x.2 + 1),
    (x.1, x.2 - 1), (x.1, x.2 + 1),
    (x.1 + 1, x.2 - 1), (x.1 + 1, x.2), (x.1 + 1, x.2 + 1) }

private theorem step_le {x y : Site} (h : y ∈ neighbors x) : radius y ≤ radius x + 1 := by
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [radius] <;> omega

private theorem degree (x : Site) : (neighbors x).card ≤ 8 := by
  unfold neighbors
  iterate 7 refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact le_of_eq (Finset.card_singleton _)

/-- All words with a specified set of starts and exactly n moves. -/
def walks (S : Finset Site) : ℕ → Finset (List Site)
  | 0 => S.image (fun x ↦ [x])
  | n + 1 => S.biUnion fun x ↦ (walks (neighbors x) n).image (List.cons x)

theorem walks_card (S : Finset Site) (n : ℕ) : (walks S n).card ≤ S.card * 8 ^ n := by
  induction n generalizing S with
  | zero => simpa [walks] using Finset.card_image_le (f := fun x ↦ [x]) (s := S)
  | succ n ih =>
    rw [walks]
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _x ∈ S, 8 * 8 ^ n := Finset.sum_le_sum fun x _ ↦
        Finset.card_image_le.trans ((ih _).trans (Nat.mul_le_mul_right _ (degree x)))
      _ = _ := by simp [pow_succ']

private theorem walk_spec {S : Finset Site} {p : List Site} {n a : ℕ}
    (hp : p ∈ walks S n) (hs : ∀ x ∈ S, radius x ≤ a) :
    p.length = n + 1 ∧ ∀ y ∈ p, radius y ≤ a + n := by
  induction n generalizing S p a with
  | zero =>
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    simp [hs x hx]
  | succ n ih =>
    obtain ⟨x, hx, ht⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨t, htail, rfl⟩ := Finset.mem_image.mp ht
    have hh := hs x hx
    obtain ⟨hl, hb⟩ := ih (a := a + 1) htail fun y hy ↦
      (step_le (x := x) hy).trans (Nat.succ_le_succ hh)
    refine ⟨by simp [hl], fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := hb y hy
      omega

/-- Simple words reaching the outer band of radius d in at most N moves.
Including extra paths or continuing beyond first contact is harmless for an upper bound. -/
def paths (S : Finset Site) (N d : ℕ) : Finset (List Site) :=
  ((Finset.range (N + 1)).biUnion (walks S)).filter fun p ↦
    p.Nodup ∧ ∃ y ∈ p, d ≤ radius y

variable {S : Finset Site} {N d a : ℕ}

def sites (p : ↥(paths S N d)) : Finset Site := p.val.toFinset

private theorem path_spec (p : ↥(paths S N d)) (hs : ∀ x ∈ S, radius x ≤ a) :
    p.val ∈ walks S ((sites p).card - 1) ∧ d + 1 ≤ a + (sites p).card := by
  obtain ⟨hw, hn, y, hy, hd⟩ := Finset.mem_filter.mp p.property
  obtain ⟨n, _, hw⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨hl, hr⟩ := walk_spec hw hs
  have hc : (sites p).card = n + 1 := (List.toFinset_card_of_nodup hn).trans hl
  have := hr y hy
  rw [hc, Nat.add_sub_cancel]
  exact ⟨hw, by omega⟩

/-- Counting uses the number of distinct tested sites, including the first. -/
theorem paths_card (hs : S.card ≤ 16) (ℓ : ℕ) :
    (Finset.univ.filter fun p : ↥(paths S N d) ↦ (sites p).card = ℓ).card ≤
      16 * 8 ^ (ℓ - 1) := by
  refine le_trans ?_ ((walks_card S (ℓ - 1)).trans (Nat.mul_le_mul_right _ hs))
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro p hp
    have hw := (path_spec p (a := S.sup radius) fun x hx ↦ Finset.le_sup hx).1
    rw [(Finset.mem_filter.mp hp).2] at hw
    exact hw
  · exact Subtype.val_injective.injOn

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

open scoped Classical in
/-- The path sum counts only the distinct good sites. -/
def pathSum (S : Finset Site) (N d : ℕ) (bad : (Σ _ : Fin n, Site) → Set Ω)
    (ρ : ℝ) (x : Ω) (j : Fin n) : ℝ :=
  ∑ p : ↥(paths S N d), ρ ^ ((sites p).filter fun i ↦ x ∉ bad ⟨j, i⟩).card

/-- From the scalar pinned estimate and joint rarity to the ordered Wilson trace.
The paths may overlap, and the horizontal law may correlate all slab labels. -/
theorem wilson_le (κ : Fin n → Kernel Ω Z) [∀ j, IsMarkovKernel (κ j)]
    (X Y : Ω → Fin n → Z → U) (A C : Ω → U)
    (hX : ∀ j, StronglyMeasurable fun p : Ω × Z ↦ (X p.1 j p.2 : Mat))
    (hY : ∀ j, StronglyMeasurable fun p : Ω × Z ↦ (Y p.1 j p.2 : Mat))
    (hA : StronglyMeasurable fun x ↦ (A x : Mat))
    (hC : StronglyMeasurable fun x ↦ (C x : Mat))
    (hS : S.card ≤ 16) (ha : ∀ x ∈ S, radius x ≤ a) (hd : a ≤ d)
    {bad : (Σ _ : Fin n, Site) → Set Ω} (hm : ∀ i, MeasurableSet (bad i))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 16)
    (joint : ∀ t : Finset (Σ _ : Fin n, Site), μ.real (⋂ i ∈ t, bad i) ≤ (1 / 32) ^ t.card)
    (pin : ∀ᵐ x ∂μ, ∀ j, ∃ ext : {m : MeasurableSpace Z // m ≤ mZ},
      (StronglyMeasurable[ext.val] fun z ↦ (X x j z : Mat)) ∧
      ∀ᵐ z ∂κ j x, OddBound (condExpKernel (κ j x) ext.val z) (Y x j)
        (pathSum S N d bad ρ x j)) :
    |∫ x, wilson (fun j ↦ κ j x) (X x) (Y x) (A x) (C x) ∂μ| ≤
      (8 * (3 / 4) ^ (d + 1 - a)) ^ n := by
  classical
  refine abs_integral_wilson_le κ X Y A C hX hY hA hC hm hρ hρ' (by norm_num) le_rfl
    joint (fun _ ↦ sites (S := S) (N := N) (d := d)) (by omega) ?_ ?_ ?_
  · intro j p
    have := (path_spec p ha).2
    omega
  · exact fun _ ℓ _ ↦ paths_card hS ℓ
  · filter_upwards [pin] with x hx
    intro j M
    obtain ⟨ext, hx', ht⟩ := hx j
    exact slab_le _ _ _ ext hx' ((hY j).comp_measurable measurable_prodMk_left) ht M

/-- An interior disagreement has an earlier neighboring disagreement. Following the
reveal order backwards yields a simple path, even if many choices are possible. -/
theorem escape {D : Site → Prop} {rank : Site → ℕ}
    (step : ∀ u, D u → radius u < d → ∃ v ∈ neighbors u, D v ∧ rank v < rank u)
    {x : Site} (hx : D x) (hs : x ∈ S) (hr : rank x ≤ N) :
    ∃ p : ↥(paths S N d), ∀ y ∈ sites p, D y := by
  classical
  suffices h : ∀ k u, D u → rank u ≤ k → ∀ B : Finset Site, u ∈ B →
      ∃ n ≤ k, ∃ l ∈ walks B n, l.Nodup ∧ (∃ y ∈ l, d ≤ radius y) ∧
        ∀ y ∈ l, D y ∧ rank y ≤ rank u by
    obtain ⟨n, hn, l, hl, hnd, hd, ht⟩ := h N x hx hr S hs
    have hp : l ∈ paths S N d := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega), hl⟩, hnd, hd⟩
    exact ⟨⟨l, hp⟩, fun y hy ↦ (ht y (List.mem_toFinset.mp hy)).1⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu hk B hB
    by_cases hd : d ≤ radius u
    · exact ⟨0, Nat.zero_le _, [u], Finset.mem_image.mpr ⟨u, hB, rfl⟩,
        by simp, ⟨u, by simp, hd⟩, by simpa using hu⟩
    obtain ⟨v, hv, hv', ht⟩ := step u hu (by omega)
    obtain ⟨n, hn, l, hl, hnd, he, hh⟩ :=
      ih (rank v) (by omega) v hv' le_rfl (neighbors u) hv
    have hnot : u ∉ l := fun h ↦ ht.not_ge (hh u h).2
    refine ⟨n + 1, by omega, u :: l, Finset.mem_biUnion.mpr
      ⟨u, hB, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩, List.nodup_cons.mpr ⟨hnot, hnd⟩, ?_, ?_⟩
    · obtain ⟨y, hy, hd⟩ := he
      exact ⟨y, List.mem_cons_of_mem _ hy, hd⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hu, le_rfl⟩
      · exact ⟨(hh y hy).1, (hh y hy).2.trans ht.le⟩

variable {W : Type*} [MeasurableSpace W]

/-- Split the joint mark estimate into orientation faults and residual failures of
the coupling. Each good site may have either cause. The mixed bound suffices even
if the two families are dependent. -/
theorem rare_of_faults {γ : Measure W} [IsProbabilityMeasure γ]
    {good : Site → Prop} {marked fault miss : Site → Set W}
    (cover : ∀ i, good i → marked i ⊆ fault i ∪ miss i)
    (mixed : ∀ u v : Finset Site, Disjoint u v → (∀ i ∈ u ∪ v, good i) →
      γ.real ((⋂ i ∈ u, fault i) ∩ (⋂ i ∈ v, miss i)) ≤ (1 / 32) ^ (u.card + v.card))
    (t : Finset Site) (ht : ∀ i ∈ t, good i) :
    γ.real (⋂ i ∈ t, marked i) ≤ (1 / 16) ^ t.card := by
  classical
  let E := fun u : Finset Site ↦ (⋂ i ∈ u, fault i) ∩ (⋂ i ∈ t \ u, miss i)
  have hsub : (⋂ i ∈ t, marked i) ⊆ ⋃ u ∈ t.powerset, E u := by
    intro z hz
    let u := t.filter fun i ↦ z ∈ fault i
    refine Set.mem_iUnion₂.mpr ⟨u, Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Set.mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
    refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
    obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
    exact (cover i (ht i hi) (Set.mem_iInter₂.mp hz i hi)).resolve_left fun hf ↦
      hn (Finset.mem_filter.mpr ⟨hi, hf⟩)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _u ∈ t.powerset, ((1 : ℝ) / 32) ^ t.card := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hs := Finset.mem_powerset.mp hu
      have he : u ∪ (t \ u) = t := Finset.union_sdiff_of_subset hs
      have hd : Disjoint u (t \ u) := Finset.disjoint_left.mpr fun _ hi hu ↦
        (Finset.mem_sdiff.mp hu).2 hi
      have h := mixed u (t \ u) hd (by rwa [he])
      rwa [← Finset.card_union_of_disjoint hd, he] at h
    _ = _ := by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
      norm_num

/-- Two copies of the pinned law. Compare the first spin to the negative of the
second. Only the sites that actually disagree need an earlier predecessor. -/
structure Reveal (W : Type*) [MeasurableSpace W] (ν : Measure Z) (Y : Z → U)
    (S : Finset Site) (N d : ℕ) (good : Site → Prop) (ρ : ℝ) where
  law : Measure W
  prob : IsProbabilityMeasure law
  left : W → Z
  right : W → Z
  first : MeasurePreserving left law ν
  second : MeasurePreserving right law ν
  marked : Site → Set W
  measurable : ∀ u, MeasurableSet (marked u)
  rank : W → Site → ℕ
  start : ∀ᵐ w ∂law, Y (left w) ≠ -Y (right w) →
    ∃ u ∈ S, w ∈ marked u ∧ rank w u ≤ N
  step : ∀ᵐ w ∂law, ∀ u, w ∈ marked u → radius u < d →
    ∃ v ∈ neighbors u, w ∈ marked v ∧ rank w v < rank w u
  rare : ∀ t : Finset Site, (∀ i ∈ t, good i) →
    law.real (⋂ i ∈ t, marked i) ≤ ρ ^ t.card

omit [StandardBorelSpace Z] [Nonempty ι] in
/-- The two copies cancel off the exceptional event. Each marginal is the given
pinned law, so the factor two in the difference estimate cancels exactly. -/
theorem odd_of_coupling {ν : Measure Z} {γ : Measure W} [IsProbabilityMeasure γ]
    {l r : W → Z} (hl : MeasurePreserving l γ ν) (hr : MeasurePreserving r γ ν)
    {Y : Z → U} (hY : StronglyMeasurable fun z ↦ (Y z : Mat))
    {E : Set W} (he : MeasurableSet E) (agree : ∀ᵐ w ∂γ, w ∉ E → Y (l w) = -Y (r w))
    {b : ℝ} (hb : γ.real E ≤ b) : OddBound ν Y b := by
  intro f hf ho h1
  let g := fun z ↦ f (Y z)
  have hm : Measurable g := hf.measurable.comp (show Measurable Y from hY.measurable.subtype_mk)
  have hi (t : W → Z) (ht : MeasurePreserving t γ ν) :
      Integrable (fun w ↦ g (t w)) γ :=
    Integrable.of_bound (hm.comp ht.measurable).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using h1 (Y (t w)))
  have eq (t : W → Z) (ht : MeasurePreserving t γ ν) :
      (∫ w, g (t w) ∂γ) = ∫ z, g z ∂ν := by
    rw [← ht.map_eq, integral_map ht.measurable.aemeasurable hm.aestronglyMeasurable]
  have bd : ∀ᵐ w ∂γ, ‖g (l w) + g (r w)‖ ≤ E.indicator (fun _ ↦ (2 : ℝ)) w := by
    filter_upwards [agree] with w hw
    rw [Real.norm_eq_abs]
    by_cases hw' : w ∈ E
    · rw [Set.indicator_of_mem hw']
      exact (abs_add_le _ _).trans ((add_le_add (h1 _) (h1 _)).trans (by norm_num))
    · simp [Set.indicator_of_notMem hw', g, hw hw', ho]
  have h := norm_integral_le_of_norm_le ((integrable_const _).indicator he) bd
  rw [integral_add (hi l hl) (hi r hr), eq l hl, eq r hr, ← two_mul,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    integral_indicator_const _ he, smul_eq_mul] at h
  change |∫ z, g z ∂ν| ≤ b
  linarith

omit [StandardBorelSpace Z] [Nonempty ι] [MeasurableSpace Ω] in
/-- Local reveal conditions imply the pinned scalar bound, with no independence
assumption on the disagreements. -/
theorem Reveal.odd {ν : Measure Z} {Y : Z → U} {bad : (Σ _ : Fin n, Site) → Set Ω}
    {ρ : ℝ} {x : Ω} {j : Fin n}
    (c : Reveal W ν Y S N d (fun i ↦ x ∉ bad ⟨j, i⟩) ρ)
    (hY : StronglyMeasurable fun z ↦ (Y z : Mat)) :
    OddBound ν Y (pathSum S N d bad ρ x j) := by
  classical
  have : IsProbabilityMeasure c.law := c.prob
  let selected := fun p : ↥(paths S N d) ↦ (sites p).filter fun i ↦ x ∉ bad ⟨j, i⟩
  let E := fun p ↦ ⋂ i ∈ selected p, c.marked i
  refine odd_of_coupling c.first c.second hY (E := ⋃ p, E p) ?_ ?_ ?_
  · exact MeasurableSet.iUnion fun p ↦
      (selected p).measurableSet_biInter fun i _ ↦ c.measurable i
  · filter_upwards [c.start, c.step] with w hstart hstep
    intro hw
    by_contra h
    obtain ⟨u, hu, hd, hr⟩ := hstart h
    obtain ⟨p, hp⟩ := escape (D := fun v ↦ w ∈ c.marked v) (rank := c.rank w) hstep hd hu hr
    exact hw (Set.mem_iUnion.mpr ⟨p, Set.mem_iInter₂.mpr fun i hi ↦
      hp i (Finset.mem_filter.mp hi).1⟩)
  · refine (measureReal_iUnion_fintype_le E).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    exact c.rare (selected p) fun _ hi ↦ (Finset.mem_filter.mp hi).2

section Torus

open SKEFTHawking.ADW.FiniteGrassmannCoframe (SU2)
open GaussianField (FinLatticeSites)

variable {L : ℕ} [NeZero L]

abbrev Field (L : ℕ) := LatticeLink 3 L → SU2

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U₂" => unitary (Matrix (Fin 2) (Fin 2) ℂ)

/-- Vertical link in the plane based at o, at time j and horizontal offset u. -/
def vertical (o : FinLatticeSites 3 L) (j : ℕ) (u : Site) : LatticeLink 3 L :=
  ⟨![o 0 + u.1, o 1 + u.2, o 2 + j], 2⟩

omit [NeZero L] in
private theorem cast_inj {i k : ℤ} (h : (i : ZMod L) = k) (hsmall : (k - i).natAbs < L) :
    i = k := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  by_contra hn
  have := Nat.le_of_dvd (show 0 < (k - i).natAbs by omega) (Int.natAbs_dvd_natAbs.mpr hd)
  omega

omit [NeZero L] in
/-- The open square embeds even at the antipodal separation. The east pin remains
outside the image since its distance is exactly the radius. -/
theorem chart_inj (o : FinLatticeSites 3 L) (j : ℕ) {R : ℕ} (hR : 2 * R ≤ L)
    {u v : Site} (hu : radius u < R) (hv : radius v ≤ R)
    (h : vertical o j u = vertical o j v) : u = v := by
  have hx := congrArg (fun l : LatticeLink 3 L ↦ l.site 0) h
  have hy := congrArg (fun l : LatticeLink 3 L ↦ l.site 1) h
  simp [vertical] at hx hy
  unfold radius at hu hv
  exact Prod.ext (cast_inj hx (by omega)) (cast_inj hy (by omega))

omit [NeZero L] in
/-- The slab labels do not repeat across the periodic time seam. -/
theorem distinct_times (o : FinLatticeSites 3 L) (hn : n ≤ L) :
    Function.Injective (fun j : Fin n ↦ (vertical o j.val (0, 0)).site 2) := by
  intro i j h
  simp [vertical] at h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  exact Fin.ext this

omit [NeZero L] in
/-- Fundamental unitary matrix on one link. -/
def link (l : LatticeLink 3 L) (z : Field L) : U₂ :=
  ⟨(z l).val, (Matrix.mem_specialUnitaryGroup_iff.mp (z l).property).1⟩

abbrev fields (L : ℕ) : MeasurableSpace (Field L) := inferInstance

/-- Observe all links except the open square of vertical spins at time j. -/
def exterior (o : FinLatticeSites 3 L) (j R : ℕ) :
    {m : MeasurableSpace (Field L) // m ≤ fields L} :=
  let outside := {l : LatticeLink 3 L // ∀ u, radius u < R → vertical o j u ≠ l}
  let restrict := fun z : Field L ↦ fun l : outside ↦ z l.val
  ⟨MeasurableSpace.comap restrict (inferInstance : MeasurableSpace (outside → SU2)),
    (show Measurable restrict from Measurable.of_eval fun l ↦ measurable_pi_apply l.val).comap_le⟩

omit [NeZero L] in
/-- Exterior measurability of the other rail, discharged by the torus geometry. -/
theorem visible (o : FinLatticeSites 3 L) (j : ℕ) {R : ℕ} (hR : 2 * R ≤ L) :
    StronglyMeasurable[(exterior o j R).val] fun z ↦ (link (vertical o j (R, 0)) z : M₂) := by
  let outside := {l : LatticeLink 3 L // ∀ u, radius u < R → vertical o j u ≠ l}
  let restrict := fun z : Field L ↦ fun l : outside ↦ z l.val
  have hout : ∀ u, radius u < R → vertical o j u ≠ vertical o j (R, 0) := by
    intro u hu eq
    have e := chart_inj o j hR hu (by simp [radius]) eq
    simp [e, radius] at hu
  let l : outside := ⟨vertical o j (R, 0), hout⟩
  have hm : @Measurable _ _ (exterior o j R).val _ restrict := measurable_iff_comap_le.mpr le_rfl
  change StronglyMeasurable[(exterior o j R).val] fun z ↦ (restrict z l).val
  exact (continuous_subtypeVal.measurable.comp ((measurable_pi_apply l).comp hm)).stronglyMeasurable

/-- Ordered positive horizontal rail at time j. -/
def across (o : FinLatticeSites 3 L) (j R : ℕ) (H : Field L) : U₂ :=
  rail fun i : Fin R ↦ link ⟨(vertical o j (i.val, 0)).site, 0⟩ H

omit [NeZero L] in
private theorem continuous_rail {B : Type*} [TopologicalSpace B]
    (X : Fin n → B → U₂) (hx : ∀ i, Continuous fun z ↦ (X i z : M₂)) :
    Continuous fun z ↦ (rail (fun i ↦ X i z) : M₂) := by
  induction n with
  | zero => simp only [rail, List.ofFn_zero, List.prod_nil]; exact continuous_const
  | succ n ih =>
    simp only [rail, List.ofFn_succ, List.prod_cons, Submonoid.coe_mul]
    exact (hx 0).mul (ih (X ∘ Fin.succ) fun i ↦ hx _)

omit [NeZero L] in
private theorem continuous_link (l : LatticeLink 3 L) :
    Continuous fun z ↦ (link l z : M₂) :=
  show Continuous (fun z : Field L ↦ (z l).val) from
    continuous_subtypeVal.comp (continuous_apply l)

omit [NeZero L] in
private theorem continuous_across (o : FinLatticeSites 3 L) (j R : ℕ) :
    Continuous fun H ↦ (across o j R H : M₂) :=
  continuous_rail (fun i : Fin R ↦ link ⟨(vertical o j (i.val, 0)).site, 0⟩)
    (fun _ ↦ continuous_link _)

/-- Bottom, up at R, reversed top, down at zero. -/
def loop (o : FinLatticeSites 3 L) (R n : ℕ) (H : Field L) : ℝ :=
  readout ((across o 0 R H : M₂) * rectangle
    (fun i : Fin n ↦ link (vertical o i.val (R, 0)) H)
    (fun i : Fin n ↦ link (vertical o i.val (0, 0)) H)
    (star (across o n R H)))

omit [NeZero L] in
theorem continuous_loop (o : FinLatticeSites 3 L) (R n : ℕ) :
    Continuous (loop o R n) := by
  have h (u : Site) := continuous_rail (fun i : Fin n ↦ link (vertical o i.val u))
    (fun i ↦ continuous_link _)
  have hr : Continuous (readout (ι := Fin 2)) := by unfold readout; fun_prop
  exact hr.comp ((continuous_across o 0 R).mul
    (((h (R, 0)).mul (continuous_across o n R).star).mul (h (0, 0)).star))

/-- Replace the vertical coordinates in the chosen layers using one joint sample
per layer. Fields outside these coordinates remain untouched. -/
def refresh (o : FinLatticeSites 3 L) (H : Field L) (z : Fin n → Field L) : Field L :=
  fun l ↦ if l.dir = 2 then
    Function.extend (fun i : Fin n ↦ (vertical o i.val (0, 0)).site 2) z
      (fun _ ↦ H) (l.site 2) l
    else H l

omit [NeZero L] in
private theorem refresh_vertical (o : FinLatticeSites 3 L) (hn : n ≤ L)
    (H : Field L) (z : Fin n → Field L) (i : Fin n) (u : Site) :
    link (vertical o i.val u) (refresh o H z) = link (vertical o i.val u) (z i) := by
  have h := (distinct_times o hn).extend_apply z (fun _ ↦ H) i
  unfold link refresh
  simp only [show (vertical o i.val u).dir = 2 by rfl, ↓reduceIte]
  exact Subtype.ext (congrArg (fun K : Field L ↦ (K (vertical o i.val u)).val) h)

omit [NeZero L] in
/-- Resampling the actual links produces the ordered slab observable pointwise
under the product integral. -/
theorem refresh_loop (o : FinLatticeSites 3 L) (R : ℕ) (hn : n ≤ L)
    (H : Field L) (ν : Fin n → Measure (Field L)) :
    (∫ z, loop o R n (refresh o H z) ∂Measure.pi ν) =
      wilson ν (fun i ↦ link (vertical o i.val (R, 0))) (fun i ↦ link (vertical o i.val (0, 0)))
        (star (across o n R H)) (across o 0 R H) := by
  unfold loop wilson
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [refresh_vertical o hn]
  rfl

variable [Fintype (LatticeLink 3 L)]

open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin (su2Haar)

/-- The finite anisotropic Wilson law with the unnormalized trace convention. -/
def gaugeLaw (L : ℕ) [NeZero L] [Fintype (LatticeLink 3 L)] (βh βv : ℝ) : Measure (Field L) :=
  (Measure.pi fun _ : LatticeLink 3 L ↦ su2Haar).tilted fun z ↦ -FiniteRarity.cost βh βv z

omit [Fintype (LatticeLink 3 L)] in
private theorem continuous_logWeight (βh βv : ℝ) :
    Continuous (fun z : Field L ↦ -FiniteRarity.cost βh βv z) := by
  have hch : Continuous FiniteRarity.chord :=
    ADW.QuaternionSU2Sphere.sphereHomeomorphSU2.symm.continuous.dist continuous_const
  simp only [FiniteRarity.cost, FiniteRarity.trace_deficit, plaquetteHolonomy]
  fun_prop

instance gaugeLaw_probability (βh βv : ℝ) : IsProbabilityMeasure (gaugeLaw L βh βv) := by
  have hc := continuous_logWeight (L := L) βh βv
  exact isProbabilityMeasure_tilted
    ((Real.continuous_exp.comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- At fixed field the vertical law still needs identification. This is a
resampling statement for continuous observables, with all the plane links retained. -/
def Resamples (μ : Measure (Field L)) (o : FinLatticeSites 3 L)
    (κ : Fin n → Kernel (Field L) (Field L)) : Prop :=
  ∀ f : Field L → ℝ, Continuous f →
    (∫ H, f H ∂μ) = ∫ H, ∫ z, f (refresh o H z) ∂Measure.pi (fun j ↦ κ j H) ∂μ

/-- The starting square, rare events and reveal law may depend on the rectangle.
Only the length scales and the probability bounds need to be uniform. -/
structure Transmission (W : Type*) [MeasurableSpace W]
    (μ : Measure (Field L)) (o : FinLatticeSites 3 L) (R n d a : ℕ) where
  κ : Fin n → Kernel (Field L) (Field L)
  markov : ∀ j, IsMarkovKernel (κ j)
  resample : Resamples μ o κ
  starts : Finset Site
  size : starts.card ≤ 16
  near : ∀ x ∈ starts, radius x ≤ a
  N : ℕ
  bad : (Σ _ : Fin n, Site) → Set (Field L)
  measurable : ∀ i, MeasurableSet (bad i)
  joint : ∀ t : Finset (Σ _ : Fin n, Site), μ.real (⋂ i ∈ t, bad i) ≤ (1 / 32) ^ t.card
  reveal : ∀ᵐ H ∂μ, ∀ j, ∀ᵐ z ∂κ j H, Nonempty (Reveal W
    (condExpKernel (κ j H) (exterior o j.val R).val z) (link (vertical o j.val (0, 0)))
    starts N d (fun i ↦ H ∉ bad ⟨j, i⟩) (1 / 16))

omit [NeZero L] in
/-- Apply the path and matrix bounds to the actual SU(2) link observable. -/
theorem Transmission.bound {μ : Measure (Field L)} [IsProbabilityMeasure μ]
    {o : FinLatticeSites 3 L} {R : ℕ} (hR : 2 * R ≤ L) (hn : n ≤ L) (hd : a ≤ d)
    (t : Transmission W μ o R n d a) :
    |∫ H, loop o R n H ∂μ| ≤ (8 * (3 / 4) ^ (d + 1 - a)) ^ n := by
  have : ∀ j, IsMarkovKernel (t.κ j) := t.markov
  rw [t.resample _ (continuous_loop o R n)]
  simp_rw [refresh_loop o R hn]
  refine wilson_le (N := t.N) t.κ (fun _ j ↦ link (vertical o j.val (R, 0)))
    (fun _ j ↦ link (vertical o j.val (0, 0))) (fun H ↦ star (across o n R H))
    (across o 0 R)
    (fun _ ↦ (continuous_link _).stronglyMeasurable.comp_measurable measurable_snd)
    (fun _ ↦ (continuous_link _).stronglyMeasurable.comp_measurable measurable_snd)
    (continuous_across o n R).star.stronglyMeasurable
    (continuous_across o 0 R).stronglyMeasurable t.size t.near hd t.measurable
    (by norm_num) le_rfl t.joint ?_
  filter_upwards [t.reveal] with H hH
  intro j
  refine ⟨exterior o j.val R, visible o j.val hR, ?_⟩
  filter_upwards [hH j] with z hz
  obtain ⟨c⟩ := hz
  exact c.odd (continuous_link _).stronglyMeasurable

end Torus

section Pairing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {ν₀ : Measure G} [IsProbabilityMeasure ν₀]
  [Measure.IsMulLeftInvariant ν₀]

/-- Signed mean of the two orientations at log-weight difference t. -/
def bias (t : ℝ) : ℝ := (Real.exp t - 1) / (Real.exp t + 1)

private theorem bias_mono : Monotone bias := by
  intro x y h
  unfold bias
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_le_exp.mpr h]

theorem abs_bias {t B : ℝ} (h : |t| ≤ B) : |bias t| ≤ bias B := by
  have he : bias (-B) = -bias B := by
    rw [bias, bias, Real.exp_neg]
    have := Real.exp_pos B
    field_simp
    ring
  apply abs_le.mpr
  exact ⟨he.symm.le.trans (bias_mono (abs_le.mp h).1), bias_mono (abs_le.mp h).2⟩

private theorem balance (a b : ℝ) :
    Real.exp a * (1 - bias (a - b)) = Real.exp b * (1 - bias (b - a)) := by
  rw [bias, bias, Real.exp_sub, Real.exp_sub]
  have := Real.exp_pos a
  have := Real.exp_pos b
  field_simp
  ring

omit [IsProbabilityMeasure ν₀] in
private theorem pair_eq [IsFiniteMeasure ν₀] {S F : G → ℝ} (hS : Continuous S)
    (hF : Continuous F) {g : G} (hg : g * g = 1) (hf : ∀ x, F (g * x) = -F x) :
    (∫ x, F x ∂ν₀.tilted S) = ∫ x, F x * bias (S x - S (g * x)) ∂ν₀.tilted S := by
  have hb : Continuous fun x ↦ F x * bias (S x - S (g * x)) := by
    unfold bias
    fun_prop (disch := intro; positivity)
  rw [← sub_eq_zero, ← integral_sub
    (hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hb.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), integral_tilted]
  apply integral_eq_zero_of_mul_left_eq_neg (g := g)
  intro x
  simp only [smul_eq_mul, ← mul_assoc g g x, hg, one_mul, hf]
  have h := balance (S x) (S (g * x))
  generalize (∫ x, Real.exp (S x) ∂ν₀) = z
  linear_combination (F x / z) * h

/-- Distinct involutions need only preserve each other's log-weight differences.
No independence of the marks under the tilted law is required. -/
theorem paired_bound {S F : G → ℝ} (hS : Continuous S) (hF : Continuous F)
    (hf : ∀ x, |F x| ≤ 1) (g : Fin n → G)
    (sq : ∀ i, g i * g i = 1) (odd : ∀ i x, F (g i * x) = -F x)
    {B : ℝ} (diff : ∀ i x, |S x - S (g i * x)| ≤ B)
    (cross : ∀ i j, i ≠ j → ∀ x, S (g j * x) - S (g i * (g j * x)) = S x - S (g i * x)) :
    |∫ x, F x ∂ν₀.tilted S| ≤ bias B ^ n := by
  let w := fun i x ↦ bias (S x - S (g i * x))
  let f := fun (s : Finset (Fin n)) x ↦ F x * ∏ i ∈ s, w i x
  have hc (s) : Continuous (f s) := by
    unfold f w bias
    fun_prop (disch := intro; positivity)
  have eq (s : Finset (Fin n)) : (∫ x, F x ∂ν₀.tilted S) = ∫ x, f s x ∂ν₀.tilted S := by
    induction s using Finset.induction_on with
    | empty => simp [f]
    | @insert i s hi ih =>
      have ho (x) : f s (g i * x) = -f s x := by
        have he : ∏ j ∈ s, w j (g i * x) = ∏ j ∈ s, w j x :=
          Finset.prod_congr rfl fun j hj ↦
            congrArg bias (cross j i (by rintro rfl; contradiction) x)
        simp only [f, he, odd, neg_mul]
      rw [ih, pair_eq hS (hc s) (sq i) ho]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [f, Finset.prod_insert hi, w]
      ring
  have : IsProbabilityMeasure (ν₀.tilted S) := isProbabilityMeasure_tilted
    ((Real.continuous_exp.comp hS).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [eq Finset.univ, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := bias B ^ n) ?_).trans_eq (by simp)
  refine ae_of_all _ fun x ↦ ?_
  unfold f
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ abs_nonneg (w i x))
    (fun i _ ↦ abs_bias (diff i x))
  simpa using mul_le_mul (hf x) h (by positivity) zero_le_one

end Pairing

section Signs

open SKEFTHawking.ADW.FiniteGrassmannCoframe (SU2 minusIdentitySU2)
open GaussianField (FinLatticeSites)

variable {L : ℕ}
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U₂" => unitary (Matrix (Fin 2) (Fin 2) ℂ)

def flip (x : FinLatticeSites 3 L) : Field L :=
  fun l ↦ if l = ⟨x, 2⟩ then minusIdentitySU2 else 1

private theorem flip_sq (x : FinLatticeSites 3 L) : flip x * flip x = 1 := by
  funext l
  simp only [Pi.mul_apply, flip, Pi.one_apply]
  split
  · apply Subtype.ext
    change (-1 : M₂) * (-1) = 1
    simp
  · exact one_mul _

private theorem fixed_link {x : FinLatticeSites 3 L} {l : LatticeLink 3 L}
    (h : l ≠ ⟨x, 2⟩) (z : Field L) : (flip x * z) l = z l := by
  simp [flip, h]

private theorem fixed_read {x : FinLatticeSites 3 L} {l : LatticeLink 3 L}
    (h : l ≠ ⟨x, 2⟩) (z : Field L) : link l (flip x * z) = link l z := by
  unfold link
  exact Subtype.ext (congrArg (fun u : SU2 ↦ u.val) (fixed_link h z))

private theorem neg_read (x : FinLatticeSites 3 L) (z : Field L) :
    link ⟨x, 2⟩ (flip x * z) = -link ⟨x, 2⟩ z := by
  apply Subtype.ext
  simp only [link, Pi.mul_apply, flip, ↓reduceIte]
  change (-1 : M₂) * (z ⟨x, 2⟩).val = -(z ⟨x, 2⟩).val
  simp

private theorem rail_neg (X Y : Fin n → U₂) (i : Fin n)
    (he : X i = -Y i) (h : ∀ j, j ≠ i → X j = Y j) :
    (rail X : M₂) = -(rail Y : M₂) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [rail, List.ofFn_succ, List.prod_cons, Submonoid.coe_mul]
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin n ↦ X j.succ) = fun j ↦ Y j.succ :=
        funext fun j ↦ h _ (Fin.succ_ne_zero j)
      rw [he, ht]
      exact neg_mul _ _
    | succ i =>
      have ht := ih (X ∘ Fin.succ) (Y ∘ Fin.succ) i he
        (fun j hj ↦ h j.succ (by simpa))
      rw [h _ (Fin.succ_ne_zero i).symm, ← mul_neg]
      exact congrArg ((Y 0 : M₂) * ·) ht

private theorem fixed_across (x o : FinLatticeSites 3 L) (j R : ℕ) (z : Field L) :
    across o j R (flip x * z) = across o j R z := by
  apply congrArg rail
  funext i
  exact fixed_read (by simp) z

/-- Negating just one vertical link on the far rail changes the sign of the loop.
Distinct times and positive shortest separation prevent a second occurrence. -/
theorem loop_odd (o : FinLatticeSites 3 L) {R : ℕ} (hr : 0 < R) (hR : 2 * R ≤ L)
    (hn : n ≤ L) (i : Fin n) (z : Field L) :
    loop o R n (flip (vertical o i.val (R, 0)).site * z) = -loop o R n z := by
  let x := (vertical o i.val (R, 0)).site
  have time (j : Fin n) (u : Site) (h : vertical o j.val u = ⟨x, 2⟩) : j = i :=
    distinct_times o hn (by
      have ht := congrArg (fun l : LatticeLink 3 L ↦ l.site 2) h
      exact ht)
  have hy (j : Fin n) : vertical o j.val (0, 0) ≠ ⟨x, 2⟩ := by
    intro he
    have hj := time j _ he
    subst j
    have hh := chart_inj o i.val hR (u := (0, 0)) (v := (R, 0))
      (by simpa [radius]) (by simp [radius]) he
    simp at hh
    omega
  have hx := rail_neg (fun j : Fin n ↦ link (vertical o j.val (R, 0)) (flip x * z))
    (fun j ↦ link (vertical o j.val (R, 0)) z) i (neg_read x z)
    fun j hj ↦ fixed_read (fun h ↦ hj (time j _ h)) z
  have ht := funext fun j ↦ fixed_read (hy j) z
  unfold loop rectangle
  rw [fixed_across, fixed_across, hx, ht, neg_mul, neg_mul, mul_neg]
  simp [readout, neg_div]

private def face (z : Field L) (p : LatticePlaquette 3 L) : ℝ :=
  2 - (plaquetteHolonomy z p).val.trace.re

private theorem face_range (z : Field L) (p : LatticePlaquette 3 L) :
    0 ≤ face z p ∧ face z p ≤ 4 := by
  let g := plaquetteHolonomy (G := SU2) z p
  let u : U₂ := ⟨g.val, (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1⟩
  have h := (abs_readout_le (u : M₂)).trans (CStarRing.norm_coe_unitary_le_one u)
  rw [readout, Fintype.card_fin, abs_le] at h
  change 0 ≤ 2 - (u : M₂).trace.re ∧ 2 - (u : M₂).trace.re ≤ 4
  push_cast at h
  constructor <;> linarith

private theorem plane_fixed (x y : FinLatticeSites 3 L) (z : Field L) :
    face (flip x * z) ⟨y, 0, 1, by decide⟩ = face z ⟨y, 0, 1, by decide⟩ := by
  simp [face, plaquetteHolonomy, LatticePlaquette.boundaryLinks, flip]

private def wall (a : Fin 3) (ha : a < 2) (y : FinLatticeSites 3 L) (z : Field L) :=
  face z ⟨y, a, 2, ha⟩

private theorem wall_fixed {x y : FinLatticeSites 3 L} {a : Fin 3} (ha : a < 2)
    (h : y ≠ x) (hs : siteShift 3 L y a ≠ x) (z : Field L) :
    wall a ha y (flip x * z) = wall a ha y z := by
  simp [wall, face, plaquetteHolonomy, LatticePlaquette.boundaryLinks, flip, ha.ne, h, hs]

private theorem wall_time {x y : FinLatticeSites 3 L} {a : Fin 3} (ha : a < 2)
    (h : y 2 ≠ x 2) (z : Field L) : wall a ha y (flip x * z) = wall a ha y z := by
  apply wall_fixed (x := x) (y := y) ha (fun e ↦ h (congrFun e 2))
  intro he
  apply h
  simpa [siteShift, ha.ne'] using congrFun he 2

variable [NeZero L]

private def diffWall (a : Fin 3) (ha : a < 2) (x : FinLatticeSites 3 L) (z : Field L) :=
  ∑ y, (wall a ha y (flip x * z) - wall a ha y z)

private theorem two_faces (a : Fin 3) (ha : a < 2) (x : FinLatticeSites 3 L) (z : Field L) :
    |diffWall a ha x z| ≤ 8 := by
  let t := (Finset.univ : Finset (FinLatticeSites 3 L)).filter fun y ↦
    y = x ∨ siteShift 3 L y a = x
  have ht : t.card ≤ 2 := by
    have he : t ⊆ insert x (Finset.univ.filter fun y ↦ siteShift 3 L y a = x) := by
      simp [t, Finset.subset_iff]
    refine (Finset.card_le_card he).trans ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ (Finset.card_le_one.mpr ?_)
    intro u hu v hv
    exact siteShift_injective a ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  unfold diffWall
  rw [← Finset.sum_subset (Finset.subset_univ t) (by
    intro y _ hy
    simp [t] at hy
    exact sub_eq_zero.mpr (wall_fixed ha hy.1 hy.2 z))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _y ∈ t, (4 : ℝ) := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      unfold wall
      have h := face_range (flip x * z) ⟨y, a, 2, ha⟩
      have h' := face_range z ⟨y, a, 2, ha⟩
      rw [abs_le]
      constructor <;> linarith
    _ ≤ 8 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have : (t.card : ℝ) ≤ 2 := by exact_mod_cast ht
      linarith

private theorem cross_wall (a : Fin 3) (ha : a < 2) {x v : FinLatticeSites 3 L}
    (h : x 2 ≠ v 2) (z : Field L) : diffWall a ha x (flip v * z) = diffWall a ha x z := by
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y 2 = x 2
  · have hv := hy ▸ h
    have comm : flip x * (flip v * z) = flip v * (flip x * z) := by
      funext l
      by_cases hl : l = ⟨x, 2⟩
      · have h' : l ≠ ⟨v, 2⟩ := by
          subst l
          exact fun he ↦ h (congrArg (fun k : LatticeLink 3 L ↦ k.site 2) he)
        simp [Pi.mul_apply, flip, h']
      · simp [Pi.mul_apply, flip, hl]
    rw [comm, wall_time ha hv (flip x * z), wall_time ha hv]
  · rw [wall_time ha hy, wall_time ha hy, sub_self, sub_self]

private theorem cost_diff (βh βv : ℝ) (x : FinLatticeSites 3 L) (z : Field L) :
    -FiniteRarity.cost βh βv z - -FiniteRarity.cost βh βv (flip x * z) =
      βv * (diffWall 0 (by decide) x z + diffWall 1 (by decide) x z) := by
  unfold FiniteRarity.cost diffWall
  rw [neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  unfold wall face
  have he := plane_fixed x y z
  unfold face at he
  dsimp only
  rw [he]
  ring

omit [NeZero L] in
theorem abs_loop_le (o : FinLatticeSites 3 L) (R n : ℕ) (z : Field L) :
    |loop o R n z| ≤ 1 := by
  refine (abs_readout_le _).trans ?_
  exact CStarRing.norm_coe_unitary_le_one
    (across o 0 R z * (rail (fun i : Fin n ↦ link (vertical o i.val (R, 0)) z) *
      star (across o n R z) * star (rail (fun i : Fin n ↦ link (vertical o i.val (0, 0)) z))))

variable [Fintype (LatticeLink 3 L)]

/-- Exponential suppression with height under the actual finite Wilson measure.
Only the vertical coupling enters the bound. No mixing or resampling input is needed. -/
theorem height_bound (βh : ℝ) {βv : ℝ} (hv : 0 ≤ βv) (o : FinLatticeSites 3 L)
    {R : ℕ} (hr : 0 < R) (hR : 2 * R ≤ L) (hn : n ≤ L) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ bias (16 * βv) ^ n := by
  let x := fun i : Fin n ↦ (vertical o i.val (R, 0)).site
  have hc := continuous_logWeight (L := L) βh βv
  unfold gaugeLaw
  refine paired_bound hc (continuous_loop o R n) (abs_loop_le o R n) (fun i ↦ flip (x i))
    (fun i ↦ flip_sq _) (loop_odd o hr hR hn) ?_ ?_
  · intro i z
    rw [cost_diff, abs_mul, abs_of_nonneg hv, mul_comm (16 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hv
    exact (abs_add_le _ _).trans ((add_le_add (two_faces _ _ _ _) (two_faces _ _ _ _)).trans
      (by norm_num))
  · intro i j hij z
    have ht : x i 2 ≠ x j 2 := fun h ↦ hij (distinct_times o hn h)
    rw [cost_diff, cost_diff, cross_wall _ _ ht, cross_wall _ _ ht]

end Signs

/-- Horizontal separation at which the path estimate takes over. The grid step
is at most 2s and the outer collar costs w coarse steps. -/
def cutoff (s a w : ℕ) : ℕ := 4 * s * (a + w + 8)

/-- A rate independent of the volume, loop size and horizontal coupling. -/
def rate (βv : ℝ) (s a w : ℕ) : ℝ :=
  min ((1 - bias (16 * βv)) / cutoff s a w) (Real.log (4 / 3) / (4 * s))

private theorem bias_lt (x : ℝ) : bias x < 1 := by
  rw [bias, div_lt_iff₀ (by positivity)]
  linarith

theorem rate_pos (βv : ℝ) {s : ℕ} (hs : 0 < s) (a w : ℕ) : 0 < rate βv s a w := by
  have h := sub_pos.mpr (bias_lt (16 * βv))
  have hl := Real.log_pos (show (1 : ℝ) < 4 / 3 by norm_num)
  unfold rate cutoff
  positivity

private theorem small_width {βv : ℝ} (hv : 0 ≤ βv) {s R a w : ℕ} (hs : 0 < s)
    (h : R < cutoff s a w) (n : ℕ) :
    bias (16 * βv) ^ n ≤ Real.exp (-rate βv s a w * R * n) := by
  have hb : 0 ≤ bias (16 * βv) := by
    have := bias_mono (show (0 : ℝ) ≤ 16 * βv by positivity)
    simpa [bias] using this
  have he : rate βv s a w * R ≤ 1 - bias (16 * βv) := by
    have he : rate βv s a w ≤ (1 - bias (16 * βv)) / cutoff s a w := min_le_left _ _
    have hc : 0 < (cutoff s a w : ℝ) := by unfold cutoff; positivity
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h.le : (R : ℝ) ≤ cutoff s a w)
      (rate_pos βv hs a w).le).trans ((le_div_iff₀ hc).mp he)
  rw [mul_comm _ (n : ℝ), Real.exp_natCast_mul]
  apply pow_le_pow_left₀ hb
  linarith [Real.add_one_le_exp (-rate βv s a w * R)]

private theorem large_width {s R a w : ℕ} (hs : 0 < s) (h : cutoff s a w ≤ R)
    (βv : ℝ) (n : ℕ) :
    (8 * ((3 : ℝ) / 4) ^ (R / (2 * s) - w + 1 - a)) ^ n ≤
      Real.exp (-rate βv s a w * R * n) := by
  have hs' : 0 < (s : ℝ) := by positivity
  have hq : R < (R / (2 * s) + 1) * (2 * s) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 * s)).mp (by omega)
  have ht : (R : ℝ) < ((R / (2 * s) : ℕ) + 1 : ℝ) * (2 * s) := by exact_mod_cast hq
  have hu : R / (2 * s : ℝ) < (R / (2 * s) : ℕ) + 1 := (div_lt_iff₀ (by positivity)).mpr ht
  have hl : R / (2 * s : ℝ) - (a + (w : ℝ)) ≤ ↑(R / (2 * s) - w + 1 - a : ℕ) := by
    have he : ((R / (2 * s) : ℕ) : ℝ) + 1 ≤ ↑(R / (2 * s) - w + 1 - a : ℕ) + a + (w : ℝ) := by
      exact_mod_cast (show R / (2 * s) + 1 ≤ R / (2 * s) - w + 1 - a + a + w by omega)
    linarith
  refine (AnnealedPathBound.tail_le_exp n hs' hl ?_).trans ?_
  · unfold cutoff at h
    exact_mod_cast h
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity)) (by positivity)

open GaussianField (FinLatticeSites)

/-- Conditional finite area law. For short separations the premise is vacuous.
For larger ones the only probabilistic inputs are the resampling identity,
joint bad-event estimate and local two-copy reveal conditions in `Transmission`.
The rate is strictly positive for positive grid scale by `rate_pos`. -/
theorem area_law {L : ℕ} [NeZero L] [Fintype (LatticeLink 3 L)]
    (βh : ℝ) {βv : ℝ} (hv : 0 ≤ βv) (o : FinLatticeSites 3 L)
    {s R a w : ℕ} (hs : 0 < s) (hr : 0 < R) (hR : 2 * R ≤ L) (hn : n ≤ L)
    (large : cutoff s a w ≤ R → Nonempty (Transmission W (gaugeLaw L βh βv)
      o R n (R / (2 * s) - w) a)) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ Real.exp (-rate βv s a w * R * n) := by
  rcases lt_or_ge R (cutoff s a w) with h | h
  · exact (height_bound βh hv o hr hR hn).trans (small_width hv hs h n)
  obtain ⟨t⟩ := large h
  have hd : a + w ≤ R / (2 * s) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    refine le_trans ?_ h
    unfold cutoff
    nlinarith
  exact (t.bound hR hn (by omega)).trans (large_width hs h βv n)

end SKEFTHawking.LatticeGauge.CoarseWilson
