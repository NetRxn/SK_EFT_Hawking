import SKEFTHawking.LatticeGauge.CoarseWilson

/-!
# Packing horizontal witnesses for finite Wilson slabs

Horizontal face anchors live on two time levels of each slab. We count possible
differences before torus reduction, so adjacent slabs can share horizontal faces,
including at the periodic seam. The input is a joint estimate for distinct
horizontal faces under one law. No independence or coupling construction is assumed.
-/

open MeasureTheory Finset

noncomputable section

namespace SKEFTHawking.LatticeGauge.CoarseWilson

open AnnealedPathBound
open GaussianField (FinLatticeSites)

variable {L n R D : ℕ}

/-- Center of a coarse box, allowing nonuniform horizontal grid spacing. -/
def center (o : FinLatticeSites 3 L) (X Y : ℤ → ℤ) (i : Σ _ : Fin n, Site) :
    FinLatticeSites 3 L :=
  (vertical o i.1.val (X i.2.1, Y i.2.2)).site

/-- Distinct vertices in the open chart have distinct anchors, even at full height. -/
theorem center_injOn (o : FinLatticeSites 3 L) {X Y : ℤ → ℤ}
    (hx : StrictMono X) (hy : StrictMono Y) (hR : 2 * R ≤ L) (hn : n ≤ L)
    {A : Set (Σ _ : Fin n, Site)}
    (inside : ∀ i ∈ A, radius (X i.2.1, Y i.2.2) < R) :
    Set.InjOn (center o X Y) A := by
  rintro ⟨i, u⟩ hu ⟨j, v⟩ hv h
  have hij : i = j := distinct_times o hn (congrFun h 2)
  subst j
  have hlink : vertical o i.val (X u.1, Y u.2) = vertical o i.val (X v.1, Y v.2) :=
    congrArg (fun x ↦ (⟨x, 2⟩ : LatticeLink 3 L)) h
  have huv := chart_inj o _ hR (inside _ hu) (inside _ hv).le hlink
  have : u = v := Prod.ext (hx.injective (congrArg Prod.fst huv))
    (hy.injective (congrArg Prod.snd huv))
  subst v
  rfl

private abbrev Offset := ℤ × ℤ × ℤ

private def reduceOffset (L : ℕ) (p : Offset) : FinLatticeSites 3 L :=
  ![p.1, p.2.1, p.2.2]

private def offsets (D : ℕ) : Finset Offset :=
  let s := Ico (-(D / 2 : ℕ) : ℤ) ((D : ℤ) - (D / 2 : ℕ))
  s ×ˢ s ×ˢ Icc 0 1

private def differences (D : ℕ) : Finset Offset :=
  let t := Icc (1 - (D : ℤ)) ((D : ℤ) - 1)
  t ×ˢ t ×ˢ Icc (-1) 1

/-- Horizontal anchors of the bottom and top D by D squares, reduced modulo L. -/
def footprint (D : ℕ) (x : FinLatticeSites 3 L) : Finset (FinLatticeSites 3 L) :=
  (offsets D).image fun p ↦ x + reduceOffset L p

theorem footprint_size (D : ℕ) (x : FinLatticeSites 3 L) :
    (footprint D x).card ≤ 2 * D ^ 2 := by
  refine card_image_le.trans ?_
  simp only [offsets, card_product, Int.card_Ico, Int.card_Icc]
  rw [sub_neg_eq_add, sub_add_cancel, Int.toNat_natCast]
  norm_num
  nlinarith

private theorem differences_size (D : ℕ) :
    (differences D).card ≤ 3 * (2 * D - 1) ^ 2 := by
  simp only [differences, card_product, Int.card_Icc]
  have h : ((D : ℤ) - 1 + 1 - (1 - D)).toNat = 2 * D - 1 := by omega
  rw [h]
  norm_num
  nlinarith

private theorem diff_mem {p q : Offset} (hp : p ∈ offsets D) (hq : q ∈ offsets D) :
    p - q ∈ differences D := by
  simp only [offsets, differences, mem_product, mem_Ico, mem_Icc, Prod.fst_sub,
    Prod.snd_sub] at *
  omega

private theorem reduce_sub (L : ℕ) (p q : Offset) :
    reduceOffset L (p - q) = reduceOffset L p - reduceOffset L q := by
  funext i
  fin_cases i <;> simp [reduceOffset]

private theorem footprint_diff {x y : FinLatticeSites 3 L} (hD : 0 < D)
    (h : x = y ∨ ¬Disjoint (footprint D x) (footprint D y)) :
    x - y ∈ (differences D).image (reduceOffset L) := by
  rcases h with rfl | h
  · refine mem_image.mpr ⟨0, ?_, ?_⟩
    · simp only [differences, mem_product, mem_Icc, Prod.fst_zero, Prod.snd_zero]
      omega
    · rw [sub_self]
      funext i
      fin_cases i <;> simp [reduceOffset]
  obtain ⟨v, hvx, hvy⟩ := not_disjoint_iff.mp h
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hvx
  obtain ⟨q, hq, e⟩ := mem_image.mp hvy
  refine mem_image.mpr ⟨q - p, diff_mem hq hp, ?_⟩
  rw [reduce_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using e)

/-- A translate meeting the chosen box is determined by a three-coordinate
difference. The time difference has only three possibilities, including zero. -/
theorem footprint_overlap {I : Type*} {anchor : I → FinLatticeSites 3 L}
    (hinj : Function.Injective anchor) (hD : 0 < D) :
    Overlap (fun i ↦ footprint D (anchor i)) (3 * (2 * D - 1) ^ 2) := by
  classical
  intro s i _
  refine le_trans (card_le_card_of_injOn (fun j ↦ anchor j - anchor i) ?_ ?_)
    (le_trans (card_image_le (f := reduceOffset L)) (differences_size D))
  · intro j hj
    apply footprint_diff hD
    simp only [mem_coe, mem_filter] at hj
    exact hj.2.imp_left (congrArg anchor)
  · intro j _ k _ e
    exact hinj (sub_left_inj.mp e)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A sufficient face rarity bound for the joint input of `Transmission`.
The event is empty outside the chart. Inside it, each bad vertex must have a
horizontal witness on one of its two levels. The grid need not be uniform. -/
theorem joint_of_horizontal_faces (o : FinLatticeSites 3 L) {X Y : ℤ → ℤ}
    (hx : StrictMono X) (hy : StrictMono Y) (hR : 2 * R ≤ L) (hn : n ≤ L)
    (hD : 0 < D) {bad : (Σ _ : Fin n, Site) → Set Ω}
    {face : FinLatticeSites 3 L → Set Ω}
    (outside : ∀ i, R ≤ radius (X i.2.1, Y i.2.2) → bad i = ∅)
    (witness : ∀ i, radius (X i.2.1, Y i.2.2) < R →
      bad i ⊆ ⋃ v ∈ footprint D (center o X Y i), face v)
    {q : ℝ} (hq : 0 ≤ q)
    (rare : ∀ u : Finset (FinLatticeSites 3 L),
      μ.real (⋂ v ∈ u, face v) ≤ q ^ u.card)
    (small : min 1 (↑(2 * D ^ 2 : ℕ) * q) ≤ (1 / 32 : ℝ) ^ (3 * (2 * D - 1) ^ 2))
    (t : Finset (Σ _ : Fin n, Site)) :
    μ.real (⋂ i ∈ t, bad i) ≤ (1 / 32) ^ t.card := by
  classical
  by_cases ht : ∀ i ∈ t, radius (X i.2.1, Y i.2.2) < R
  · let anchor : ↥t → FinLatticeSites 3 L := fun i ↦ center o X Y i.val
    have ha : Function.Injective anchor := fun i j h ↦
      Subtype.ext (center_injOn o hx hy hR hn (A := ↑t) ht i.property j.property h)
    have hb := joint_of_packing (B := fun i : ↥t ↦ bad i.val)
      (footprint_overlap ha hD) (by positivity) (by norm_num) (by norm_num) small
      (disjoint_box_bound (fun i ↦ footprint_size D (anchor i))
        (fun i ↦ witness i.val (ht _ i.property)) hq rare) t.attach
    rw [card_attach] at hb
    refine (measureReal_mono ?_).trans hb
    intro z hz
    exact Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter₂.mp hz _ i.property
  · push Not at ht
    obtain ⟨i, hi, ho⟩ := ht
    have he : (⋂ j ∈ t, bad j) = ∅ :=
      Set.eq_empty_of_subset_empty fun _ hz ↦ outside i ho ▸ Set.mem_iInter₂.mp hz i hi
    rw [he, measureReal_empty]
    positivity

end SKEFTHawking.LatticeGauge.CoarseWilson
