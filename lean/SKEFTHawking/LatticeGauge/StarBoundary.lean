import SKEFTHawking.LatticeGauge.CoarseWilson

/-!
# Boundary-connected stars on a vertical layer

Each active anchor couples the three vertical spins at the anchor and its east and
north neighbors. Mark active centers connected to the square boundary. Flip a spin
when all its incident centers are inside and unmarked. This preserves active
holonomies for any background field. The probability law of the mask is separate.
-/

noncomputable section

namespace SKEFTHawking.LatticeGauge.CoarseWilson.StarBoundary

open GaussianField (FinLatticeSites)
open SKEFTHawking.ADW.FiniteGrassmannCoframe (SU2 minusIdentitySU2)
open scoped Classical

variable {L : ℕ} (o : FinLatticeSites 3 L) (j d : ℕ) (A : FinLatticeSites 3 L → Bool)

/-- Centers incident to the target. -/
def starts : Finset Site := {(0, 0), (-1, 0), (0, -1)}

theorem starts_spec : starts.card ≤ 16 ∧ ∀ u ∈ starts, radius u ≤ 1 := by
  constructor
  · decide
  intro u hu
  simp [starts] at hu
  rcases hu with rfl | rfl | rfl <;> decide

private def path : ℕ → Site → Prop
  | 0, u => A (vertical o j u).site = true ∧ radius u = d
  | k + 1, u => A (vertical o j u).site = true ∧ radius u < d ∧
      ∃ v ∈ neighbors u, path k v

/-- Reachability by active steps, stopped upon reaching the boundary. -/
def marked (u : Site) : Prop := ∃ k, path o j d A k u

/-- Shortest active distance to the boundary, extended by zero. -/
def rank (u : Site) : ℕ :=
  if h : marked o j d A u then Nat.find h else 0

theorem marked_active {u : Site} (h : marked o j d A u) :
    radius u ≤ d ∧ A (vertical o j u).site = true := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact ⟨hk.2.le, hk.1⟩
  | succ k => exact ⟨hk.2.1.le, hk.1⟩

theorem step (u : Site) (h : marked o j d A u) (hi : radius u < d) :
    ∃ v ∈ neighbors u, marked o j d A v ∧ rank o j d A v < rank o j d A u := by
  have hp : path o j d A (Nat.find h) u := Nat.find_spec h
  rw [rank, dite_eq_left h]
  cases he : Nat.find h with
  | zero =>
    rw [he] at hp
    exact (hi.ne hp.2).elim
  | succ k =>
    rw [he] at hp
    obtain ⟨v, hv, hvk⟩ := hp.2.2
    have hm : marked o j d A v := ⟨k, hvk⟩
    refine ⟨v, hv, hm, ?_⟩
    rw [rank, dite_eq_left hm]
    exact Nat.lt_succ_of_le (Nat.find_min' hm hvk)

/-- One horizon works for every mask and every slab of a rectangle of height n. -/
def horizon [NeZero L] (n : ℕ) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ Finset.univ.sup fun B : FinLatticeSites 3 L → Bool ↦
    starts.sup (rank o i.val d B)

private def free (u : Site) : Prop := radius u ≤ d ∧ ¬ marked o j d A u

private def clearSpin (u : Site) : Prop :=
  free o j d A u ∧ free o j d A (u.1 - 1, u.2) ∧ free o j d A (u.1, u.2 - 1)

private def flipped (x : FinLatticeSites 3 L) : Prop :=
  ∃ u, (vertical o j u).site = x ∧ clearSpin o j d A u

/-- Pointwise central multiplier on the full physical field. -/
def sign : Field L := fun l ↦
  if l.dir = 2 ∧ flipped o j d A l.site then minusIdentitySU2 else 1

theorem sign_sq : sign o j d A * sign o j d A = 1 := by
  funext l
  simp only [Pi.mul_apply, sign, Pi.one_apply]
  split
  · apply Subtype.ext
    change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1
    simp
  · exact one_mul _

theorem fixed_outside {R : ℕ} (hd : d < R) (z : Field L) (l : LatticeLink 3 L)
    (hl : ∀ u, radius u < R → vertical o j u ≠ l) :
    (sign o j d A * z) l = z l := by
  have h : ¬ (l.dir = 2 ∧ flipped o j d A l.site) := by
    obtain ⟨x, a⟩ := l
    rintro ⟨rfl, u, hx, hu⟩
    exact hl u (hu.1.1.trans_lt hd) (congrArg (fun y ↦ LatticeLink.mk y 2) hx)
  simp [sign, h]

theorem fixed_exterior {R : ℕ} (hd : d < R) {E : Set (Field L)}
    (hE : @MeasurableSet _ (exterior o j R).val E) (z : Field L) :
    sign o j d A * z ∈ E ↔ z ∈ E := by
  let outside := {l : LatticeLink 3 L // ∀ u, radius u < R → vertical o j u ≠ l}
  let restrict := fun f : Field L ↦ fun l : outside ↦ f l.val
  have he : restrict (sign o j d A * z) = restrict z :=
    funext fun l ↦ fixed_outside o j d A hd z l.val l.property
  obtain ⟨s, _, rfl⟩ := hE
  change restrict (sign o j d A * z) ∈ s ↔ restrict z ∈ s
  rw [he]

theorem target_neg (hd : 1 ≤ d) (h : ∀ u ∈ starts, ¬ marked o j d A u) (z : Field L) :
    link (vertical o j (0, 0)) (sign o j d A * z) = -link (vertical o j (0, 0)) z := by
  have hf (u) (hu : u ∈ starts) : free o j d A u :=
    ⟨(starts_spec.2 u hu).trans hd, h u hu⟩
  have ht : flipped o j d A (vertical o j (0, 0)).site :=
    ⟨(0, 0), rfl, hf _ (by decide), hf _ (by decide), hf _ (by decide)⟩
  apply Subtype.ext
  simp only [link, Pi.mul_apply, sign]
  rw [ite_eq_left ⟨rfl, ht⟩]
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (z (vertical o j (0, 0))).val =
    -(z (vertical o j (0, 0))).val
  simp

theorem start [NeZero L] {n : ℕ} (i : Fin n) (hd : 1 ≤ d) (z : Field L)
    (h : link (vertical o i.val (0, 0)) z ≠
      -link (vertical o i.val (0, 0)) (sign o i.val d A * z)) :
    ∃ u ∈ starts, marked o i.val d A u ∧ rank o i.val d A u ≤ horizon o d n := by
  by_cases hm : ∃ u ∈ starts, marked o i.val d A u
  · obtain ⟨u, hu, hm⟩ := hm
    refine ⟨u, hu, hm, ?_⟩
    unfold horizon
    exact Finset.le_sup_of_le (Finset.mem_univ i)
      (Finset.le_sup_of_le (Finset.mem_univ A) (Finset.le_sup hu))
  · exfalso
    apply h
    rw [target_neg o i.val d A hd (fun u hu hm' ↦ hm ⟨u, hu, hm'⟩), neg_neg]

private theorem free_neighbors {u : Site} (hu : free o j d A u)
    (ha : A (vertical o j u).site = true) :
    ∀ v ∈ neighbors u, free o j d A v := by
  have hi : radius u < d :=
    lt_of_le_of_ne hu.1 fun he ↦ hu.2 ⟨0, ha, he⟩
  intro v hv
  constructor
  · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hv
    unfold radius at hi ⊢
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro ⟨k, hk⟩
    exact hu.2 ⟨k + 1, ha, hi, v, hv, hk⟩

private theorem east (u : Site) :
    (vertical o j (u.1 + 1, u.2)).site = siteShift 3 L (vertical o j u).site 0 := by
  funext i
  fin_cases i <;> simp [vertical, siteShift, add_assoc]

private theorem north (u : Site) :
    (vertical o j (u.1, u.2 + 1)).site = siteShift 3 L (vertical o j u).site 1 := by
  funext i
  fin_cases i <;> simp [vertical, siteShift, add_assoc]

private theorem all_flipped {u : Site} (hu : free o j d A u)
    (ha : A (vertical o j u).site = true) :
    flipped o j d A (vertical o j u).site ∧
    flipped o j d A (siteShift 3 L (vertical o j u).site 0) ∧
    flipped o j d A (siteShift 3 L (vertical o j u).site 1) := by
  have h := free_neighbors o j d A hu ha
  refine ⟨⟨u, rfl, hu, h _ ?_, h _ ?_⟩,
    ⟨(u.1 + 1, u.2), east o j u, h _ ?_, ?_, h _ ?_⟩,
    ⟨(u.1, u.2 + 1), north o j u, h _ ?_, h _ ?_, ?_⟩⟩ <;>
    simp [neighbors, hu]

private theorem shifted_free {x : FinLatticeSites 3 L} {a : Fin 3} (ha : a < 2)
    (hs : flipped o j d A (siteShift 3 L x a)) :
    ∃ u, (vertical o j u).site = x ∧ free o j d A u := by
  obtain ⟨u, he, _, hw, hs⟩ := hs
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl
  · refine ⟨(u.1 - 1, u.2), siteShift_injective 0 ?_, hw⟩
    simpa only [← east, sub_add_cancel, Prod.mk.eta] using he
  · refine ⟨(u.1, u.2 - 1), siteShift_injective 1 ?_, hs⟩
    simpa only [← north, sub_add_cancel, Prod.mk.eta] using he

/-- Every active pair receives the same multiplier, including across periodic seams. -/
theorem sign_pair {x : FinLatticeSites 3 L} (hx : A x = true) {a : Fin 3} (ha : a < 2) :
    sign o j d A ⟨siteShift 3 L x a, 2⟩ = sign o j d A ⟨x, 2⟩ := by
  have iff' : flipped o j d A (siteShift 3 L x a) ↔ flipped o j d A x := by
    constructor
    · intro hs
      obtain ⟨u, rfl, hu⟩ := shifted_free o j d A ha hs
      exact (all_flipped o j d A hu hx).1
    · rintro ⟨u, rfl, hu⟩
      have h := (all_flipped o j d A hu.1 hx).2
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · exact h.1
      · exact h.2
  simp [sign, iff']

private theorem central (l : LatticeLink 3 L) (z : SU2) :
    sign o j d A l * z = z * sign o j d A l := by
  unfold sign
  split
  · apply Subtype.ext
    change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * z.val = z.val * (-1)
    simp
  · simp

/-- Exact holonomy preservation for both vertical faces, with arbitrary horizontal
links and arbitrary vertical spins. -/
theorem active_plaquette {x : FinLatticeSites 3 L} (hx : A x = true)
    {a : Fin 3} (ha : a < 2) (z : Field L) :
    plaquetteHolonomy (sign o j d A * z) ⟨x, a, 2, ha⟩ =
      plaquetteHolonomy z ⟨x, a, 2, ha⟩ := by
  have hh (y : FinLatticeSites 3 L) : sign o j d A ⟨y, a⟩ = 1 := by simp [sign, ha.ne]
  simp only [plaquetteHolonomy, LatticePlaquette.boundaryLinks, Pi.mul_apply, hh, one_mul,
    sign_pair o j d A hx ha, mul_inv_rev]
  simp [mul_assoc, central]

/-- Explicit horizontal background form for vertical resampling. -/
theorem active_splice {x : FinLatticeSites 3 L} (hx : A x = true)
    {a : Fin 3} (ha : a < 2) (H z : Field L) :
    plaquetteHolonomy (fun l ↦ if l.dir = 2 then (sign o j d A * z) l else H l)
        ⟨x, a, 2, ha⟩ =
      plaquetteHolonomy (fun l ↦ if l.dir = 2 then z l else H l) ⟨x, a, 2, ha⟩ := by
  have he : (fun l ↦ if l.dir = 2 then (sign o j d A * z) l else H l) =
      sign o j d A * (fun l ↦ if l.dir = 2 then z l else H l) := by
    funext l
    by_cases h : l.dir = 2 <;> simp [sign, h]
  rw [he]
  exact active_plaquette o j d A hx ha _

/-- On a joint mark event the projected anchors are distinct and all active.
No separate restriction of the tested set to the chart is needed. -/
theorem marked_image {R : ℕ} (hd : d < R) (hR : 2 * R ≤ L) (t : Finset Site)
    (ht : ∀ u ∈ t, marked o j d A u) :
    (t.image fun u ↦ (vertical o j u).site).card = t.card ∧
    ∀ x ∈ t.image (fun u ↦ (vertical o j u).site), A x = true := by
  have hs (u) (hu : u ∈ t) := marked_active o j d A (ht u hu)
  constructor
  · apply Finset.card_image_of_injOn
    intro u hu v hv he
    exact chart_inj o j hR ((hs u hu).1.trans_lt hd) ((hs v hv).1.trans hd.le)
      (congrArg (fun y ↦ LatticeLink.mk y 2) he)
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact (hs u hu).2

open MeasureTheory

variable {W : Type*} [MeasurableSpace W] {γ : Measure W} [IsProbabilityMeasure γ]
  (mask : W → FinLatticeSites 3 L → Bool)

/-- A joint activation estimate transfers to the marks without any factor for
the number of possible connecting paths. -/
theorem rare {R : ℕ} (hd : d < R) (hR : 2 * R ≤ L) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (joint : ∀ s : Finset (FinLatticeSites 3 L),
      γ.real (⋂ x ∈ s, {w | mask w x = true}) ≤ ρ ^ s.card)
    (t : Finset Site) :
    γ.real (⋂ u ∈ t, {w | marked o j d (mask w) u}) ≤ ρ ^ t.card := by
  let s := t.image (fun u ↦ (vertical o j u).site)
  let E := ⋂ u ∈ t, {w | marked o j d (mask w) u}
  have hs (w : W) (hw : w ∈ E) := marked_image o j d (mask w) hd hR t
    (fun u hu ↦ Set.mem_iInter₂.mp hw u hu)
  rcases Set.eq_empty_or_nonempty E with he | ⟨w, hw⟩
  · change γ.real E ≤ _
    rw [he, measureReal_empty]
    exact pow_nonneg hρ _
  · have hsub : E ⊆ ⋂ x ∈ s, {v | mask v x = true} :=
      fun v hv ↦ Set.mem_iInter₂.mpr (hs v hv).2
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((joint s).trans_eq (congrArg (ρ ^ ·) (hs w hw).1))

/-- Package a sign coupling of a given pinned law. Both marginal identities and
the physical activation estimate are hypotheses. All chart events are measurable
because the mask has finite range. -/
theorem reveal [NeZero L] {R n : ℕ} (i : Fin n) (h1 : 1 ≤ d) (hd : d < R)
    (hR : 2 * R ≤ L) {ρ : ℝ} (hρ : 0 ≤ ρ) (good : Site → Prop)
    {ν : Measure (Field L)} {left right : W → Field L}
    (hl : MeasurePreserving left γ ν) (hr : MeasurePreserving right γ ν)
    (hm : Measurable mask)
    (he : ∀ᵐ w ∂γ, right w = sign o i.val d (mask w) * left w)
    (joint : ∀ s : Finset (FinLatticeSites 3 L),
      γ.real (⋂ x ∈ s, {w | mask w x = true}) ≤ ρ ^ s.card) :
    Nonempty (Reveal W ν (link (vertical o i.val (0, 0))) starts (horizon o d n) d good ρ) := by
  refine ⟨{
    law := γ
    prob := inferInstance
    left := left
    right := right
    first := hl
    second := hr
    marked := fun u ↦ {w | marked o i.val d (mask w) u}
    measurable := fun u ↦ hm (show MeasurableSet {B | marked o i.val d B u} from
      (Set.to_countable _).measurableSet)
    rank := fun w ↦ rank o i.val d (mask w)
    start := ?_
    step := ae_of_all _ fun w ↦ step o i.val d (mask w)
    rare := fun t _ ↦ rare o i.val d mask hd hR hρ joint t
  }⟩
  filter_upwards [he] with w hw
  rw [hw]
  exact start o d (mask w) i h1 (left w)

end SKEFTHawking.LatticeGauge.CoarseWilson.StarBoundary
