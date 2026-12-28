import SKEFTHawking.ADW.MarkedDefect

/-!
# Marked component incidences

Restrict actual choices to the occupied component of a specified site. At an unmarked
empty site, ordinary doubled choices and pairs sent from marked owners together
supply four incidences. Only the former belong to the doubled destination fibre.
-/

namespace SKEFTHawking.ADW.MarkedComponent
open FiniteGrassmannComponent FiniteGrassmannLinkSymmetry FiniteGrassmannCoframe
open Incidence MarkedDefect
noncomputable section
variable {L : Torus} {w : List (Use L)} {t : List (Insertion L)} {v : List (Site L)}
  {r : Site L}

private theorem across (s : Bool) (x : Site L) (i : Fin 4) (h : 0 < uses s x i w) :
    Joined w x (if s then forward L x i else backward L x i) := by
  have aux : ∃ u ∈ w, x = u.site ∧ i = u.axis ∧ s = u.fwd := by
    induction w with
    | nil => simp [uses] at h
    | cons u w ih =>
      by_cases hp : 0 < uses s x i w
      · obtain ⟨a,ha,he⟩ := ih hp
        exact ⟨a,List.mem_cons_of_mem _ ha,he⟩
      · refine ⟨u,List.mem_cons_self,?_⟩
        simp only [uses, hit] at h
        split_ifs at h <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩
  obtain ⟨u,hu,rfl,rfl,rfl⟩ := aux
  exact Relation.EqvGen.rel _ _ ⟨u,hu,rfl,rfl⟩

def doubled (w : List (Use L)) (v : List (Site L)) (r : Site L) : Finset (Site L) :=
  Finset.univ.filter fun x ↦ v.count x = 2 ∧ component w r x

def vacant (w : List (Use L)) (v : List (Site L)) (r : Site L) : Finset (Site L) :=
  Finset.univ.filter fun x ↦ v.count x = 0 ∧ component w r x

theorem separate : Disjoint (doubled w v r) (vacant w v r) := by
  simp [Finset.disjoint_left, doubled, vacant]
  grind

variable (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0)
include ht hn

omit hn in
private theorem own (x : Site L) (hx : marks x t = 0) (i : Fin 4) :
    uses true x i w + uses false x i w = v.count x := by
  have he : axes x t = [] := List.length_eq_zero_iff.mp (by rw [axes_length, hx, mul_zero])
  simp [owner ht, he]

private theorem splitDouble (x : doubled w v r) (i : Fin 4) :
    (uses true x i w = 2 ∧ uses false x i w = 0) ∨
    (uses false x i w = 2 ∧ uses true x i w = 0) := by
  have hm := (Finset.mem_filter.mp x.property).2.1
  have hs := budget ht hn x
  have hz : marks x t = 0 := by omega
  have ho := own ht x hz i
  have := ((unmarked ht hn x hz i).2 hm).1
  omega

omit ht hn in
private theorem reached (x : doubled w v r) (y : Site L) (h : Joined w x y) :
    Joined w r y := by
  have hx : Joined w r x := by
    simpa [component] using (Finset.mem_filter.mp x.property).2.2
  exact Relation.EqvGen.trans _ _ _ hx h

/-- Follow the actual doubled anchor on this axis, retaining the occupied component. -/
def dest (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0)
    (p : doubled w v r × Fin 4) : vacant w v r :=
  ⟨if uses true p.1 p.2 w = 2 then forward L p.1 p.2 else backward L p.1 p.2, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [component, decide_eq_true_eq]
    split
    · rename_i h
      refine ⟨(MarkedDefect.target ht hn _ p.2 ?_).1, reached p.1 _ ?_⟩
      · unfold incoming
        rw [backward_forward]
        omega
      · exact across (w := w) true p.1 p.2 (by rw [h]; decide)
    · rename_i h
      have hb := ((splitDouble ht hn p.1 p.2).resolve_left (fun a ↦ h a.1)).1
      refine ⟨(MarkedDefect.target ht hn _ p.2 ?_).1, reached p.1 _ ?_⟩
      · unfold incoming
        rw [forward_backward]
        omega
      · exact across (w := w) false p.1 p.2 (by rw [hb]; decide)⟩

theorem step (x : doubled w v r) (i : Fin 4) :
    (dest ht hn (x,i)).val = forward L x i ∨ (dest ht hn (x,i)).val = backward L x i := by
  simp only [dest]
  split <;> simp

private theorem contribution (x : doubled w v r) (i : Fin 4) (e : vacant w v r) :
    (if dest ht hn (x,i) = e then 1 else 0 : ℕ) =
      (if x.val = forward L e i then uses false x i w / 2 else 0) +
      (if x.val = backward L e i then uses true x i w / 2 else 0) := by
  have hf : forward L x i = e.val ↔ x.val = backward L e i := by
    constructor
    · intro h
      rw [← h, backward_forward]
    · intro h
      rw [h, forward_backward]
  have hb : backward L x i = e.val ↔ x.val = forward L e i := by
    constructor
    · intro h
      rw [← h, forward_backward]
    · intro h
      rw [h, backward_forward]
  rcases splitDouble ht hn x i with ⟨h,hz⟩ | ⟨h,hz⟩
  · simp [Subtype.ext_iff, dest, h, hz, hf]
  · simp [Subtype.ext_iff, dest, h, hz, hb]

/-- Pairs supplied by a marked owner on a specific signed anchor. -/
def markedPairs (w : List (Use L)) (t : List (Insertion L)) (s : Bool)
    (x : Site L) (i : Fin 4) : ℕ :=
  if marks x t = 0 then 0 else uses s x i w / 2

private theorem sumHit (e : vacant w v r) (s : Bool) (y : Site L) (i : Fin 4)
    (h : (if s then forward L y i else backward L y i) = e.val) :
    (∑ x : doubled w v r, if x.val = y then uses s x i w / 2 else 0) +
      markedPairs w t s y i = uses s y i w / 2 := by
  rw [← Finset.sum_subtype (doubled w v r) (p := fun x ↦ x ∈ doubled w v r)
    (fun _ ↦ Iff.rfl) (fun x ↦ if x = y then uses s x i w / 2 else 0)]
  by_cases hy : y ∈ doubled w v r
  · have hm := (Finset.mem_filter.mp hy).2.1
    have hs := budget ht hn y
    simp [hy, markedPairs, show marks y t = 0 by omega]
  simp only [Finset.sum_ite_eq', hy, ↓reduceIte, zero_add, markedPairs]
  split
  · rename_i hz
    by_cases hp : 0 < uses s y i w
    · have ha := across s y i hp
      rw [h] at ha
      have he : Joined w r e := by
        simpa [component] using (Finset.mem_filter.mp e.property).2.2
      have hj : Joined w r y :=
        Relation.EqvGen.trans _ _ _ he (Relation.EqvGen.symm _ _ ha)
      have hm : v.count y ≠ 2 := fun hm ↦ hy
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,by simpa [component] using hj⟩)
      have hs := budget ht hn y
      have ho := own ht y hz i
      cases s <;> omega
    · omega
  · rfl

/-- Each ordinary empty site receives exactly four pairs in its own component.
The correction counts arrivals from marked owners, even when the target is unmarked. -/
theorem degree (e : vacant w v r) (he : marks e t = 0) :
    Fintype.card {p // dest ht hn p = e} +
      (∑ i, (markedPairs w t false (forward L e i) i +
        markedPairs w t true (backward L e i) i)) = 4 := by
  have hm := (Finset.mem_filter.mp e.property).2.1
  have hp (i : Fin 4) : incoming w e i =
      2 * (uses false (forward L e i) i w / 2 + uses true (backward L e i) i w / 2) := by
    have := own ht e he i
    obtain ⟨k,hk⟩ := link_parity hn e i
    obtain ⟨l,hl⟩ := link_parity hn (backward L e i) i
    rw [forward_backward] at hl
    unfold incoming
    omega
  have hs := budget ht hn e
  simp_rw [hp, ← Finset.mul_sum] at hs
  have hh : (∑ i, (uses false (forward L e i) i w / 2 +
      uses true (backward L e i) i w / 2)) = 4 := by omega
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Eq.trans ?_ hh
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [contribution ht hn, Finset.sum_add_distrib]
  rw [add_add_add_comm]
  exact congrArg₂ (· + ·)
    (sumHit ht hn e false (forward L e i) i (backward_forward L e i))
    (sumHit ht hn e true (backward L e i) i (forward_backward L e i))

/-- Every marked pair sent on an axis consumes at least one metric use there. -/
theorem outgoing (x : Site L) (i : Fin 4) :
    markedPairs w t false x i + markedPairs w t true x i ≤ (axes x t).count i := by
  by_cases hx : marks x t = 0
  · simp [markedPairs, hx]
  have hm := marked_bound ht hn x (Nat.pos_of_ne_zero hx)
  have ho := owner ht x i
  simp only [markedPairs, hx, ↓reduceIte]
  omega

omit ht hn in
private theorem countSum {α : Type} [Fintype α] [DecidableEq α] (l : List α) :
    ∑ a, l.count a = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

/-- The correction over the entire torus costs at most two pairs per insertion.
For four insertions at most eight incidences can be missing at unmarked empty sites. -/
theorem pairBound :
    (∑ y : Site L, ∑ i, (markedPairs w t false (forward L y i) i +
      markedPairs w t true (backward L y i) i)) ≤ 2 * t.length := by
  calc
    _ = ∑ x : Site L, ∑ i, (markedPairs w t false x i + markedPairs w t true x i) := by
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Site L)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let e : Site L ≃ Site L := ⟨fun x ↦ forward L x i, fun x ↦ backward L x i,
        fun x ↦ backward_forward L x i, fun x ↦ forward_backward L x i⟩
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (Equiv.sum_comp e (fun x ↦ markedPairs w t false x i))
        (Equiv.sum_comp e.symm (fun x ↦ markedPairs w t true x i))
    _ ≤ ∑ x : Site L, ∑ i, (axes x t).count i :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun i _ ↦ outgoing ht hn x i
    _ = 2 * t.length := by
      simp_rw [countSum, axes_length, ← Finset.mul_sum, marks, countSum, List.length_map]

/-- After marked sites are removed, every occupied anchor is linear-linear or
doubled-empty in one orientation. Linear supports need not be absent. -/
theorem unmarkedEdge (x : Site L) (i : Fin 4) (hx : marks x t = 0)
    (hy : marks (forward L x i) t = 0)
    (hp : 0 < uses true x i w + uses false (forward L x i) i w) :
    v.count x + v.count (forward L x i) = 2 := by
  have bx := budget ht hn x
  have by' := budget ht hn (forward L x i)
  have ox := own ht x hx i
  have oy := own ht (forward L x i) hy i
  obtain ⟨k,hk⟩ := link_parity hn x i
  have dx := (unmarked ht hn x hx i).2
  have dy := (unmarked ht hn (forward L x i) hy i).2
  unfold incoming at dx dy
  rw [backward_forward] at dy
  by_cases h : v.count x = 2
  · obtain ⟨_,hd⟩ := dx h
    have he := (MarkedDefect.target ht hn (forward L x i) i (by
      unfold incoming
      rw [backward_forward]
      omega)).1
    omega
  by_cases h' : v.count (forward L x i) = 2
  · obtain ⟨_,hd⟩ := dy h'
    have he := (MarkedDefect.target ht hn x i (by unfold incoming; omega)).1
    omega
  omega

end
end SKEFTHawking.ADW.MarkedComponent
