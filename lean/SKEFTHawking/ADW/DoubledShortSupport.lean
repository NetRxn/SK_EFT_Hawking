import SKEFTHawking.ADW.FiniteGrassmannCoframe

/-!
# Short supports of unmarked doubled coverings

The graph inputs are the local rules of §3 of the ADW cosmological covering reference.
The deduction of those rules from nonzero integrated words is separate. We work on the
actual periodic sites. Once D and E are supplied, no global colouring or connectedness
is needed. In particular the argument applies to even rectangular tori of extents ≥ 4.
-/

namespace SKEFTHawking.ADW.ShortSupport

open FiniteGrassmannCoframe

/-- Each doubled site chooses one neighbour per axis. The degree constraint on empty
sites counts incidences, without assuming they come from different directions. -/
structure Cover (L : Torus) where
  D : Finset (Site L)
  E : Finset (Site L)
  separate : Disjoint D E
  dest : D × Fin 4 → E
  step : ∀ (d : D) i, (dest (d, i)).val = forward L d.val i ∨
    (dest (d, i)).val = backward L d.val i
  degree : ∀ e : E, Fintype.card {p // dest p = e} = 4

variable {L : Torus} (G : Cover L) {i : Fin 4} {a : ZMod (L.extent i)}

/-- Counting the same incidences from opposite ends forces equal populations. -/
theorem balance : Fintype.card G.D = Fintype.card G.E := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv G.dest)
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] at h
  simp only [G.degree, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  omega

/-- A short support lies in two consecutive slices, possibly across the seam.
Period two would identify the two anchored steps and is excluded. -/
structure Slab (i : Fin 4) (a : ZMod (L.extent i)) : Prop where
  size : 4 ≤ L.extent i
  inside : ∀ x ∈ G.D ∪ G.E, x i = a ∨ x i = a + 1

/-- Swap the specified two values while fixing every lateral coordinate. -/
def flip (i : Fin 4) (a : ZMod (L.extent i)) (x : Site L) : Site L :=
  Function.update x i (Equiv.swap a (a + 1) (x i))

theorem flip_twice (i : Fin 4) (a : ZMod (L.extent i)) :
    Function.Involutive (flip (L := L) i a) := by
  intro x
  simp [flip]

theorem lateral (d : G.D) {j : Fin 4} (h : i ≠ j) :
    (G.dest (d, j)).val i = d.val i := by
  rcases G.step d j with e | e <;> simp [e, forward, backward, h]

/-- The two possible anchors lead to different sites. -/
theorem distinct_steps (h : 4 ≤ L.extent i) (x : Site L) :
    forward L x i ≠ backward L x i := by
  intro e
  have k := congrFun e i
  simp [forward, backward] at k
  have z : ((2 : ℕ) : ZMod (L.extent i)) = 0 := by
    push_cast
    linear_combination k
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp z)
  omega

/-- A short-axis edge can only lead to the opposite layer at the same projection. -/
theorem forced (s : Slab G i a) (d : G.D) :
    (G.dest (d, i)).val = flip i a d.val := by
  have hd := s.inside d.val (Finset.mem_union_left _ d.property)
  have he := s.inside (G.dest (d, i)).val (Finset.mem_union_right _ (G.dest (d, i)).property)
  have ne : (G.dest (d, i)).val i ≠ d.val i := by
    intro e
    apply Finset.disjoint_left.mp G.separate d.property
    have eq : (G.dest (d, i)).val = d.val := by
      funext j
      by_cases h : j = i
      · subst j; exact e
      · exact lateral G d h
    rw [← eq]
    exact (G.dest (d, i)).property
  funext j
  by_cases h : j = i
  · subst j
    simp only [flip, Function.update_self]
    rcases hd with hd | hd <;> rcases he with he | he
    · exact (ne (he.trans hd.symm)).elim
    · rw [hd, he, Equiv.swap_apply_left]
    · rw [hd, he, Equiv.swap_apply_right]
    · exact (ne (he.trans hd.symm)).elim
  · simpa [flip, h] using lateral G d h

/-- Injectivity follows from the involution. Balance then accounts for every E. -/
theorem pairing (s : Slab G i a) :
    Function.Bijective (fun d : G.D ↦ G.dest (d, i)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, balance G⟩
  intro d d' h
  apply Subtype.ext
  apply (flip_twice (L := L) i a).injective
  rw [← forced G s d, ← forced G s d', show G.dest (d, i) = G.dest (d', i) from h]

/-- The reverse direction uses surjectivity, not a degree-per-axis assumption on E. -/
theorem closed (s : Slab G i a) {x : Site L} (hx : x ∈ G.D ∪ G.E) :
    flip i a x ∈ G.D ∪ G.E := by
  rcases Finset.mem_union.mp hx with hd | he
  · rw [← forced G s ⟨x, hd⟩]
    exact Finset.mem_union_right _ (G.dest _).property
  · obtain ⟨d, h⟩ := (pairing G s).2 ⟨x, he⟩
    have eq : x = flip i a d.val := (congrArg Subtype.val h).symm.trans (forced G s d)
    rw [eq, flip_twice i a d.val]
    exact Finset.mem_union_left _ d.property

/-- The short direction also determines the anchor, including at a seam. -/
theorem anchor (s : Slab G i a) (d : G.D) :
    (G.dest (d, i)).val = forward L d.val i ↔ d.val i = a := by
  have low : d.val i = a → flip i a d.val = forward L d.val i := by
    intro hd
    funext j
    by_cases h : j = i
    · subst j; simp [flip, hd, forward]
    · simp [flip, forward, h]
  rw [forced G s d]
  refine ⟨fun he ↦ ?_, low⟩
  rcases s.inside d.val (Finset.mem_union_left _ d.property) with h | h
  · exact h
  exfalso
  apply distinct_steps s.size d.val
  rw [← he]
  funext j
  by_cases hj : j = i
  · subst j; simp [flip, h, backward]
  · simp [flip, backward, hj]

/-- The other three incidences at an E site remain in the same layer by lateral. -/
theorem projected_degree (s : Slab G i a) (e : G.E) :
    Fintype.card {p : {q // G.dest q = e} // p.val.2 ≠ i} = 3 := by
  have one : Fintype.card {p : {q // G.dest q = e} // p.val.2 = i} = 1 := by
    obtain ⟨d, hd⟩ := (pairing G s).2 e
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨(d, i), hd⟩, rfl⟩, ?_⟩
    rintro ⟨⟨⟨d', j⟩, hj⟩, h⟩
    change j = i at h
    subst j
    have eq : d' = d := (pairing G s).1 (hj.trans hd.symm)
    subst d'
    rfl
  rw [Fintype.card_subtype_compl (fun p : {q // G.dest q = e} ↦ p.val.2 = i), one, G.degree]

/-- Fixing the short coordinate to its lower value represents projection. Membership
factors into membership of the projected site and a free choice of the two layers. -/
theorem product_iff (s : Slab G i a) (x : Site L) :
    x ∈ G.D ∪ G.E ↔ (x i = a ∨ x i = a + 1) ∧ Function.update x i a ∈ G.D ∪ G.E := by
  constructor
  · intro hx
    refine ⟨s.inside x hx, ?_⟩
    rcases s.inside x hx with h | h
    · rwa [← h, Function.update_eq_self]
    · simpa [flip, h] using closed G s hx
  · rintro ⟨h | h, hx⟩
    · rwa [← h, Function.update_eq_self] at hx
    · have k := closed G s hx
      simp only [flip, Function.update_self, Equiv.swap_apply_left,
        Function.update_idem] at k
      rwa [← h, Function.update_eq_self] at k

/-- Any subset stable under the short swap is twice its lower slice. -/
theorem slice_count (s : Slab G i a) (T : Finset (Site L)) (sub : T ⊆ G.D ∪ G.E)
    (stable : ∀ x ∈ T, flip i a x ∈ T) :
    T.card = 2 * (T.filter fun x ↦ x i = a).card := by
  have ne : a + 1 ≠ a := by
    intro he
    have z : ((1 : ℕ) : ZMod (L.extent i)) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0 < 1) ((ZMod.natCast_eq_zero_iff _ _).mp z)
    have := s.size
    omega
  have eq : (T.filter fun x ↦ x i = a).card = (T.filter fun x ↦ ¬x i = a).card := by
    refine Finset.card_bij' (fun x _ ↦ flip i a x) (fun x _ ↦ flip i a x) ?_ ?_
      (fun x _ ↦ flip_twice i a x) (fun x _ ↦ flip_twice i a x)
    · intro x hx
      obtain ⟨h, k⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨stable x h, by simpa [flip, k] using ne⟩
    · intro x hx
      obtain ⟨h, k⟩ := Finset.mem_filter.mp hx
      have b := (s.inside x (sub h)).resolve_left k
      exact Finset.mem_filter.mpr ⟨stable x h, by simp [flip, b]⟩
  rw [two_mul]
  exact ((congrArg ((T.filter fun x ↦ x i = a).card + ·) eq).trans
    (Finset.card_filter_add_card_filter_not (s := T) (fun x ↦ x i = a))).symm

/-- One member of D per projected site, counting over both layers together. -/
theorem projection_count (s : Slab G i a) :
    G.D.card = ((G.D ∪ G.E).filter fun x ↦ x i = a).card := by
  have h := slice_count G s _ (Finset.Subset.refl _) (fun _ hx ↦ closed G s hx)
  rw [Finset.card_union_of_disjoint G.separate] at h
  have k := balance G
  simp only [Fintype.card_coe] at k
  omega

variable {j : Fin 4} {b : ZMod (L.extent j)}

/-- Two short axes give independent choices of layer above the common projection. -/
theorem two_product (s : Slab G i a) (t : Slab G j b) (h : i ≠ j) (x : Site L) :
    x ∈ G.D ∪ G.E ↔ (x i = a ∨ x i = a + 1) ∧ (x j = b ∨ x j = b + 1) ∧
      Function.update (Function.update x i a) j b ∈ G.D ∪ G.E := by
  rw [product_iff G s x, product_iff G t (Function.update x i a)]
  simp [h.symm]

/-- With two short axes the number of doubled sites is twice the projected area. -/
theorem two_count (s : Slab G i a) (t : Slab G j b) (h : i ≠ j) :
    G.D.card = 2 * (((G.D ∪ G.E).filter fun x ↦ x i = a).filter fun x ↦ x j = b).card := by
  rw [projection_count G s]
  apply slice_count G t _ (Finset.filter_subset _ _)
  intro x hx
  obtain ⟨k, l⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨closed G t k, by simp [flip, h, l]⟩

end SKEFTHawking.ADW.ShortSupport

namespace SKEFTHawking.ADW.ShortRun

/-- An edge bit points right when true. The incoming bit on the left is fixed.
The final vertex has no edge on its right. Forced and lateral contributions
are external to this list of optional axial indegrees. -/
def incoming (left : Bool) : List Bool → List ℕ
  | [] => [left.toNat]
  | b :: bs => (left.toNat + (!b).toNat) :: incoming b bs

/-- Fixing the left boundary and the indegrees recovers every optional choice. -/
theorem incoming_injective (left : Bool) : Function.Injective (incoming left) := by
  intro xs
  induction xs generalizing left with
  | nil =>
    rintro (_ | ⟨b, bs⟩)
    · intro; rfl
    · cases bs <;> simp [incoming]
  | cons a as ih =>
    rintro (_ | ⟨b, bs⟩)
    · cases as <;> simp [incoming]
    · simp only [incoming, List.cons.injEq]
      rintro ⟨h, t⟩
      have e : a = b := by cases a <;> cases b <;> simp at h ⊢
      subst b
      exact ⟨rfl, ih a t⟩

/-- Each entry of the external list counts all forced and lateral arrivals at
that E vertex. Matching both list ends rules out truncation. -/
def fills : List ℕ → List ℕ → Prop
  | [], [] => True
  | x :: xs, y :: ys => x + y = 3 ∧ fills xs ys
  | _, _ => False

/-- The open-run transfer has multiplicity at most one for fixed external choices.
The first vertex receives no optional edge from the left. -/
theorem open_run_unique {external : List ℕ} {xs ys : List Bool}
    (hx : fills external (incoming false xs)) (hy : fills external (incoming false ys)) :
    xs = ys := by
  have unique : ∀ (e a b : List ℕ), fills e a → fills e b → a = b := by
    intro e
    induction e with
    | nil => intro a b; cases a <;> cases b <;> simp [fills]
    | cons z zs ih =>
      intro a b
      cases a <;> cases b <;> simp only [fills, List.cons.injEq]
      all_goals try tauto
      exact fun h k ↦ ⟨Nat.add_left_cancel (h.1.trans k.1.symm), ih _ _ h.2 k.2⟩
  exact incoming_injective false (unique _ _ _ hx hy)

/-- A closed run of period four has two E sites joined by two distinguishable
optional choices. The first bit points from site zero to one when true,
the second from one to zero when true. -/
def parallelIncoming (bits : Bool × Bool) : ℕ × ℕ :=
  (bits.2.toNat + (!bits.1).toNat, bits.1.toNat + (!bits.2).toNat)

/-- The open-run uniqueness statement fails on the smallest periodic cycle. -/
theorem cycle_ambiguity :
    ¬ Function.Injective parallelIncoming := by
  intro h
  have e : (true, true) = (false, false) := h (by rfl)
  cases e

end SKEFTHawking.ADW.ShortRun
