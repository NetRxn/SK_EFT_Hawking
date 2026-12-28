import SKEFTHawking.ADW.MarkedComponent

/-!
# Deleting marked sites in occupied cosmological support

Each cut has even multiplicity in anchor pairs. This improves the single-contact bound
on the number of surviving pieces by a factor of two. All sums include parallel anchors.
-/
namespace SKEFTHawking.ADW.MarkedCut
open FiniteGrassmannComponent FiniteGrassmannLinkSymmetry FiniteGrassmannCoframe Incidence

variable {L : Torus} {w : List (Use L)} {r : Site L}

/-- Half the traffic at a positive anchor, counting both directions before division. -/
def pairs (w : List (Use L)) (x : Site L) (i : Fin 4) :=
  (uses true x i w + uses false (forward L x i) i w) / 2

/-- Positive anchors with specified endpoints. -/
def pos (w : List (Use L)) (x y : Site L) :=
  ∑ i, if forward L x i = y then pairs w x i else 0

/-- Symmetric incidence multiplicity measured in pairs. -/
def mass (w : List (Use L)) (x y : Site L) := pos w x y + pos w y x

theorem symm (w : List (Use L)) (x y : Site L) : mass w x y = mass w y x :=
  Nat.add_comm _ _

variable (hn : Incidence.weight w ≠ 0)
include hn

theorem row (x : Site L) : ∑ y, mass w x y = 4 := by
  have h := saturation hn x
  rw [degree_split, ← Finset.sum_add_distrib] at h
  simp only [mass, pos, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Site L))),
    ← Finset.sum_add_distrib]
  suffices hh : (∑ i : Fin 4, ((∑ y, if forward L x i = y then pairs w x i else 0) +
      ∑ y, if forward L y i = x then pairs w y i else 0)) * 2 = 8 by omega
  rw [Finset.sum_mul, ← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he (y : Site L) : forward L y i = x ↔ y = backward L x i := by
    constructor <;> rintro rfl
    · rw [backward_forward]
    · rw [forward_backward]
  simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_eq',
    pairs, forward_backward]
  obtain ⟨a,ha⟩ := link_parity hn x i
  obtain ⟨b,hb⟩ := link_parity hn (backward L x i) i
  rw [forward_backward] at hb
  omega

private theorem use_pos (u : Use L) (hu : u ∈ w) :
    0 < mass w u.site (FiniteGrassmannComponent.other u) := by
  have hh : 0 < uses u.fwd u.site u.axis w := by
    clear hn
    induction w with
    | nil => simp at hu
    | cons a w ih =>
      rcases List.mem_cons.mp hu with rfl | hu
      · simp [uses, hit]
      · rw [uses]
        have := ih hu
        omega
  have hf (x : Site L) (i : Fin 4)
      (hp : 0 < uses true x i w + uses false (forward L x i) i w) :
      0 < pos w x (forward L x i) := by
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j ↦
      if forward L x j = forward L x i then pairs w x j else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    rw [ite_eq_left rfl, pairs]
    obtain ⟨a,ha⟩ := link_parity hn x i
    omega
  unfold FiniteGrassmannComponent.other mass
  cases h : u.fwd <;> rw [h] at hh
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hb := hf (backward L u.site u.axis) u.axis (by rw [forward_backward]; omega)
    rw [forward_backward] at hb
    omega
  · simp only [↓reduceIte]
    have := hf u.site u.axis (by omega)
    omega

/-- A union of residual components with at least one site reached from a mark. -/
structure Piece (w : List (Use L)) (M S : Finset (Site L)) : Prop where
  away : Disjoint S M
  reach : ∃ r ∈ M, ∃ x ∈ S, Joined w r x
  closed : ∀ x ∈ S, ∀ y, 0 < mass w x y → y ∉ M → y ∈ S

/-- Every surviving piece has at least two pairs of uses crossing to marked sites. -/
theorem boundary {M S : Finset (Site L)} (h : Piece w M S) :
    2 ≤ ∑ x ∈ S, ∑ y ∈ M, mass w x y := by
  have hsum : (∑ x ∈ S, ∑ y ∈ S, mass w x y) + (∑ x ∈ S, ∑ y ∈ M, mass w x y) =
      ∑ _x ∈ S, 4 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.sum_union h.away]
    refine Eq.trans ?_ (row hn x)
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
    by_contra hh
    simp only [Finset.mem_union, not_or] at hy
    exact hy.1 (h.closed x hx y (Nat.pos_of_ne_zero hh) hy.2)
  have he : (∑ x ∈ S, ∑ y ∈ S, mass w x y) = 2 * ∑ x ∈ S, ∑ y ∈ S, pos w x y := by
    simp only [mass, Finset.sum_add_distrib, two_mul]
    exact congrArg (_ + ·) Finset.sum_comm
  rw [he, Finset.sum_const, smul_eq_mul] at hsum
  by_contra hlt
  have hz : ∑ x ∈ S, ∑ y ∈ M, mass w x y = 0 := by omega
  have step (x y : Site L) (hx : x ∈ S) (hp : 0 < mass w x y) : y ∈ S := by
    apply h.closed x hx y hp
    intro hy
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hz x hx
    exact hp.ne' ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hzero y hy)
  have path (x y : Site L) (hj : Joined w x y) : x ∈ S ↔ y ∈ S := by
    induction hj with
    | rel x y hxy =>
      obtain ⟨u,hu,rfl,rfl⟩ := hxy
      have hh := use_pos hn u hu
      exact ⟨fun hx ↦ step _ _ hx hh, fun hy ↦ step _ _ hy (by rw [symm]; exact hh)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  obtain ⟨r,hr,x,hx,hj⟩ := h.reach
  exact Finset.disjoint_left.mp h.away ((path r x hj).mpr hx) hr

/-- Uniform volume-independent bound for disjoint pieces of the occupied component. -/
theorem deletion {M : Finset (Site L)} (P : Finset (Finset (Site L)))
    (hp : ∀ S ∈ P, Piece w M S) (hd : (P : Set (Finset (Site L))).PairwiseDisjoint id) :
    P.card ≤ 2 * M.card := by
  have h : P.card * 2 ≤ M.card * 4 := by
    calc
      _ = ∑ _S ∈ P, 2 := by simp
      _ ≤ ∑ S ∈ P, ∑ x ∈ S, ∑ y ∈ M, mass w x y :=
        Finset.sum_le_sum fun S hs ↦ boundary hn (hp S hs)
      _ = ∑ x ∈ P.biUnion id, ∑ y ∈ M, mass w x y :=
        (Finset.sum_biUnion hd).symm
      _ ≤ ∑ x, ∑ y ∈ M, mass w x y :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = M.card * 4 := by
        rw [Finset.sum_comm]
        simp_rw [show ∀ y, ∑ x, mass w x y = 4 from fun y ↦ by
          simp_rw [show ∀ x, mass w x y = mass w y x from fun x ↦ symm w x y]
          exact row hn y]
        simp
  omega

/-- Repeated insertions charge only their distinct sites. -/
theorem four (t : List (Insertion L)) (ht : t.length ≤ 4) (P : Finset (Finset (Site L)))
    (hp : ∀ S ∈ P, Piece w (t.map Prod.fst).toFinset S)
    (hd : (P : Set (Finset (Site L))).PairwiseDisjoint id) :
    P.card ≤ 8 := by
  have hh := deletion hn P hp hd
  have hm := List.toFinset_card_le (t.map Prod.fst)
  rw [List.length_map] at hm
  omega

/-- Unoriented paths along occupied anchors avoiding the deleted set. -/
def Survives (w : List (Use L)) (M : Finset (Site L)) :=
  Relation.EqvGen (fun x y ↦ x ∉ M ∧ y ∉ M ∧ 0 < mass w x y)

open Classical in
/-- The residual class of an undeleted site. -/
noncomputable def block (w : List (Use L)) (M : Finset (Site L)) (x : Site L) :=
  Finset.univ.filter fun y ↦ y ∉ M ∧ Survives w M x y

open Classical in
/-- Distinct nonempty components obtained by deleting M from the Joined class of r. -/
noncomputable def pieces (w : List (Use L)) (M : Finset (Site L)) (r : Site L) :=
  (Finset.univ.filter fun x ↦ x ∉ M ∧ Joined w r x).image (block w M)

omit hn in
theorem of_pieces {M S : Finset (Site L)} (hr : r ∈ M) (hs : S ∈ pieces w M r) :
    Piece w M S := by
  classical
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hx,hj⟩ := (Finset.mem_filter.mp hx).2
  refine ⟨Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_filter.mp h).2.1,
    ⟨r,hr,x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,Relation.EqvGen.refl _⟩,hj⟩,?_⟩
  intro y hy z hp hz
  obtain ⟨hy,he⟩ := (Finset.mem_filter.mp hy).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,
    Relation.EqvGen.trans _ _ _ he (Relation.EqvGen.rel _ _ ⟨hy,hz,hp⟩)⟩

omit hn in
theorem disjoint (w : List (Use L)) (M : Finset (Site L)) (r : Site L) :
    (pieces w M r : Set (Finset (Site L))).PairwiseDisjoint id := by
  classical
  intro S hs T ht hne
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht
  refine Finset.disjoint_left.mpr fun z hx hy ↦ hne ?_
  have hx : Survives w M x z := (Finset.mem_filter.mp hx).2.2
  have hy : Survives w M y z := (Finset.mem_filter.mp hy).2.2
  have h : Survives w M x y :=
    Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.symm _ _ hy)
  ext a
  simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ ↦
    ⟨fun ha ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) ha,
     fun ha ↦ Relation.EqvGen.trans _ _ _ h ha⟩

/-- Applied at a marked root of a four-insertion witness. -/
theorem pieces_le_eight (t : List (Insertion L)) (ht : t.length ≤ 4)
    (hr : r ∈ (t.map Prod.fst).toFinset) :
    (pieces w (t.map Prod.fst).toFinset r).card ≤ 8 :=
  four hn t ht _ (fun _ hs ↦ of_pieces hr hs) (disjoint _ _ _)

end SKEFTHawking.ADW.MarkedCut

/-!
# Reciprocal linear completions after deletion

Record a backward choice at each ordinary linear site and axis. One bit at each
possible marked predecessor and one per full periodic line suffice for reconstruction.
Only the support pattern is counted, without internal indices or word order.
-/

namespace SKEFTHawking.ADW.LinearCompletion
open FiniteGrassmannComponent FiniteGrassmannLinkSymmetry FiniteGrassmannCoframe
open Incidence MarkedDefect
noncomputable section
variable {L : Torus} {S : Finset (Site L)} {w : List (Use L)}
  {t : List (Insertion L)} {v : List (Site L)}

/-- Only marked axes that can both send and receive can begin a linear run. -/
def ports (t : List (Insertion L)) (v : List (Site L)) : Finset (Site L × Fin 4) :=
  Finset.univ.filter fun p ↦ 0 < marks p.1 t ∧
    (if v.count p.1 = 1 then (axes p.1 t).count p.2 = 0 else 0 < (axes p.1 t).count p.2)

private theorem tally {α : Type} [Fintype α] [DecidableEq α] (l : List α) :
    ∑ x : α, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

/-- Each insertion pays for at most two possible starts, even with repeated axes. -/
theorem portBound (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0) :
    (ports t v).card ≤ 2 * t.length := by
  rw [ports, Finset.card_filter, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x : Site L, 2 * marks x t := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hm : 0 < marks x t
      · by_cases hv : v.count x = 1
        · apply le_trans (b := ∑ i, incoming w x i)
          · refine Finset.sum_le_sum fun i _ ↦ ?_
            have h := single ht hn x hv i
            simp only [hm, hv, ite_true, true_and]
            split <;> omega
          · have := budget ht hn x
            omega
        · apply le_trans (b := ∑ i : Fin 4, (axes x t).count i)
          · refine Finset.sum_le_sum fun i _ ↦ ?_
            simp only [hm, hv, ite_false, true_and]
            split <;> omega
          · rw [tally, axes_length]
      · simp [hm]
    _ = _ := by simp only [marks, ← Finset.mul_sum, tally, List.length_map]

/-- False padding outside the specified region. -/
def pattern (S : Finset (Site L)) (w : List (Use L)) (p : Site L × Fin 4) : Bool :=
  decide (p.1 ∈ S ∧ 0 < uses false p.1 p.2 w)

/-- Necessary one-sided recurrence. The opposite end may impose extra restrictions. -/
def Compatible (S : Finset (Site L)) (B : Finset (Site L × Fin 4)) (f : Site L × Fin 4 → Bool) : Prop :=
  ∀ x i, (x ∉ S → f (x,i) = false) ∧
    (x ∈ S → (backward L x i,i) ∉ B →
      f (x,i) = if backward L x i ∈ S then !(f (backward L x i,i)) else false)

/-- On a linear region closed under occupied steps to undeleted sites, reciprocity
forces alternation, including when forward and backward neighbours coincide. -/
theorem compatible (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0)
    (hs : ∀ x ∈ S, marks x t = 0 ∧ v.count x = 1)
    (hc : ∀ x ∈ S, ∀ i, 0 < uses false x i w → marks (backward L x i) t = 0 → backward L x i ∈ S) :
    Compatible S (ports t v) (pattern S w) := by
  intro x i
  refine ⟨fun hx ↦ by simp [pattern, hx], ?_⟩
  intro hx hm
  split
  · next hy =>
      have hr := ((unmarked ht hn x (hs x hx).1 i).1 (hs x hx).2).2
      have hnil : axes (backward L x i) t = [] :=
        List.length_eq_zero_iff.mp (by rw [axes_length, (hs _ hy).1, mul_zero])
      have ho := owner ht (backward L x i) i
      rw [(hs _ hy).2, hnil, List.count_nil] at ho
      by_cases h : 0 < uses false x i w
      · have hh : ¬ 0 < uses false (backward L x i) i w := by omega
        simp [pattern, hx, hy, h, hh]
      · have hh : 0 < uses false (backward L x i) i w := by omega
        simp [pattern, hx, hy, h, hh]
  · next hy =>
      have h : ¬ 0 < uses false x i w := by
        intro hp
        have hz : 0 < marks (backward L x i) t :=
          Nat.pos_of_ne_zero fun he ↦ hy (hc x hx i hp he)
        apply hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, ?_⟩
        change if v.count (backward L x i) = 1 then
          (axes (backward L x i) t).count i = 0 else 0 < (axes (backward L x i) t).count i
        split
        · next hv =>
            have h := single ht hn _ hv i
            unfold incoming at h
            rw [forward_backward] at h
            omega
        · next hv =>
            have h := marked_bound ht hn _ hz
            have ho := owner ht (backward L x i) i
            have hr := ((unmarked ht hn x (hs x hx).1 i).1 (hs x hx).2).2
            omega
      simp [pattern, hx, h]

/-- A backward walk either exits the region or encounters a chosen periodic seed. -/
def Hits (S : Finset (Site L)) (R : Finset (Site L × Fin 4)) : Prop :=
  ∀ x i, ∃ n : ℕ, (fun y ↦ backward L y i)^[n] x ∉ S ∨
    ((fun y ↦ backward L y i)^[n] x, i) ∈ R

/-- The marked bits cost at most eight for four insertions, irrespective of volume. -/
theorem count {B : Finset (Site L × Fin 4)} (R : Finset (Site L × Fin 4)) (hr : Hits S R)
    (A : Finset (Site L × Fin 4 → Bool)) (ha : ∀ f ∈ A, Compatible S B f) :
    A.card ≤ 2 ^ (B.card + R.card) := by
  classical
  let code (f : Site L × Fin 4 → Bool) : (B → Bool) × (R → Bool) :=
    (fun b ↦ f (forward L b.val.1 b.val.2,b.val.2), fun p ↦ f p)
  have hinj : Set.InjOn code (A : Set (Site L × Fin 4 → Bool)) := by
    intro f hf g hg he
    funext p
    obtain ⟨x,i⟩ := p
    obtain ⟨n,hn⟩ := hr x i
    induction n generalizing x with
    | zero =>
      rcases hn with hx | hx
      · exact ((ha f hf x i).1 hx).trans ((ha g hg x i).1 hx).symm
      · exact congrFun (congrArg Prod.snd he) ⟨(x,i),hx⟩
    | succ n ih =>
      by_cases hx : x ∈ S
      · by_cases hm : (backward L x i,i) ∈ B
        · have h := congrFun (congrArg Prod.fst he) ⟨(backward L x i,i),hm⟩
          simpa only [code, forward_backward] using h
        · rw [(ha f hf x i).2 hx hm, (ha g hg x i).2 hx hm, ih (backward L x i) hn]
      · exact ((ha f hf x i).1 hx).trans ((ha g hg x i).1 hx).symm
  have h := Finset.card_le_card_of_injOn (s := A) (t := Finset.univ) code
    (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [Fintype.card_fun, pow_add] using h

end
end SKEFTHawking.ADW.LinearCompletion

namespace SKEFTHawking.ADW.LinearCompletion
open FiniteGrassmannComponent FiniteGrassmannLinkSymmetry FiniteGrassmannCoframe
open Incidence MarkedDefect MarkedCut
variable {L : Torus} {S : Finset (Site L)} {t : List (Insertion L)} {v : List (Site L)}

/-- At fixed tags, vertex list and linear region, the number of different signed
patterns realized by nonvanishing words costs at most eight bits beyond periodic seeds.
The region can be the union of all linear pieces in the marked component. -/
theorem fourPatterns (ht : t.length ≤ 4)
    (hs : ∀ x ∈ S, marks x t = 0 ∧ v.count x = 1)
    (R : Finset (Site L × Fin 4)) (hr : Hits S R)
    (A : Finset (Site L × Fin 4 → Bool))
    (ha : ∀ f ∈ A, ∃ w, Tagged L w t v ∧ Incidence.weight w ≠ 0 ∧
      Piece w (t.map Prod.fst).toFinset S ∧ f = pattern S w) :
    A.card ≤ 2 ^ (8 + R.card) := by
  by_cases he : A.Nonempty
  · obtain ⟨f,hf⟩ := he
    obtain ⟨w,hw,hn,_⟩ := ha f hf
    have hb := portBound hw hn
    refine le_trans (count (B := ports t v) R hr A ?_) (Nat.pow_le_pow_right (by decide) (by omega))
    intro g hg
    obtain ⟨u,hu,hn',hp,rfl⟩ := ha g hg
    refine compatible hu hn' hs ?_
    intro x hx i hi hm
    apply hp.closed x hx (backward L x i)
    · rw [MarkedCut.symm, mass]
      apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
      apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j ↦
        if forward L (backward L x i) j = x then MarkedCut.pairs u (backward L x i) j else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      rw [forward_backward, ite_eq_left rfl, MarkedCut.pairs, forward_backward]
      obtain ⟨a,ha'⟩ := link_parity hn' (backward L x i) i
      rw [forward_backward] at ha'
      omega
    · simpa only [List.mem_toFinset] using List.count_eq_zero.mp hm
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

end SKEFTHawking.ADW.LinearCompletion
