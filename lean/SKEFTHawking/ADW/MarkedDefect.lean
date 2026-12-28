import SKEFTHawking.ADW.FiniteGrassmannComponent
import SKEFTHawking.ADW.CosmologicalIncidence

/-!
# Marked local defects in finite cosmological words

The list of insertions retains both ordered metric axes, including repetitions.
All selection rules concern necessary conditions for individual integrated words.
-/

namespace SKEFTHawking.ADW.MarkedDefect
open FiniteGrassmannComponent FiniteGrassmannLinkSymmetry FiniteGrassmannCoframe
open Incidence
noncomputable section
variable {L : Torus} {w : List (Use L)} {t : List (Insertion L)} {v : List (Site L)}

def axes (x : Site L) : List (Insertion L) → List (Fin 4)
  | [] => []
  | (y,i,j,_) :: ts => if y = x then i :: j :: axes x ts else axes x ts

def marks (x : Site L) (ts : List (Insertion L)) := (ts.map Prod.fst).count x

def incoming (w : List (Use L)) (x : Site L) (i : Fin 4) :=
  uses false (forward L x i) i w + uses true (backward L x i) i w

theorem axes_length (x : Site L) (ts : List (Insertion L)) :
    (axes x ts).length = 2 * marks x ts := by
  unfold marks
  induction ts with
  | nil => simp [axes]
  | cons a ts ih =>
    rcases a with ⟨y,i,j,k⟩
    by_cases h : y = x <;> simp [axes, h, ih]
    omega

theorem owner (ht : Tagged L w t v) (x : Site L) (i : Fin 4) :
    uses true x i w + uses false x i w = v.count x + (axes x t).count i := by
  induction ht with
  | nil => simp [uses, axes]
  | metric y j k l a b _ ih =>
    by_cases h : y = x <;> simp [axes, h, uses, hit, List.count_cons] <;> grind
  | vertex y j k l r a b d e _ _ ih =>
    fin_cases i <;> simp [uses, hit, List.count_cons] <;> grind

private theorem total (l : List (Fin 4)) : ∑ i : Fin 4, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem budget (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0) (x : Site L) :
    4 * v.count x + 2 * marks x t + ∑ i, incoming w x i = 8 := by
  have h := saturation hn x
  rw [degree_split] at h
  simp_rw [owner ht] at h
  rw [Finset.sum_add_distrib, total, axes_length] at h
  simpa [incoming] using h

theorem lower (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0) (x : Site L) (i : Fin 4) :
    (v.count x + (axes x t).count i) % 2 ≤ incoming w x i := by
  have := owner ht x i
  obtain ⟨a,ha⟩ := link_parity hn x i
  obtain ⟨b,hb⟩ := link_parity hn (backward L x i) i
  rw [forward_backward] at hb
  unfold incoming
  omega

theorem odd_bound (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0) (x : Site L) :
    (∑ i : Fin 4, (v.count x + (axes x t).count i) % 2) ≤ ∑ i, incoming w x i :=
  Finset.sum_le_sum fun i _ ↦ lower ht hn x i

/-- Each axis at a single vertex has exactly one further endpoint. It can be
a metric use or an arrival, even with arbitrary neighbouring insertions. -/
theorem single (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0)
    (x : Site L) (hv : v.count x = 1) (i : Fin 4) :
    (axes x t).count i + incoming w x i = 1 := by
  have lo (j : Fin 4) : 1 ≤ (axes x t).count j + incoming w x j := by
    have := lower ht hn x j
    omega
  by_contra hne
  have hlt : (∑ _j : Fin 4, (1 : ℕ)) <
      ∑ j : Fin 4, ((axes x t).count j + incoming w x j) :=
    Finset.sum_lt_sum (fun j _ ↦ lo j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (lo i) (Ne.symm hne)⟩
  rw [Finset.sum_add_distrib, total, axes_length] at hlt
  simp at hlt
  have := budget ht hn x
  omega

theorem unmarked (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0)
    (x : Site L) (hx : marks x t = 0) (i : Fin 4) :
    (v.count x = 1 → uses true x i w = uses false (forward L x i) i w ∧
      uses false x i w = uses true (backward L x i) i w) ∧
    (v.count x = 2 → (uses true x i w = 2 ∨ uses false x i w = 2) ∧ incoming w x i = 0) := by
  have he : axes x t = [] := List.length_eq_zero_iff.mp (by rw [axes_length, hx, mul_zero])
  have hs := budget ht hn x
  have ho := owner ht x i
  simp only [he, List.count_nil, Nat.add_zero] at ho
  obtain ⟨k,hk⟩ := link_parity hn x i
  obtain ⟨l,hl⟩ := link_parity hn (backward L x i) i
  rw [forward_backward] at hl
  constructor
  · intro h
    have eq := single ht hn x h i
    rw [he, List.count_nil, zero_add] at eq
    unfold incoming at eq
    omega
  · intro h
    have hh : incoming w x i ≤ ∑ j, incoming w x j :=
      Finset.single_le_sum (f := incoming w x) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hz : incoming w x i = 0 := by omega
    unfold incoming at hz ⊢
    omega

theorem marked_bound (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0)
    (x : Site L) (hx : 0 < marks x t) : v.count x ≤ 1 := by
  have := budget ht hn x
  omega

theorem one (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0)
    (x : Site L) (hv : v.count x = 1) (hx : marks x t = 1) :
    (axes x t).Nodup ∧ ∑ i, incoming w x i = 2 := by
  have := budget ht hn x
  refine ⟨List.nodup_iff_count_le_one.mpr ?_, by omega⟩
  intro i
  have := single ht hn x hv i
  omega

theorem two (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0)
    (x : Site L) (hv : v.count x = 1) (hx : marks x t = 2) (i : Fin 4) :
    (axes x t).count i = 1 ∧ incoming w x i = 0 := by
  have hs := budget ht hn x
  have hi := single ht hn x hv i
  have hh : incoming w x i ≤ ∑ j, incoming w x j :=
    Finset.single_le_sum (f := incoming w x) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Even a marked target of two arrivals on one axis has no cosmological vertex. -/
theorem target (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0)
    (x : Site L) (i : Fin 4) (hi : 2 ≤ incoming w x i) :
    v.count x = 0 ∧ 2 * marks x t + ∑ j, incoming w x j = 8 := by
  have hs := budget ht hn x
  have hh : incoming w x i ≤ ∑ j, incoming w x j :=
    Finset.single_le_sum (f := incoming w x) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hne : v.count x ≠ 1 := by
    intro h
    have := single ht hn x h i
    omega
  omega

/-- Doubled targets whose incoming degree falls short of the ordinary eight. -/
def exceptions (w : List (Use L)) (v : List (Site L)) : Finset (Site L) := by
  classical
  exact Finset.univ.filter fun y ↦ (∑ j, incoming w y j) < 8 ∧ ∃ x i, v.count x = 2 ∧
    ((uses true x i w = 2 ∧ forward L x i = y) ∨
     (uses false x i w = 2 ∧ backward L x i = y))

theorem confined (ht : Tagged L w t v) (hn : Incidence.weight w ≠ 0) :
    exceptions w v ⊆ (t.map Prod.fst).toFinset := by
  classical
  intro y hy
  obtain ⟨hy',x,i,_,hstep⟩ := (Finset.mem_filter.mp hy).2
  have hi : 2 ≤ incoming w y i := by
    unfold incoming
    rcases hstep with ⟨hf,rfl⟩ | ⟨hb,rfl⟩
    · rw [backward_forward]
      omega
    · rw [forward_backward]
      omega
  have hs := (target ht hn y i hi).2
  rw [List.mem_toFinset, ← List.count_pos_iff]
  change 0 < marks y t
  omega

/-- The same connected witness obeys the marked local rules. The cardinal bound
counts distinct deficient targets, not the size of its connected component. -/
theorem four_defects (hL : ∀ μ, 2 ∣ L.extent μ) (a : ℂ) (A B C D : MetricLabel L)
    (hn : metricFour a A B C D ≠ 0) :
    ∃ i j k l w v, Tagged L w [insertAt A i, insertAt B j, insertAt C k, insertAt D l] v ∧
      Incidence.weight w ≠ 0 ∧ Joined w A.1 B.1 ∧ Joined w A.1 C.1 ∧ Joined w A.1 D.1 ∧
      exceptions w v ⊆ [A.1,B.1,C.1,D.1].toFinset ∧ (exceptions w v).card ≤ 4 := by
  obtain ⟨i,j,k,l,w,v,ht,hw,hb,hc,hd⟩ := metricFour_support hL a A B C D hn
  have hs : exceptions w v ⊆ [A.1,B.1,C.1,D.1].toFinset := confined ht hw
  exact ⟨i,j,k,l,w,v,ht,hw,hb,hc,hd,hs,
    (Finset.card_le_card hs).trans (List.toFinset_card_le _)⟩

end
end SKEFTHawking.ADW.MarkedDefect
