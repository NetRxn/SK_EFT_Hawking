/-
Counting connected vertex sets of a bounded-degree graph.

In a finite graph of maximum degree at most `Δ = k + 1`, a fixed vertex lies in
at most `(mk + 1).choose (m - 1)` connected vertex sets of size `m`
(`card_connected_le`), and for `k, m ≥ 1` in at most `(ek)^m / k` of them
(`card_connected_le_exp`). This is the counting input of Peierls arguments:
percolation, polymer expansions and noise thresholds for sparse codes.

Proof. Grow the set from `v` one vertex at a time. The state is a pair
`(A, F)`: vertices already accepted and vertices already refused, the refused
ones all adjacent to `A`. An undecided neighbour `u` of `A` is either in the
set or not, which gives Pascal's recursion for the count. Every decided vertex
is in the set or next to it. The set has at least `m - 1` edges inside, so
there are at most `m(Δ - 1) + 2` such vertices; `m` of them are accepted, and
the first is fixed.
-/

import Mathlib

namespace SKEFTHawking.FaultTolerance

open Finset

variable {V : Type*} [DecidableEq V]

/-- `S` has no proper nonempty subset without an edge to the rest of `S`. For a
nonempty set this is connectedness of the induced subgraph
(`noCut_of_induce_connected`, `induce_connected_of_noCut`). -/
def NoCut (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ a ∈ T, ∃ u ∈ S \ T, G.Adj a u

/-- A connected vertex set has an edge across every cut. -/
theorem noCut_of_induce_connected {G : SimpleGraph V} {S : Finset V}
    (h : (G.induce (S : Set V)).Connected) : NoCut G S := by
  intro T hTS hT hne
  obtain ⟨a, ha⟩ := hT
  obtain ⟨b, hbS, hbT⟩ : ∃ b ∈ S, b ∉ T := by
    by_contra hcon
    push Not at hcon
    exact hne (hTS.antisymm hcon)
  obtain ⟨w⟩ := h.preconnected ⟨a, hTS ha⟩ ⟨b, hbS⟩
  obtain ⟨e, -, h1, h2⟩ :=
    w.exists_boundary_dart {x : (S : Set V) | (x : V) ∈ T} ha hbT
  exact ⟨e.fst, h1, e.snd, mem_sdiff.2 ⟨e.snd.2, h2⟩, e.adj⟩

/-- A nonempty vertex set with an edge across every cut is connected. -/
theorem induce_connected_of_noCut {G : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) (h : NoCut G S) : (G.induce (S : Set V)).Connected := by
  classical
  obtain ⟨v, hv⟩ := hS
  let v' : (S : Set V) := ⟨v, hv⟩
  let T : Finset V := S.filter fun x => ∃ hx : x ∈ S,
    (G.induce (S : Set V)).Reachable v' ⟨x, hx⟩
  have hvT : v ∈ T := mem_filter.2 ⟨hv, hv, SimpleGraph.Reachable.refl _⟩
  have hT : T = S := by
    by_contra hne
    obtain ⟨a, ha, u, hu, hau⟩ := h T (filter_subset _ _) ⟨v, hvT⟩ hne
    obtain ⟨huS, huT⟩ := mem_sdiff.1 hu
    obtain ⟨haS, _, har⟩ := mem_filter.1 ha
    refine huT (mem_filter.2 ⟨huS, huS, har.trans (SimpleGraph.Adj.reachable ?_)⟩)
    exact hau
  have hreach : ∀ x : (S : Set V), (G.induce (S : Set V)).Reachable v' x := by
    intro x
    have hx : (x : V) ∈ T := by rw [hT]; exact x.2
    exact (mem_filter.1 hx).2.2
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨v', hreach⟩

variable [Fintype V]

open Classical in
/-- The sets of size `m` without a cut that contain `A` and avoid `F`. -/
private noncomputable def grown (G : SimpleGraph V) (m : ℕ) (A F : Finset V) :
    Finset (Finset V) :=
  univ.filter fun S => S.card = m ∧ A ⊆ S ∧ Disjoint S F ∧ NoCut G S

private theorem mem_grown {G : SimpleGraph V} {m : ℕ} {A F S : Finset V} :
    S ∈ grown G m A F ↔ S.card = m ∧ A ⊆ S ∧ Disjoint S F ∧ NoCut G S := by
  simp [grown]

private theorem card_grown_le_one {G : SimpleGraph V} {m : ℕ} {A F : Finset V}
    (h : m ≤ A.card) : (grown G m A F).card ≤ 1 := by
  rw [card_le_one]
  have key : ∀ S ∈ grown G m A F, S = A := fun S hS => by
    obtain ⟨h1, h2, -, -⟩ := mem_grown.1 hS
    exact (eq_of_subset_of_card_le h2 (by omega)).symm
  intro S hS T hT
  rw [key S hS, key T hT]

/-- It is enough to bound the count when `A` has an undecided neighbour. -/
private theorem card_grown_base {G : SimpleGraph V} {m N : ℕ} {A F : Finset V}
    (hA : A.Nonempty)
    (h : (∃ u, u ∉ A ∧ u ∉ F ∧ ∃ a ∈ A, G.Adj a u) →
      (grown G m A F).card ≤ N.choose (m - A.card)) :
    (grown G m A F).card ≤ N.choose (m - A.card) := by
  by_cases hu : ∃ u, u ∉ A ∧ u ∉ F ∧ ∃ a ∈ A, G.Adj a u
  · exact h hu
  have key : ∀ S ∈ grown G m A F, A = S := fun S hS => by
    obtain ⟨-, h2, h3, h4⟩ := mem_grown.1 hS
    by_contra hne
    obtain ⟨a, ha, u, huS, hau⟩ := h4 A h2 hA hne
    obtain ⟨huS, huA⟩ := mem_sdiff.1 huS
    exact hu ⟨u, huA, disjoint_left.1 h3 huS, a, ha, hau⟩
  obtain hk | hk := Nat.eq_zero_or_pos (m - A.card)
  · rw [hk, Nat.choose_zero_right]
    exact card_grown_le_one (by omega)
  · have hempty : grown G m A F = ∅ := eq_empty_iff_forall_notMem.2 fun S hS => by
      have h1 := (mem_grown.1 hS).1
      rw [← key S hS] at h1
      omega
    rw [hempty, card_empty]
    exact Nat.zero_le _

/-- A connected set of `m` vertices has at least `m - 1` edges inside, so the
numbers of neighbours inside the set add up to at least `2(m - 1)`. -/
private theorem two_mul_card_le_sum_inside {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : S.Nonempty) (h : NoCut G S) :
    2 * S.card ≤ (∑ s ∈ S, (G.neighborFinset s ∩ S).card) + 2 := by
  classical
  have hconn := induce_connected_of_noCut hS h
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))
  have h3 : ∀ s : (S : Set V), (G.induce (S : Set V)).degree s =
      (G.neighborFinset s ∩ S).card := by
    intro s
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← card_map (Function.Embedding.subtype _)]
    congr 1
    ext t
    simp [and_comm]
  have h4 : ∑ s : (S : Set V), (G.induce (S : Set V)).degree s =
      ∑ s ∈ S, (G.neighborFinset s ∩ S).card := by
    rw [sum_congr rfl fun s _ => h3 s]
    exact sum_coe_sort S fun s => (G.neighborFinset s ∩ S).card
  have h5 : Nat.card (S : Set V) = S.card := by simp
  have h6 : Nat.card (G.induce (S : Set V)).edgeSet =
      (G.induce (S : Set V)).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [h5, h6] at h1
  omega

/-- A connected set of `m` vertices together with its neighbours has at most
`m(Δ - 1) + 2` elements: `mΔ` edge ends leave the set's vertices, at least
`2(m - 1)` of them stay inside. -/
private theorem card_closedNeighborhood_le {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hΔ : ∀ v, G.degree v ≤ k + 1) {S : Finset V} (hS : S.Nonempty) (h : NoCut G S) :
    (S ∪ S.biUnion fun s => G.neighborFinset s \ S).card ≤ S.card * k + 2 := by
  have h1 := two_mul_card_le_sum_inside hS h
  have h2 : (S.biUnion fun s => G.neighborFinset s \ S).card ≤
      ∑ s ∈ S, (G.neighborFinset s \ S).card := card_biUnion_le
  have h3 : ∑ s ∈ S, (G.neighborFinset s ∩ S).card + ∑ s ∈ S, (G.neighborFinset s \ S).card ≤
      S.card * (k + 1) := by
    rw [← sum_add_distrib, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun s _ => ?_
    rw [card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
    exact hΔ s
  have h4 := card_union_le S (S.biUnion fun s => G.neighborFinset s \ S)
  rw [mul_add, mul_one] at h3
  omega

/-- Accepted, refused and undecided neighbouring vertices all lie in the set or
next to it. -/
private theorem card_decided_lt {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}
    (hΔ : ∀ v, G.degree v ≤ k + 1) {A F S : Finset V} {u : V}
    (hS : S ∈ grown G m A F) (hF : ∀ f ∈ F, ∃ a ∈ A, G.Adj a f)
    (huA : u ∉ A) (huF : u ∉ F) (hu : ∃ a ∈ A, G.Adj a u) :
    A.card + F.card + 1 ≤ m * k + 2 := by
  obtain ⟨hcard, hAS, hSF, hcut⟩ := mem_grown.1 hS
  have hne : S.Nonempty := hu.imp fun a ha => hAS ha.1
  have hnext : ∀ x, (∃ a ∈ A, G.Adj a x) →
      x ∈ S ∪ S.biUnion fun s => G.neighborFinset s \ S := by
    rintro x ⟨a, ha, hax⟩
    by_cases hx : x ∈ S
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_biUnion.2
        ⟨a, hAS ha, mem_sdiff.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hax, hx⟩⟩)
  have hsub : insert u (A ∪ F) ⊆ S ∪ S.biUnion fun s => G.neighborFinset s \ S := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hnext x hu
    rcases mem_union.1 hx with hx | hx
    · exact mem_union_left _ (hAS hx)
    · exact hnext x (hF x hx)
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem (by simp [huA, huF]),
    card_union_of_disjoint (hSF.mono_left hAS)] at h1
  exact h1.trans (hcard ▸ card_closedNeighborhood_le hΔ hne hcut)

private theorem card_grown_le (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ}
    (hΔ : ∀ v, G.degree v ≤ k + 1) :
    ∀ (N : ℕ) (A F : Finset V), m * k + 2 - (A.card + F.card) = N → A.Nonempty →
      (∀ f ∈ F, ∃ a ∈ A, G.Adj a f) →
      (grown G m A F).card ≤ N.choose (m - A.card) := by
  intro N
  induction N with
  | zero =>
    intro A F hN hA hF
    refine card_grown_base hA fun hu => ?_
    obtain ⟨u, huA, huF, hu⟩ := hu
    refine (card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun S hS => ?_)).trans_le
      (Nat.zero_le _)
    have := card_decided_lt hΔ hS hF huA huF hu
    omega
  | succ N ih =>
    intro A F hN hA hF
    refine card_grown_base hA fun hu => ?_
    obtain ⟨u, huA, huF, hu⟩ := hu
    obtain hk | hk := Nat.eq_zero_or_pos (m - A.card)
    · rw [hk, Nat.choose_zero_right]
      exact card_grown_le_one (by omega)
    have hsplit : grown G m A F ⊆ grown G m (insert u A) F ∪ grown G m A (insert u F) := by
      intro S hS
      obtain ⟨h1, h2, h3, h4⟩ := mem_grown.1 hS
      rw [mem_union, mem_grown, mem_grown]
      by_cases huS : u ∈ S
      · exact Or.inl ⟨h1, insert_subset huS h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, disjoint_insert_right.2 ⟨huS, h3⟩, h4⟩
    have h1 := ih (insert u A) F (by rw [card_insert_of_notMem huA]; omega)
      (insert_nonempty _ _) fun f hf => by
        obtain ⟨a, ha, haf⟩ := hF f hf
        exact ⟨a, mem_insert_of_mem ha, haf⟩
    have h2 := ih A (insert u F) (by rw [card_insert_of_notMem huF]; omega) hA fun f hf => by
        rcases mem_insert.1 hf with rfl | hf
        · exact hu
        · exact hF f hf
    rw [card_insert_of_notMem huA] at h1
    obtain ⟨j, hk'⟩ : ∃ j, m - A.card = j + 1 := ⟨m - A.card - 1, by omega⟩
    rw [show m - (A.card + 1) = j by omega] at h1
    rw [hk'] at h2 ⊢
    calc (grown G m A F).card
        ≤ (grown G m (insert u A) F).card + (grown G m A (insert u F)).card :=
          (card_le_card hsplit).trans (card_union_le _ _)
      _ ≤ N.choose j + N.choose (j + 1) := add_le_add h1 h2
      _ = (N + 1).choose (j + 1) := (Nat.choose_succ_succ _ _).symm

/-- **Connected sets through a vertex.** In a graph of maximum degree at most
`k + 1`, a vertex lies in at most `(mk + 1).choose (m - 1)` vertex sets of size
`m` without a cut. -/
theorem card_noCut_le (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ}
    (hΔ : ∀ v, G.degree v ≤ k + 1) (v : V) (𝒮 : Finset (Finset V))
    (h𝒮 : ∀ S ∈ 𝒮, v ∈ S ∧ S.card = m ∧ NoCut G S) :
    𝒮.card ≤ (m * k + 1).choose (m - 1) := by
  have h := card_grown_le G (m := m) hΔ _ {v} ∅ rfl (singleton_nonempty v) (by simp)
  rw [card_singleton, card_empty] at h
  refine (card_le_card fun S hS => ?_).trans h
  obtain ⟨h1, h2, h3⟩ := h𝒮 S hS
  exact mem_grown.2 ⟨h2, singleton_subset_iff.2 h1, disjoint_empty_right S, h3⟩

/-- The same count for connected induced subgraphs in Mathlib's sense. -/
theorem card_connected_le (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ}
    (hΔ : ∀ v, G.degree v ≤ k + 1) (v : V) (𝒮 : Finset (Finset V))
    (h𝒮 : ∀ S ∈ 𝒮, v ∈ S ∧ S.card = m ∧ (G.induce (S : Set V)).Connected) :
    𝒮.card ≤ (m * k + 1).choose (m - 1) :=
  card_noCut_le G hΔ v 𝒮 fun S hS =>
    ⟨(h𝒮 S hS).1, (h𝒮 S hS).2.1, noCut_of_induce_connected (h𝒮 S hS).2.2⟩

/-- `k · (mk + 1).choose (m - 1) ≤ (ek)^m`. -/
theorem mul_choose_le_exp_pow {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (k : ℝ) * ((m * k + 1).choose (m - 1) : ℝ) ≤ (Real.exp 1 * k) ^ m := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain rfl | hm2 := hm.eq_or_lt
  · have := Real.one_le_exp (zero_le_one (α := ℝ))
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one]
    nlinarith
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  set M : ℝ := (j : ℝ) + 1 with hM
  have hMpos : 0 < M := by positivity
  have hMk : 0 < M * k := by positivity
  rw [Nat.add_sub_cancel]
  -- the extra `1` in `mk + 1` costs at most a factor `e`
  have h1 : (M * k + 1) ^ j ≤ (M * k) ^ j * Real.exp 1 := by
    have h2 : M * k + 1 = M * k * (1 / (M * k) + 1) := by
      field_simp; ring
    have h3 : (1 / (M * k) + 1) ^ j ≤ Real.exp 1 := by
      calc (1 / (M * k) + 1) ^ j ≤ Real.exp (1 / (M * k)) ^ j := by
            gcongr; exact Real.add_one_le_exp _
        _ = Real.exp (j * (1 / (M * k))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp 1 := by
            apply Real.exp_le_exp.2
            rw [mul_one_div, div_le_one hMk]
            nlinarith
    rw [h2, mul_pow]
    gcongr
  -- Stirling's lower bound pays for it
  have h4 : Real.exp 1 * (M / Real.exp 1) ^ (j + 1) ≤ ((j + 1).factorial : ℝ) := by
    refine le_trans ?_ (Stirling.le_factorial_stirling (j + 1))
    have h5 : Real.exp 1 ≤ √(2 * Real.pi * (j + 1 : ℕ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := Real.exp_one_lt_d9
      have := Real.exp_pos 1
      have := Real.pi_gt_three
      push_cast
      nlinarith
    push_cast
    gcongr
    exact_mod_cast h5
  have h6 : (((j + 1) * k + 1).choose j : ℝ) ≤ (M * k + 1) ^ j / (j.factorial : ℝ) := by
    have := Nat.choose_le_pow_div (α := ℝ) j ((j + 1) * k + 1)
    push_cast at this
    exact this
  have h7 : ((j + 1).factorial : ℝ) = M * j.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hjf : (0 : ℝ) < j.factorial := by positivity
  calc (k : ℝ) * (((j + 1) * k + 1).choose j : ℝ)
      ≤ k * ((M * k) ^ j * Real.exp 1 / j.factorial) := by
        gcongr; exact h6.trans (by gcongr)
    _ = (M * k) ^ (j + 1) * Real.exp 1 / ((j + 1).factorial : ℝ) := by
        rw [h7]; field_simp; ring
    _ ≤ (Real.exp 1 * k) ^ (j + 1) := by
        rw [div_le_iff₀ (by positivity)]
        calc (M * k) ^ (j + 1) * Real.exp 1
            = (Real.exp 1 * k) ^ (j + 1) * (Real.exp 1 * (M / Real.exp 1) ^ (j + 1)) := by
              rw [div_pow, mul_pow, mul_pow]
              have := (Real.exp_pos 1).ne'
              field_simp
          _ ≤ _ := by gcongr

/-- In a graph of maximum degree at most `k + 1` with `k ≥ 1`, a vertex lies in
at most `(ek)^m / k` connected vertex sets of size `m ≥ 1`. -/
theorem card_connected_le_exp (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ} (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hΔ : ∀ v, G.degree v ≤ k + 1) (v : V) (𝒮 : Finset (Finset V))
    (h𝒮 : ∀ S ∈ 𝒮, v ∈ S ∧ S.card = m ∧ (G.induce (S : Set V)).Connected) :
    (𝒮.card : ℝ) ≤ (Real.exp 1 * k) ^ m / k := by
  rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
  refine le_trans ?_ (mul_choose_le_exp_pow hk hm)
  gcongr
  exact card_connected_le G hΔ v 𝒮 h𝒮

end SKEFTHawking.FaultTolerance
