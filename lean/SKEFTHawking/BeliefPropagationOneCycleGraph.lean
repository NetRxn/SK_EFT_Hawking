import Mathlib

/-!
# Finite graphs whose components have at most one cycle

Graph input for the positive belief-propagation dichotomy. A *branching core* is
a graph in which every edge can be continued without backtracking at both ends
and from which a vertex of degree at least three is reachable. A finite graph has
a branching core as a subgraph exactly when some component has more than one cycle.
-/

namespace SKEFTHawking.BeliefPropagation.PositiveCycle

open Finset

variable {U : Type*}

/-- Any two cycles in the same component have the same edges. -/
def AtMostOneCycle (G : SimpleGraph U) : Prop :=
  ∀ ⦃u w : U⦄ (p : G.Walk u u) (q : G.Walk w w), p.IsCycle → q.IsCycle → G.Reachable u w →
    ∀ e, e ∈ p.edges ↔ e ∈ q.edges

/-- `x` has three different neighbours. -/
def Branches (H : SimpleGraph U) (x : U) : Prop :=
  ∃ a b c, H.Adj x a ∧ H.Adj x b ∧ H.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Every edge continues, and every edge is joined to a vertex of degree at
least three. -/
structure BranchingCore (H : SimpleGraph U) (w : U) : Prop where
  cont : ∀ x y, H.Adj x y → ∃ z, H.Adj x z ∧ z ≠ y
  branch : Branches H w
  conn : ∀ x y, H.Adj x y → H.Reachable x w

theorem cycle_two_neighbors {H : SimpleGraph U} {u x : U} {c : H.Walk u u} (hc : c.IsCycle)
    (hx : x ∈ c.support) : ∃ a b, a ≠ b ∧ s(x, a) ∈ c.edges ∧ s(x, b) ∈ c.edges := by
  obtain ⟨a, b, hab, h⟩ := Set.ncard_eq_two.1 (hc.ncard_neighborSet_toSubgraph_eq_two hx)
  refine ⟨a, b, hab, ?_, ?_⟩ <;> rw [← SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges] <;>
    rw [← SimpleGraph.Subgraph.mem_neighborSet, h] <;> simp

/-- Without a vertex of degree three a cycle takes up its whole component. -/
theorem edge_mem_cycle {H : SimpleGraph U} (hno : ∀ x, ¬ Branches H x) {u : U}
    {c : H.Walk u u} (hc : c.IsCycle) {x y : U} (hxy : H.Adj x y) (hr : H.Reachable u x) :
    s(x, y) ∈ c.edges := by
  have step : ∀ x y, H.Adj x y → x ∈ c.support → s(x, y) ∈ c.edges := by
    intro x y hxy hx
    obtain ⟨a, b, hab, ha, hb⟩ := cycle_two_neighbors hc hx
    by_contra h
    exact hno x ⟨a, b, y, c.adj_of_mem_edges ha, c.adj_of_mem_edges hb, hxy, hab,
      fun e => h (e ▸ ha), fun e => h (e ▸ hb)⟩
  refine step x y hxy ?_
  obtain ⟨r⟩ := hr
  have : ∀ {a b : U} (r : H.Walk a b), a ∈ c.support → b ∈ c.support := by
    intro a b r
    induction r with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (c.snd_mem_support_of_mem_edges (step _ _ h ha))
  exact this r c.start_mem_support

/-- Two cycles in one component give a branching core. -/
theorem exists_core {G : SimpleGraph U} (hG : ¬ AtMostOneCycle G) :
    ∃ H ≤ G, ∃ w, BranchingCore H w := by
  classical
  unfold AtMostOneCycle at hG
  push Not at hG
  obtain ⟨u, w, p, q, hp, hq, hr, e, he⟩ := hG
  obtain ⟨r, hrp⟩ := hr.exists_isPath
  let H : SimpleGraph U := (p.toSubgraph ⊔ r.toSubgraph ⊔ q.toSubgraph).spanningCoe
  have hH : ∀ x y, H.Adj x y ↔ (s(x, y) ∈ p.edges ∨ s(x, y) ∈ r.edges) ∨ s(x, y) ∈ q.edges := by
    intro x y
    simp [H, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
  have tp : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e; induction e with | _ x y => exact fun h => (hH x y).2 (.inl (.inl h))
  have tr : ∀ e ∈ r.edges, e ∈ H.edgeSet := by
    intro e; induction e with | _ x y => exact fun h => (hH x y).2 (.inl (.inr h))
  have tq : ∀ e ∈ q.edges, e ∈ H.edgeSet := by
    intro e; induction e with | _ x y => exact fun h => (hH x y).2 (.inr h)
  have hp' := hp.transfer tp
  have hq' := hq.transfer tq
  have huw : H.Reachable u w := ⟨r.transfer H tr⟩
  have rp : ∀ x ∈ p.support, H.Reachable u x := fun x hx =>
    ⟨(p.takeUntil x hx).transfer H fun e he => tp e (p.edges_takeUntil_subset_edges hx he)⟩
  have rr : ∀ x ∈ r.support, H.Reachable u x := fun x hx =>
    ⟨(r.takeUntil x hx).transfer H fun e he => tr e (r.edges_takeUntil_subset_edges hx he)⟩
  have rq : ∀ x ∈ q.support, H.Reachable u x := fun x hx =>
    huw.trans ⟨(q.takeUntil x hx).transfer H fun e he => tq e (q.edges_takeUntil_subset_edges hx he)⟩
  have hsup : ∀ x y, H.Adj x y → (x ∈ p.support ∨ x ∈ r.support) ∨ x ∈ q.support := by
    intro x y h
    exact ((hH x y).1 h).imp (Or.imp p.fst_mem_support_of_mem_edges
      r.fst_mem_support_of_mem_edges) q.fst_mem_support_of_mem_edges
  have hreach : ∀ x y, H.Adj x y → H.Reachable u x := fun x y h =>
    (hsup x y h).elim (Or.rec (rp x) (rr x)) (rq x)
  have pick : ∀ x, (∃ a b, a ≠ b ∧ H.Adj x a ∧ H.Adj x b) → ∀ y, ∃ z, H.Adj x z ∧ z ≠ y := by
    rintro x ⟨a, b, hab, ha, hb⟩ y
    by_cases h : a = y
    · exact ⟨b, hb, fun e => hab (h.trans e.symm)⟩
    · exact ⟨a, ha, h⟩
  have cp : ∀ x ∈ p.support, ∃ a b, a ≠ b ∧ H.Adj x a ∧ H.Adj x b := fun x hx => by
    obtain ⟨a, b, h, ha, hb⟩ := cycle_two_neighbors hp hx
    exact ⟨a, b, h, tp _ ha, tp _ hb⟩
  have cq : ∀ x ∈ q.support, ∃ a b, a ≠ b ∧ H.Adj x a ∧ H.Adj x b := fun x hx => by
    obtain ⟨a, b, h, ha, hb⟩ := cycle_two_neighbors hq hx
    exact ⟨a, b, h, tq _ ha, tq _ hb⟩
  have cr : ∀ x ∈ r.support, ∃ a b, a ≠ b ∧ H.Adj x a ∧ H.Adj x b := by
    intro x hx
    by_cases hu : x = u
    · exact cp x (hu ▸ p.start_mem_support)
    by_cases hw : x = w
    · exact cq x (hw ▸ q.start_mem_support)
    obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hx
    have h0 : i ≠ 0 := by rintro rfl; exact hu r.getVert_zero
    have h1 : i ≠ r.length := by rintro rfl; exact hw r.getVert_length
    obtain ⟨a, b, hab, h⟩ := Set.ncard_eq_two.1
      (hrp.ncard_neighborSet_toSubgraph_internal_eq_two h0 (by omega))
    refine ⟨a, b, hab, ?_, ?_⟩ <;> refine (hH _ _).2 (.inl (.inr ?_)) <;>
      rw [← SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges] <;>
      rw [← SimpleGraph.Subgraph.mem_neighborSet, h] <;> simp
  have hb : ∃ z, Branches H z := by
    by_contra hno
    push Not at hno
    have key : e ∈ p.edges ↔ e ∈ q.edges := by
      constructor
      · intro h
        induction e with | _ x y =>
        have := edge_mem_cycle hno hq' (tp _ h) (huw.symm.trans (hreach x y (tp _ h)))
        simpa using this
      · intro h
        induction e with | _ x y =>
        have := edge_mem_cycle hno hp' (tq _ h) (hreach x y (tq _ h))
        simpa using this
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (key.1 h1)
    · exact h1 (key.2 h2)
  obtain ⟨z, hz⟩ := hb
  refine ⟨H, SimpleGraph.Subgraph.spanningCoe_le _, z, ?_, hz, ?_⟩
  · intro x y h
    exact pick x ((hsup x y h).elim (Or.rec (cp x) (cr x)) (cq x)) y
  · intro x y h
    obtain ⟨a, _, _, ha, _⟩ := hz
    exact (hreach x y h).symm.trans (hreach z a ha)

/-! ## Counting nonbacktracking walks in a core -/

section count
variable [Fintype U]
open Classical in
/-- Number of nonbacktracking walks with `n` further edges that end with the
directed edge from `x` to `y`. -/
noncomputable def walks (H : SimpleGraph U) : ℕ → U → U → ℕ
  | 0, _, _ => 1
  | n + 1, x, y => ∑ z with H.Adj z x ∧ z ≠ y, walks H n z x

theorem walks_mono {H : SimpleGraph U} {w : U} (hH : BranchingCore H w) (n : ℕ) :
    ∀ x y, H.Adj x y → walks H n x y ≤ walks H (n + 1) x y := by
  classical
  induction n with
  | zero =>
    intro x y h
    obtain ⟨z, hz, hzy⟩ := hH.cont x y h
    simp only [walks, sum_const, smul_eq_mul, mul_one]
    exact card_pos.2 ⟨z, by simp [hz.symm, hzy]⟩
  | succ n ih =>
    intro x y _
    refine sum_le_sum fun z hz => ih z x ?_
    exact (by simpa using hz : H.Adj z x ∧ z ≠ y).1

theorem walks_two {H : SimpleGraph U} {w : U} (hH : BranchingCore H w) {x y : U}
    (hxy : H.Adj x y) : ∃ n, 2 ≤ walks H n x y := by
  classical
  by_contra hno
  let D : Set (U × U) := {d | H.Adj d.1 d.2 ∧ ∀ n, walks H n d.1 d.2 ≤ 1}
  have h0 : (x, y) ∈ D := ⟨hxy, fun n => by
    by_contra h; exact hno ⟨n, Nat.lt_of_not_le h⟩⟩
  have hpred : ∀ a b z, (a, b) ∈ D → H.Adj z a → z ≠ b → (z, a) ∈ D := by
    refine fun a b z hd hz hzb => ⟨hz, fun n => le_trans ?_ (hd.2 (n + 1))⟩
    exact single_le_sum (f := fun z => walks H n z a) (fun _ _ => Nat.zero_le _)
      (by simp [hz, hzb])
  have huniq : ∀ a b z z', (a, b) ∈ D → H.Adj z a → z ≠ b → H.Adj z' a → z' ≠ b → z = z' := by
    intro a b z z' hd hz hzb hz' hzb'
    have := hd.2 1
    simp only [walks, sum_const, smul_eq_mul, mul_one] at this
    exact card_le_one.1 this z (by simp [hz, hzb]) z' (by simp [hz', hzb'])
  choose! g hg using hH.cont
  let F : D → D := fun d => ⟨(g d.1.1 d.1.2, d.1.1),
    hpred _ d.1.2 _ d.2 (hg _ _ d.2.1).1.symm (hg _ _ d.2.1).2⟩
  have hF : Function.Injective F := by
    rintro ⟨⟨a, b⟩, hd⟩ ⟨⟨a', b'⟩, hd'⟩ h
    simp only [F, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    by_contra hne
    have hbb : b' ≠ b := fun e => hne (by subst e; rfl)
    have e := huniq a b b' (g a b) hd hd'.1.symm hbb (hg _ _ hd.1).1.symm (hg _ _ hd.1).2
    exact (hg _ _ hd'.1).2 (h1.symm.trans e.symm)
  have hsurj := Finite.surjective_of_injective hF
  have hclosed : ∀ {a c : U} (r : H.Walk a c), (∃ b, (a, b) ∈ D) → ∃ b, (c, b) ∈ D := by
    intro a c r
    induction r with
    | nil => exact id
    | @cons a z c h _ ih =>
      rintro ⟨b, hb⟩
      refine ih ?_
      by_cases hz : z = b
      · obtain ⟨⟨⟨c', d'⟩, hcd⟩, he⟩ := hsurj ⟨(a, b), hb⟩
        simp only [F, Subtype.mk.injEq, Prod.mk.injEq] at he
        exact ⟨d', by rw [hz, ← he.2]; exact hcd⟩
      · exact ⟨a, hpred a b z hb h.symm hz⟩
  obtain ⟨r⟩ := hH.conn x y hxy
  obtain ⟨t, ht⟩ := hclosed r ⟨y, h0⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hH.branch
  by_cases h1 : a = t
  · exact hbc (huniq w t b c ht hb.symm (h1 ▸ hab.symm) hc.symm (h1 ▸ hac.symm))
  by_cases h2 : b = t
  · exact hac (huniq w t a c ht ha.symm h1 hc.symm (h2 ▸ hbc.symm))
  · exact hab (huniq w t a b ht ha.symm h1 hb.symm h2)

open Classical in
/-- **Growing weights on a branching core.** The weight of a directed edge is
smaller than the total weight of the edges that feed it. -/
theorem exists_weight {H : SimpleGraph U} {w : U} (hH : BranchingCore H w) :
    ∃ l : U → U → ℕ, ∀ x y, H.Adj x y →
      1 ≤ l x y ∧ l x y + 1 ≤ ∑ z with H.Adj z x ∧ z ≠ y, l z x := by
  have h2 : ∀ d : U × U, ∃ n, H.Adj d.1 d.2 → 2 ≤ walks H n d.1 d.2 := fun d => by
    by_cases h : H.Adj d.1 d.2
    · exact (walks_two hH h).imp fun _ hn _ => hn
    · exact ⟨0, fun h' => absurd h' h⟩
  choose n hn using h2
  let K := univ.sup n
  have mono : ∀ x y, H.Adj x y → Monotone fun k => walks H k x y := fun x y h =>
    monotone_nat_of_le_succ fun k => walks_mono hH k x y h
  have hK : ∀ x y, H.Adj x y → 2 ≤ walks H K x y := fun x y h =>
    (hn (x, y) h).trans (mono x y h (le_sup (f := n) (mem_univ (x, y))))
  refine ⟨fun x y => ∑ k ∈ range K, walks H k x y, fun x y h => ?_⟩
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · have := hK x y h
      rw [h0] at this
      simp [walks] at this
    · exact h0
  constructor
  · have := single_le_sum (f := fun k => walks H k x y) (fun _ _ => Nat.zero_le _)
      (mem_range.2 hK0)
    simpa [walks] using this
  · rw [sum_comm]
    change _ ≤ ∑ k ∈ range K, walks H (k + 1) x y
    have e1 := sum_range_succ (fun k => walks H k x y) K
    have e2 := sum_range_succ' (fun k => walks H k x y) K
    have := hK x y h
    have h1 : walks H 0 x y = 1 := rfl
    simp only at e1 e2 ⊢
    omega

/-! ## A core forces two cycles -/

/-- A finite graph with at most one cycle in each component has no branching
core. -/
theorem AtMostOneCycle.no_core {G H : SimpleGraph U} (hG : AtMostOneCycle G) (hle : H ≤ G)
    {w : U} (hH : BranchingCore H w) : False := by
  classical
  let W := {x // ∃ y, H.Adj x y}
  let K : SimpleGraph W := H.comap Subtype.val
  have hmap : ∀ {u : W} (c : K.Walk u u), c.IsCycle →
      ∃ c' : H.Walk u.1 u.1, c'.IsCycle ∧ c'.edges = c.edges.map (Sym2.map Subtype.val) := by
    intro u c hc
    let φ : K →g H := ⟨Subtype.val, fun h => h⟩
    exact ⟨c.map φ, hc.map Subtype.val_injective, SimpleGraph.Walk.edges_map φ c⟩
  have hdeg : ∀ x : W, K.degree x = H.degree x.1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro y hy; simpa [K] using hy
    · intro y hy
      have hy : H.Adj x.1 y := by simpa using hy
      exact ⟨⟨y, x.1, hy.symm⟩, by simpa [K] using hy, rfl⟩
  have hd2 : ∀ x : W, 2 ≤ K.degree x := by
    rintro ⟨x, y, hy⟩
    rw [hdeg]
    obtain ⟨z, hz, hzy⟩ := hH.cont x y hy
    have : ({y, z} : Finset U) ⊆ H.neighborFinset x := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> simpa
    simpa [card_pair hzy.symm] using card_le_card this
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hH.branch
  let w' : W := ⟨w, a, ha⟩
  have hd3 : 3 ≤ K.degree w' := by
    rw [hdeg]
    have : ({a, b, c} : Finset U) ⊆ H.neighborFinset w := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simpa
    have h3 := card_le_card this
    rwa [card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h3
  have hsum : 2 * Fintype.card W + 1 ≤ 2 * K.edgeFinset.card := by
    rw [← K.sum_degrees_eq_twice_card_edges]
    have : ∑ _x : W, 2 < ∑ x, K.degree x :=
      sum_lt_sum (fun x _ => hd2 x) ⟨w', mem_univ _, by omega⟩
    simp only [sum_const, card_univ, smul_eq_mul] at this
    omega
  have : Nonempty W := ⟨w'⟩
  have hncard : K.edgeSet.ncard = K.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [← hncard] at hsum
  by_cases hac : K.IsAcyclic
  · have := hac.ncard_edgeSet_add_one_le_card
    rw [Nat.card_eq_fintype_card] at this
    omega
  · unfold SimpleGraph.IsAcyclic at hac
    push Not at hac
    obtain ⟨u, p, hp⟩ := hac
    obtain ⟨e, he⟩ : ∃ e, e ∈ p.edges := by
      cases p with
      | nil => exact absurd hp (by simp)
      | cons h p => exact ⟨_, List.mem_cons_self⟩
    have hforest : (K.deleteEdges {e}).IsAcyclic := by
      intro v q hq
      have hq' := hq.mapLe (K.deleteEdges_le {e})
      obtain ⟨P, hP, hPe⟩ := hmap p hp
      obtain ⟨Q, hQ, hQe⟩ := hmap _ hq'
      have hr : H.Reachable u.1 v.1 := by
        obtain ⟨y, hy⟩ := u.2
        obtain ⟨z, hz⟩ := v.2
        exact (hH.conn _ y hy).trans (hH.conn _ z hz).symm
      have := (hG (P.mapLe hle) (Q.mapLe hle) (hP.mapLe hle) (hQ.mapLe hle)
        (hr.mono hle) (Sym2.map Subtype.val e)).1
        (by simpa [hPe] using ⟨e, he, rfl⟩)
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges, hQe, List.mem_map] at this
      obtain ⟨e', he', hee⟩ := this
      obtain rfl := Sym2.map.injective Subtype.val_injective hee
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he'
      have := q.edges_subset_edgeSet he'
      simp at this
    have h1 := hforest.ncard_edgeSet_add_one_le_card
    have h2 : K.edgeSet.ncard ≤ (K.deleteEdges {e}).edgeSet.ncard + 1 := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      have := Set.ncard_le_ncard_sdiff_add_ncard K.edgeSet {e}
      rwa [Set.ncard_singleton] at this
    rw [Nat.card_eq_fintype_card] at h1
    omega

/-! ## Ranks of directed edges -/

/-- One nonbacktracking step between directed edges. -/
def Step (G : SimpleGraph U) (d e : U × U) : Prop :=
  G.Adj d.1 d.2 ∧ G.Adj e.1 e.2 ∧ d.2 = e.1 ∧ d.1 ≠ e.2

open Relation in
omit [Fintype U] in
/-- If `d` can be followed back to two of its own predecessors, there is a
branching core. -/
theorem core_of_two_returns {G : SimpleGraph U} {x y z₁ z₂ : U} (hne : z₁ ≠ z₂)
    (h₁ : Step G (z₁, x) (x, y)) (h₂ : Step G (z₂, x) (x, y))
    (r₁ : ReflTransGen (Step G) (x, y) (z₁, x)) (r₂ : ReflTransGen (Step G) (x, y) (z₂, x)) :
    ∃ H ≤ G, ∃ w, BranchingCore H w := by
  let S : Set (U × U) := {e | ReflTransGen (Step G) (x, y) e ∧ ReflTransGen (Step G) e (x, y)}
  have hx : (x, y) ∈ S := ⟨.refl, .refl⟩
  have hz₁ : (z₁, x) ∈ S := ⟨r₁, .single h₁⟩
  have hz₂ : (z₂, x) ∈ S := ⟨r₂, .single h₂⟩
  have hadj : ∀ e ∈ S, G.Adj e.1 e.2 := by
    rintro e ⟨-, he⟩
    rcases he.cases_head with rfl | ⟨t, ht, -⟩
    · exact h₁.2.1
    · exact ht.1
  let H : SimpleGraph U :=
    { Adj := fun a b => (a, b) ∈ S ∨ (b, a) ∈ S
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => (hadj (a, a) (h.elim id id)).ne rfl⟩ }
  have hpred : ∀ e ∈ S, ∃ t ∈ S, Step G t e := by
    rintro e ⟨h, h'⟩
    rcases h.cases_tail with he | ⟨t, ht, hte⟩
    · exact ⟨_, hz₁, he ▸ h₁⟩
    · exact ⟨t, ⟨ht, .head hte h'⟩, hte⟩
  have hsucc : ∀ e ∈ S, ∃ t ∈ S, Step G e t := by
    rintro e ⟨h, h'⟩
    rcases h'.cases_head with he | ⟨t, ht, hte⟩
    · rcases r₁.cases_head with h1 | ⟨t, ht, htz⟩
      · exact ⟨_, hx, by rw [he, h1]; simpa only [h1] using h₁⟩
      · exact ⟨t, ⟨.single ht, htz.trans (.single h₁)⟩, he ▸ ht⟩
    · exact ⟨t, ⟨h.trans (.single ht), hte⟩, ht⟩
  have hconn : ∀ e, ReflTransGen (Step G) (x, y) e → e ∈ S →
      H.Reachable x e.1 ∧ H.Reachable x e.2 := by
    intro e he
    induction he with
    | refl => exact fun _ => ⟨.rfl, SimpleGraph.Adj.reachable (Or.inl hx)⟩
    | @tail t e ht hte ih =>
      intro hS
      have h1 := (ih ⟨ht, .head hte hS.2⟩).2
      rw [hte.2.2.1] at h1
      exact ⟨h1, h1.trans (SimpleGraph.Adj.reachable (Or.inl hS))⟩
  refine ⟨H, ?_, x, ?_, ?_, ?_⟩
  · rintro a b (h | h)
    · exact hadj _ h
    · exact (hadj _ h).symm
  · rintro a b (h | h)
    · obtain ⟨⟨t, a'⟩, ht, hs⟩ := hpred _ h
      obtain rfl : a' = a := hs.2.2.1
      exact ⟨t, Or.inr ht, hs.2.2.2⟩
    · obtain ⟨⟨a', t⟩, ht, hs⟩ := hsucc _ h
      obtain rfl : a = a' := hs.2.2.1
      exact ⟨t, Or.inl ht, hs.2.2.2.symm⟩
  · exact ⟨y, z₁, z₂, Or.inl hx, Or.inr hz₁, Or.inr hz₂, h₁.2.2.2.symm, h₂.2.2.2.symm, hne⟩
  · rintro a b (h | h)
    · exact (hconn _ h.1 h).1.symm
    · exact (hconn _ h.1 h).2.symm

open Relation in
/-- **Ranks.** With at most one cycle in each component, directed edges have ranks
that do not decrease along nonbacktracking steps and strictly increase from all
but at most one predecessor. -/
theorem AtMostOneCycle.exists_rank {G : SimpleGraph U} (hG : AtMostOneCycle G) :
    ∃ r : U → U → ℕ, (∀ x y z, G.Adj z x → G.Adj x y → z ≠ y → r z x ≤ r x y) ∧
      ∀ x y z₁ z₂, G.Adj x y → G.Adj z₁ x → G.Adj z₂ x → z₁ ≠ y → z₂ ≠ y → z₁ ≠ z₂ →
        r z₁ x < r x y ∨ r z₂ x < r x y := by
  classical
  let A : U × U → Finset (U × U) := fun e => univ.filter fun d => ReflTransGen (Step G) d e
  have hsub : ∀ {d e}, Step G d e → A d ⊆ A e := fun h t ht => by
    simp only [A, mem_filter, mem_univ, true_and] at ht ⊢
    exact ht.tail h
  have hlt : ∀ {d e}, Step G d e → ¬ ReflTransGen (Step G) e d → (A d).card < (A e).card := by
    intro d e h hn
    refine card_lt_card ((ssubset_iff_of_subset (hsub h)).2 ⟨e, ?_, ?_⟩)
    · simp [A, ReflTransGen.refl]
    · simpa [A] using hn
  refine ⟨fun x y => (A (x, y)).card, fun x y z hz hy hzy =>
    card_le_card (hsub ⟨hz, hy, rfl, hzy⟩), ?_⟩
  intro x y z₁ z₂ hy h1 h2 hy1 hy2 hne
  by_contra hcon
  push Not at hcon
  have s1 : Step G (z₁, x) (x, y) := ⟨h1, hy, rfl, hy1⟩
  have s2 : Step G (z₂, x) (x, y) := ⟨h2, hy, rfl, hy2⟩
  have r1 : ReflTransGen (Step G) (x, y) (z₁, x) := by
    by_contra h; exact absurd (hlt s1 h) (not_lt.2 hcon.1)
  have r2 : ReflTransGen (Step G) (x, y) (z₂, x) := by
    by_contra h; exact absurd (hlt s2 h) (not_lt.2 hcon.2)
  obtain ⟨H, hle, w, hH⟩ := core_of_two_returns hne s1 s2 r1 r2
  exact hG.no_core hle hH

end count

end SKEFTHawking.BeliefPropagation.PositiveCycle
