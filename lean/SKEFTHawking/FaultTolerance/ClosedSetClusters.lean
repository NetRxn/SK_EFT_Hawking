/-
Connected closed edge sets of a finite graph: their number, and the probability that
a random closed set has a large cluster.

The graph is given by its incidence matrix `H` over `ZMod 2` and the two distinct ends
of every edge (`HasEnds`); parallel edges are allowed. A set of edges is closed
(`Undetected H`) when every vertex has even degree in it, and connected when it has no
cut (`NoCut (qubitGraph H)`).

* `exists_closed_trail`: a connected closed set is the edge set of a closed trail that
  starts with any given edge in any given direction (Euler).
* `card_closed_noCut_le`: if all degrees are at most `k + 1`, at most `k ^ (m - 1)`
  connected closed sets of `m` edges contain a given edge.
* `sum_exists_cluster_le`: if a random edge set contains each connected closed set `T`
  with probability at most `x ^ |T|` and `k x < 1`, it contains one with at least `ℓ`
  edges with probability at most `(n / ℓ) · x (k x)^(ℓ - 1) / (1 - k x)`.
* `sum_closed_cluster_le`: this holds for the weight `x ^ |F|` on all closed sets `F`.

`card_minUndetected_le` has the same bound for minimal closed sets and needs no graph.
It does not control clusters: a large cluster may be a union of small minimal closed
sets that meet in vertices (`bowTie_cluster`).

The counting by trails is the standard one in the Peierls argument and in Dennis, Kitaev,
Landahl and Preskill, J. Math. Phys. 43, 4452 (2002). Nothing here is claimed as new.
-/

import SKEFTHawking.FaultTolerance.MinimalUndetectedSets

namespace SKEFTHawking.FaultTolerance

open Finset Matrix

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ρ]

/-- `H` is the incidence matrix of a graph in which the edge `e` has the two distinct
ends `a e` and `b e`. -/
structure HasEnds (H : Matrix ρ ι (ZMod 2)) (a b : ι → ρ) : Prop where
  /-- The ends are distinct. -/
  ne : ∀ e, a e ≠ b e
  /-- The column of an edge is the indicator of its ends. -/
  apply_eq : ∀ r e, H r e = (if r = a e then 1 else 0) + if r = b e then 1 else 0

/-- The edge `e` joins `u` and `v`. -/
def Joins (a b : ι → ρ) (e : ι) (u v : ρ) : Prop :=
  (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u)

/-- `l` is the list of edges of a walk from the first to the second vertex. -/
inductive IsWalk (a b : ι → ρ) : ρ → List ι → ρ → Prop
  /-- The walk without edges. -/
  | nil (u : ρ) : IsWalk a b u [] u
  /-- A step along `e` followed by a walk. -/
  | cons {u v w : ρ} {e : ι} {l : List ι} (h : Joins a b e u v) (hl : IsWalk a b v l w) :
      IsWalk a b u (e :: l) w

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
/-- Two walks that fit together form one walk. -/
theorem IsWalk.append {a b : ι → ρ} {u v w : ρ} {l₁ l₂ : List ι} (h₁ : IsWalk a b u l₁ v)
    (h₂ : IsWalk a b v l₂ w) : IsWalk a b u (l₁ ++ l₂) w := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h (ih h₂)

variable {H : Matrix ρ ι (ZMod 2)} {a b : ι → ρ}

omit [Fintype ι] [DecidableEq ι] in
/-- The column of an edge that joins `u` and `v`. -/
theorem HasEnds.of_joins (hH : HasEnds H a b) {e : ι} {u v : ρ} (h : Joins a b e u v) (r : ρ) :
    H r e = (if r = u then 1 else 0) + if r = v then 1 else 0 := by
  rw [hH.apply_eq]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · rfl
  · rw [add_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- An edge meets exactly its two ends. -/
theorem HasEnds.apply_ne_zero_iff (hH : HasEnds H a b) {e : ι} {u v : ρ}
    (h : Joins a b e u v) {r : ρ} : H r e ≠ 0 ↔ r = u ∨ r = v := by
  have huv : u ≠ v := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    exacts [hH.ne e, (hH.ne e).symm]
  rw [hH.of_joins h]
  by_cases h1 : r = u <;> by_cases h2 : r = v <;> simp_all

omit [Fintype ι] [DecidableEq ι] in
/-- An edge at `u` joins `u` to some vertex. -/
theorem HasEnds.exists_joins (hH : HasEnds H a b) {e : ι} {u : ρ} (h : H u e ≠ 0) :
    ∃ v, Joins a b e u v := by
  obtain rfl | rfl := (hH.apply_ne_zero_iff (Or.inl ⟨rfl, rfl⟩ : Joins a b e (a e) (b e))).1 h
  exacts [⟨b e, .inl ⟨rfl, rfl⟩⟩, ⟨a e, .inr ⟨rfl, rfl⟩⟩]

omit [Fintype ι] in
/-- The boundary of a walk without repeated edges consists of its two ends. -/
theorem IsWalk.sum_toFinset (hH : HasEnds H a b) {u v : ρ} {l : List ι} (h : IsWalk a b u l v)
    (hl : l.Nodup) (r : ρ) :
    ∑ e ∈ l.toFinset, H r e = (if r = u then 1 else 0) + if r = v then 1 else 0 := by
  rw [List.sum_toFinset _ hl]
  clear hl
  induction h with
  | nil => exact (CharTwo.add_self_eq_zero _).symm
  | @cons u v w e l h _ ih =>
    rw [List.map_cons, List.sum_cons, ih, hH.of_joins h]
    have h2 := CharTwo.add_self_eq_zero (if r = v then (1 : ZMod 2) else 0)
    linear_combination h2

omit [Fintype ι] in
/-- An edge set with boundary `{u, v}` contains a walk from `u` to `v` without repeated
edges; for `u = v` the walk may be empty. -/
theorem exists_walk_of_boundary (hH : HasEnds H a b) (K : Finset ι) :
    ∀ u v : ρ, (∀ r, ∑ e ∈ K, H r e = (if r = u then 1 else 0) + if r = v then 1 else 0) →
      ∃ l : List ι, l.Nodup ∧ l.toFinset ⊆ K ∧ IsWalk a b u l v := by
  induction K using Finset.strongInduction with
  | H K ih =>
    intro u v hK
    by_cases huv : u = v
    · exact ⟨[], List.nodup_nil, by simp, huv ▸ .nil u⟩
    obtain ⟨e, heK, he⟩ : ∃ e ∈ K, H u e ≠ 0 := by
      refine exists_ne_zero_of_sum_ne_zero ?_
      rw [hK u]; simp [huv]
    obtain ⟨w, hw⟩ := hH.exists_joins he
    obtain ⟨l, hl, hlK, hwalk⟩ := ih (K.erase e) (erase_ssubset heK) w v fun r => by
      have h1 := hK r
      rw [← add_sum_erase _ _ heK, hH.of_joins hw] at h1
      have h2 := CharTwo.add_self_eq_zero (if r = w then (1 : ZMod 2) else 0)
      linear_combination h1 - h2
    have hel : e ∉ l := fun h => notMem_erase e K (hlK (List.mem_toFinset.2 h))
    refine ⟨e :: l, List.nodup_cons.2 ⟨hel, hl⟩, ?_, .cons hw hwalk⟩
    rw [List.toFinset_cons]
    exact insert_subset heK (hlK.trans (erase_subset _ _))

omit [Fintype ι] [DecidableEq ι] in
/-- A walk can be cut at every vertex it visits. -/
theorem IsWalk.exists_split (hH : HasEnds H a b) {u v : ρ} {l : List ι} (h : IsWalk a b u l v)
    {r : ρ} (hr : r = u ∨ ∃ e ∈ l, H r e ≠ 0) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ IsWalk a b u l₁ r ∧ IsWalk a b r l₂ v := by
  induction h with
  | nil u =>
    obtain rfl | ⟨e, he, -⟩ := hr
    · exact ⟨[], [], rfl, .nil _, .nil _⟩
    · simp at he
  | @cons u v w e l h hl ih =>
    by_cases hu : r = u
    · subst hu
      exact ⟨[], e :: l, rfl, .nil _, .cons h hl⟩
    obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := ih (by
      obtain rfl | ⟨f, hf, hrf⟩ := hr
      · exact absurd rfl hu
      obtain rfl | hf := List.mem_cons.1 hf
      · exact .inl (((hH.apply_ne_zero_iff h).1 hrf).resolve_left hu)
      · exact .inr ⟨f, hf, hrf⟩)
    exact ⟨e :: l₁, l₂, rfl, .cons h h₁, h₂⟩

/-- **Closed trails.** Let `K` be a connected closed set and `e₀ ∈ K` an edge from `s`
to `t`. The other edges of `K`, each used once, form a walk from `t` back to `s`. -/
theorem exists_closed_trail (hH : HasEnds H a b) {K : Finset ι} (hK : Undetected H K)
    (hcut : NoCut (qubitGraph H) K) {e₀ : ι} (he₀ : e₀ ∈ K) {s t : ρ} (hst : Joins a b e₀ s t) :
    ∃ l : List ι, l.Nodup ∧ l.toFinset = K.erase e₀ ∧ IsWalk a b t l s := by
  have hK' := undetected_iff_sum.1 hK
  by_contra hcon
  push Not at hcon
  -- otherwise there are arbitrarily long walks inside `K`
  have key : ∀ n : ℕ, ∃ l : List ι, l.Nodup ∧ l.toFinset ⊆ K.erase e₀ ∧ IsWalk a b t l s ∧
      n ≤ l.length := by
    intro n
    induction n with
    | zero =>
      obtain ⟨l, h1, h2, h3⟩ := exists_walk_of_boundary hH (K.erase e₀) t s fun r => by
        have h1 := hK' r
        rw [← add_sum_erase _ _ he₀, hH.of_joins hst] at h1
        have h2 := CharTwo.add_self_eq_zero (if r = s then (1 : ZMod 2) else 0)
        have h3 := CharTwo.add_self_eq_zero (if r = t then (1 : ZMod 2) else 0)
        linear_combination h1 - h2 - h3
      exact ⟨l, h1, h2, h3, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨l, hl, hlK, hwalk, hn⟩ := ih
      have he₀l : e₀ ∉ l.toFinset := fun h => notMem_erase e₀ K (hlK h)
      set T := insert e₀ l.toFinset with hT
      have hTK : T ⊆ K := insert_subset he₀ (hlK.trans (erase_subset _ _))
      have hTne : T ≠ K := fun h => hcon l hl (by rw [← h, hT, erase_insert he₀l]) hwalk
      obtain ⟨c, hc, d, hd, -, r, hrc, hrd⟩ := hcut T hTK (insert_nonempty _ _) hTne
      -- the walk visits `r`
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ : ∃ l₁ l₂, l = l₁ ++ l₂ ∧ IsWalk a b t l₁ r ∧
          IsWalk a b r l₂ s := by
        obtain rfl | hc := mem_insert.1 hc
        · obtain rfl | rfl := (hH.apply_ne_zero_iff hst).1 hrc
          · exact ⟨l, [], by simp, hwalk, .nil _⟩
          · exact ⟨[], l, rfl, .nil _, hwalk⟩
        · exact hwalk.exists_split hH (.inr ⟨c, List.mem_toFinset.1 hc, hrc⟩)
      -- a detour through the rest of `K`
      obtain ⟨w, hw⟩ := hH.exists_joins hrd
      have hclosed : ∀ q, ∑ e ∈ K \ T, H q e = 0 := fun q => by
        have h1 := sum_sdiff (f := fun e => H q e) hTK
        have h2 : ∑ e ∈ T, H q e = 0 := by
          rw [hT, sum_insert he₀l, hwalk.sum_toFinset hH hl, hH.of_joins hst]
          have h2 := CharTwo.add_self_eq_zero (if q = s then (1 : ZMod 2) else 0)
          have h3 := CharTwo.add_self_eq_zero (if q = t then (1 : ZMod 2) else 0)
          linear_combination h2 + h3
        rw [h2, add_zero, hK' q] at h1
        exact h1
      obtain ⟨l₃, h3, h3K, h3w⟩ := exists_walk_of_boundary hH ((K \ T).erase d) w r fun q => by
        have h1 := hclosed q
        rw [← add_sum_erase _ _ hd, hH.of_joins hw] at h1
        have h2 := CharTwo.add_self_eq_zero (if q = r then (1 : ZMod 2) else 0)
        have h3 := CharTwo.add_self_eq_zero (if q = w then (1 : ZMod 2) else 0)
        linear_combination h1 - h2 - h3
      have hnew : ∀ e ∈ d :: l₃, e ∈ K \ T := fun e he => by
        obtain rfl | he := List.mem_cons.1 he
        · exact hd
        · exact erase_subset _ _ (h3K (List.mem_toFinset.2 he))
      have hdl : d ∉ l₃ := fun h => notMem_erase d _ (h3K (List.mem_toFinset.2 h))
      have hperm : (l₁ ++ ((d :: l₃) ++ l₂)).Perm ((d :: l₃) ++ (l₁ ++ l₂)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right l₂
      refine ⟨l₁ ++ ((d :: l₃) ++ l₂), ?_, ?_, h₁.append ((IsWalk.cons hw h3w).append h₂), ?_⟩
      · rw [hperm.nodup_iff, List.nodup_append]
        refine ⟨List.nodup_cons.2 ⟨hdl, h3⟩, hl, fun e he f hf hef => ?_⟩
        subst hef
        exact (mem_sdiff.1 (hnew e he)).2 (mem_insert_of_mem (List.mem_toFinset.2 hf))
      · intro e he
        rw [List.mem_toFinset, hperm.mem_iff, List.mem_append] at he
        obtain he | he := he
        · obtain ⟨h1, h2⟩ := mem_sdiff.1 (hnew e he)
          exact mem_erase.2 ⟨fun h => h2 (h ▸ mem_insert_self _ _), h1⟩
        · exact hlK (List.mem_toFinset.2 he)
      · rw [hperm.length_eq, List.length_append, List.length_cons]; omega
  obtain ⟨l, hl, hlK, -, hn⟩ := key (K.card + 1)
  have h1 := card_le_card (hlK.trans (erase_subset _ _))
  rw [List.toFinset_card_of_nodup hl] at h1
  omega

/-! ### The count -/

/-- Walks of length `n` from `u` that avoid `S` and arrive at `u` through an edge of `S`
have at most `k ^ n` edge sets. -/
private theorem card_walks_le (hH : HasEnds H a b) {k : ℕ}
    (hdeg : ∀ r, (univ.filter fun e => H r e ≠ 0).card ≤ k + 1) (n : ℕ) :
    ∀ (u : ρ) (p : ι) (S : Finset ι), p ∈ S → H u p ≠ 0 → ∀ 𝒮 : Finset (Finset ι),
      (∀ K ∈ 𝒮, ∃ l v, l.length = n ∧ (∀ e ∈ l, e ∉ S) ∧ l.Nodup ∧ IsWalk a b u l v ∧
        K = S ∪ l.toFinset) → 𝒮.card ≤ k ^ n := by
  classical
  induction n with
  | zero =>
    intro u p S _ _ 𝒮 h𝒮
    have hS : ∀ K ∈ 𝒮, K = S := fun K hK => by
      obtain ⟨l, v, hl, -, -, -, rfl⟩ := h𝒮 K hK
      simp [List.length_eq_zero_iff.1 hl]
    rw [pow_zero, card_le_one]
    exact fun K hK L hL => (hS K hK).trans (hS L hL).symm
  | succ n ih =>
    intro u p S hpS hup 𝒮 h𝒮
    let N : Finset ι := (univ.filter fun e => H u e ≠ 0) \ S
    have hN : N.card ≤ k := by
      have hsub : N ⊆ (univ.filter fun e => H u e ≠ 0).erase p := fun j hj => by
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
        exact mem_erase.2 ⟨by rintro rfl; exact h2 hpS, h1⟩
      refine (card_le_card hsub).trans ?_
      rw [card_erase_of_mem (by simpa using hup)]
      have := hdeg u
      omega
    let P : ι → Finset ι → Prop := fun j K => ∃ l v w, Joins a b j u w ∧ l.length = n ∧
      (∀ e ∈ l, e ∉ insert j S) ∧ l.Nodup ∧ IsWalk a b w l v ∧ K = insert j S ∪ l.toFinset
    have hcover : 𝒮 ⊆ N.biUnion fun j => 𝒮.filter (P j) := by
      intro K hK
      obtain ⟨l, v, hl, hlS, hnd, hw, rfl⟩ := h𝒮 K hK
      cases hw with
      | nil => simp at hl
      | @cons _ w _ j l h hw =>
        obtain ⟨hj, hnd⟩ := List.nodup_cons.1 hnd
        have hjS := hlS j List.mem_cons_self
        refine mem_biUnion.2 ⟨j, mem_sdiff.2 ⟨?_, hjS⟩, mem_filter.2 ⟨hK, l, v, w, h, ?_, ?_,
          hnd, hw, ?_⟩⟩
        · simpa using (hH.apply_ne_zero_iff h).2 (.inl rfl)
        · simpa using hl
        · intro e he h'
          obtain rfl | h' := mem_insert.1 h'
          exacts [hj he, hlS e (List.mem_cons_of_mem _ he) h']
        · rw [List.toFinset_cons, union_insert, insert_union]
    calc 𝒮.card ≤ N.card * k ^ n := by
          refine (card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ fun j hj => ?_)
          obtain ⟨w, hw⟩ := hH.exists_joins (by simpa using (mem_sdiff.1 hj).1 : H u j ≠ 0)
          refine ih w j (insert j S) (mem_insert_self _ _) ((hH.apply_ne_zero_iff hw).2
            (.inr rfl)) _ fun K hK => ?_
          obtain ⟨l, v, w', hw', h1, h2, h3, h4, h5⟩ := (mem_filter.1 hK).2
          have hww : w' = w := by
            have hne : ∀ x, Joins a b j u x → x ≠ u := by
              rintro x (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              exacts [(hH.ne j).symm, hH.ne j]
            exact ((hH.apply_ne_zero_iff hw).1 ((hH.apply_ne_zero_iff hw').2
              (.inr rfl))).resolve_left (hne w' hw')
          exact ⟨l, v, h1, h2, h3, hww ▸ h4, h5⟩
      _ ≤ k * k ^ n := Nat.mul_le_mul_right _ hN
      _ = k ^ (n + 1) := (pow_succ' _ _).symm

/-- **Number of connected closed sets.** In a graph with all degrees at most `k + 1`, at
most `k ^ (m - 1)` connected closed sets of `m` edges contain the edge `i`. -/
theorem card_closed_noCut_le (hH : HasEnds H a b) {k m : ℕ}
    (hdeg : ∀ r, (univ.filter fun e => H r e ≠ 0).card ≤ k + 1) (i : ι) (𝒮 : Finset (Finset ι))
    (h𝒮 : ∀ K ∈ 𝒮, i ∈ K ∧ K.card = m ∧ Undetected H K ∧ NoCut (qubitGraph H) K) :
    𝒮.card ≤ k ^ (m - 1) := by
  have hi : Joins a b i (a i) (b i) := .inl ⟨rfl, rfl⟩
  refine card_walks_le hH hdeg (m - 1) (b i) i {i} (mem_singleton_self i)
    ((hH.apply_ne_zero_iff hi).2 (.inr rfl)) 𝒮 fun K hK => ?_
  obtain ⟨hiK, hm, hc, hcut⟩ := h𝒮 K hK
  obtain ⟨l, h1, h2, h3⟩ := exists_closed_trail hH hc hcut hiK hi
  refine ⟨l, a i, ?_, fun e he h => ?_, h1, h3, ?_⟩
  · rw [← List.toFinset_card_of_nodup h1, h2, card_erase_of_mem hiK, hm]
  · rw [mem_singleton] at h
    exact notMem_erase i K (h2 ▸ List.mem_toFinset.2 (h ▸ he))
  · rw [h2, singleton_union, insert_erase hiK]

/-! ### The probability of a large cluster -/

/-- The sum of `x ^ |T|` over the connected closed sets `T` with at least `ℓ` edges is at
most `(n / ℓ) · x (k x)^(ℓ - 1) / (1 - k x)`. -/
theorem sum_pow_card_cluster_le (hH : HasEnds H a b) {k : ℕ}
    (hdeg : ∀ r, (univ.filter fun e => H r e ≠ 0).card ≤ k + 1) {x : ℝ} (hx : 0 ≤ x)
    (hkx : k * x < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (𝒯 : Finset (Finset ι))
    (h𝒯 : ∀ T ∈ 𝒯, Undetected H T ∧ NoCut (qubitGraph H) T ∧ ℓ ≤ T.card) :
    ∑ T ∈ 𝒯, x ^ T.card ≤
      Fintype.card ι / ℓ * (x * (k * x) ^ (ℓ - 1) / (1 - k * x)) := by
  have hy : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  -- the sets through one edge
  have hedge : ∀ i : ι, ∑ T ∈ 𝒯 with i ∈ T, x ^ T.card ≤
      x * (k * x) ^ (ℓ - 1) / (1 - k * x) := fun i => by
    have hmaps : ∀ T ∈ 𝒯.filter (fun T => i ∈ T),
        T.card - 1 ∈ Ico (ℓ - 1) (Fintype.card ι) := fun T hT => by
      obtain ⟨hT, hiT⟩ := mem_filter.1 hT
      have h1 := (h𝒯 T hT).2.2
      have h2 := card_le_univ T
      rw [mem_Ico]; omega
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc _ ≤ ∑ j ∈ Ico (ℓ - 1) (Fintype.card ι), x * (k * x) ^ j := by
          refine sum_le_sum fun j _ => ?_
          have hc : ∀ T ∈ (𝒯.filter fun T => i ∈ T).filter fun T => T.card - 1 = j,
              i ∈ T ∧ T.card = j + 1 ∧ Undetected H T ∧ NoCut (qubitGraph H) T := fun T hT => by
            obtain ⟨hT, hj⟩ := mem_filter.1 hT
            obtain ⟨hT, hiT⟩ := mem_filter.1 hT
            obtain ⟨h1, h2, h3⟩ := h𝒯 T hT
            exact ⟨hiT, by omega, h1, h2⟩
          have h1 := card_closed_noCut_le hH hdeg i _ hc
          rw [Nat.add_sub_cancel] at h1
          rw [sum_congr rfl fun T hT => by rw [(hc T hT).2.1], sum_const, nsmul_eq_mul]
          calc _ ≤ ((k ^ j : ℕ) : ℝ) * x ^ (j + 1) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
            _ = _ := by push_cast; ring
      _ ≤ _ := by
          rw [← mul_sum, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hy hkx) hx
  -- every set is counted at least `ℓ` times
  have hdouble : ℓ * ∑ T ∈ 𝒯, x ^ T.card ≤ ∑ i : ι, ∑ T ∈ 𝒯 with i ∈ T, x ^ T.card := by
    simp_rw [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun T hT => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h𝒯 T hT).2.2) (by positivity)
  have hsum := hdouble.trans (sum_le_sum fun i _ => hedge i)
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  rw [div_mul_eq_mul_div, le_div_iff₀ hℓ', mul_comm]
  exact hsum

/-- **Large clusters are rare.** Let `F ω` be a random edge set with weights `p ω ≥ 0`
that contains each connected closed set `T` with probability at most `x ^ |T|`. If all
degrees are at most `k + 1` and `k x < 1`, then `F ω` contains a connected closed set of
at least `ℓ ≥ 1` edges with probability at most `(n / ℓ) · x (k x)^(ℓ - 1) / (1 - k x)`,
where `n` is the number of edges. The hypothesis for the empty set says that the total weight is at
most one. -/
theorem sum_exists_cluster_le (hH : HasEnds H a b) {k : ℕ}
    (hdeg : ∀ r, (univ.filter fun e => H r e ≠ 0).card ≤ k + 1) {x : ℝ} (hx : 0 ≤ x)
    (hkx : k * x < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {F : Ω → Finset ι} [DecidablePred fun ω => ∃ T ⊆ F ω,
      Undetected H T ∧ NoCut (qubitGraph H) T ∧ ℓ ≤ T.card]
    (hF : ∀ T, Undetected H T → NoCut (qubitGraph H) T → ∑ ω with T ⊆ F ω, p ω ≤ x ^ T.card) :
    ∑ ω with ∃ T ⊆ F ω, Undetected H T ∧ NoCut (qubitGraph H) T ∧ ℓ ≤ T.card, p ω ≤
      Fintype.card ι / ℓ * (x * (k * x) ^ (ℓ - 1) / (1 - k * x)) := by
  classical
  let 𝒯 : Finset (Finset ι) :=
    univ.filter fun T => Undetected H T ∧ NoCut (qubitGraph H) T ∧ ℓ ≤ T.card
  have h𝒯 : ∀ T ∈ 𝒯, Undetected H T ∧ NoCut (qubitGraph H) T ∧ ℓ ≤ T.card := fun T hT =>
    (mem_filter.1 hT).2
  refine le_trans ?_ (sum_pow_card_cluster_le hH hdeg hx hkx hℓ 𝒯 h𝒯)
  refine le_trans ?_ (sum_le_sum fun T hT => hF T (h𝒯 T hT).1 (h𝒯 T hT).2.1)
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have hnn : ∀ T ∈ 𝒯, 0 ≤ if T ⊆ F ω then p ω else 0 := fun T _ => by
    split_ifs; exacts [hp ω, le_rfl]
  split_ifs with h
  · obtain ⟨T, hTF, hT⟩ := h
    refine le_trans ?_ (single_le_sum hnn (mem_filter.2 ⟨mem_univ T, hT⟩))
    rw [ite_eq_left hTF]
  · exact sum_nonneg hnn

/-- **Clusters of random closed sets.** Give each closed set `F` the weight `x ^ |F|`.
If all degrees are at most `k + 1` and `k x < 1`, the closed sets that contain a
connected closed set of at least `ℓ ≥ 1` edges have at most the fraction
`(n / ℓ) · x (k x)^(ℓ - 1) / (1 - k x)` of the total weight. -/
theorem sum_closed_cluster_le (hH : HasEnds H a b) {k : ℕ}
    (hdeg : ∀ r, (univ.filter fun e => H r e ≠ 0).card ≤ k + 1) {x : ℝ} (hx : 0 ≤ x)
    (hkx : k * x < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (𝒞 : Finset (Finset ι))
    (h𝒞 : ∀ F, F ∈ 𝒞 ↔ Undetected H F) [DecidablePred fun F : Finset ι => ∃ T ⊆ F,
      Undetected H T ∧ NoCut (qubitGraph H) T ∧ ℓ ≤ T.card] :
    ∑ F ∈ 𝒞 with ∃ T ⊆ F, Undetected H T ∧ NoCut (qubitGraph H) T ∧ ℓ ≤ T.card, x ^ F.card ≤
      Fintype.card ι / ℓ * (x * (k * x) ^ (ℓ - 1) / (1 - k * x)) * ∑ F ∈ 𝒞, x ^ F.card := by
  classical
  have h0 : (∅ : Finset ι) ∈ 𝒞 := (h𝒞 ∅).2 (undetected_iff_sum.2 fun r => by simp)
  have hZ : 0 < ∑ F ∈ 𝒞, x ^ F.card :=
    lt_of_lt_of_le one_pos (le_trans (by simp) (single_le_sum (f := fun F : Finset ι => x ^ F.card)
      (fun F _ => pow_nonneg hx _) h0))
  set Z := ∑ F ∈ 𝒞, x ^ F.card with hZdef
  have h := sum_exists_cluster_le hH hdeg hx hkx hℓ
    (p := fun F : Finset ι => if F ∈ 𝒞 then x ^ F.card / Z else 0) (F := id)
    (fun F => by split_ifs; exacts [div_nonneg (pow_nonneg hx _) hZ.le, le_rfl])
    (fun T hT _ => by
      rw [← sum_filter, filter_filter, ← sum_div, div_le_iff₀ hZ, hZdef, mul_sum]
      -- removing `T` is injective and keeps the set closed
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (s := (univ.filter fun F =>
        T ⊆ id F ∧ F ∈ 𝒞).image fun F => F \ T) ?_ fun F _ _ =>
          mul_nonneg (pow_nonneg hx _) (pow_nonneg hx _))
      · rw [sum_image fun F hF G hG hFG => ?_]
        · refine sum_congr rfl fun F hF => ?_
          have hTF : T ⊆ F := (mem_filter.1 hF).2.1
          rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hTF]
        · have hTF : T ⊆ F := (mem_filter.1 hF).2.1
          have hTG : T ⊆ G := (mem_filter.1 hG).2.1
          rw [← sdiff_union_of_subset hTF, ← sdiff_union_of_subset hTG]
          exact congrArg (· ∪ T) hFG
      · intro G hG
        obtain ⟨F, hF, rfl⟩ := mem_image.1 hG
        obtain ⟨-, hTF, hF⟩ := mem_filter.1 hF
        exact (h𝒞 _).2 (((h𝒞 F).1 hF).sdiff hT hTF))
  rw [← sum_filter, filter_filter, ← sum_div, div_le_iff₀ hZ] at h
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) h
  ext F
  simp [and_comm]

/-! ### A cluster made of small minimal sets -/

/-- Two triangles `0,1,2` and `3,4,5` that share the vertex `0`. -/
def bowTie : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  !![1, 0, 1, 1, 0, 1;
     1, 1, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0;
     0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 1, 1]

/-- All six edges of `bowTie` form one connected closed set that is not minimal: it
contains the closed set of one triangle. Bounds on minimal closed sets alone do not
bound clusters. -/
theorem bowTie_cluster : HasEnds bowTie ![0, 1, 2, 0, 3, 4] ![1, 2, 0, 3, 4, 0] ∧
    Undetected bowTie univ ∧ NoCut (qubitGraph bowTie) univ ∧
    Undetected bowTie {0, 1, 2} := by
  refine ⟨⟨by decide, fun r e => by fin_cases r <;> fin_cases e <;> rfl⟩,
    undetected_iff_sum.2 (by decide), ?_, undetected_iff_sum.2 (by decide)⟩
  unfold NoCut qubitGraph
  decide

end SKEFTHawking.FaultTolerance
