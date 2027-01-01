/-
The four-dimensional toric code, its logical operators, and a decoder that fills each
cluster of violated checks separately.

A cell of the torus `(ZMod L) ^ n` is a corner `p` together with a set `S` of directions.
Binary chains of cells of all dimensions carry the boundary map `bd`. The first part holds
in every dimension `n`.

* `exists_bd_eq`: a closed chain whose crossing numbers with the dual planes vanish is a
  boundary. The proof sweeps one coordinate after the other.
* `exists_isFilling`: a closed set of fewer than `L` edges is the boundary of a set of
  faces that does not cross the dual planes at the positions the set avoids.
* `decode` fills every cluster of violated edges separately, and `residual` is the error
  that is left.
* `residual_flip`: if every cluster has fewer than `ℓ < L` edges before and after one face
  is flipped, the residual changes by a boundary of cubes only.
* `FourDToric.code`: the code with qubits on the faces of the `L⁴` torus, `Z`-type checks on
  the edges and `X`-type checks on the cubes. `code_degrees` bounds the weights and
  `hasEnds_bdMatrix` shows that edges and vertices form a graph, here of degree at most `8`
  by `card_row_bdMatrix_le`.
* `FourDToric.existsUnique_flat`: the code has `2 ^ 6` classes of logical operators of `X`
  type, one for each sum of flat tori. The dimension `64` of the stored space is
  `FourDToric.dim_stored` in `FourDToricStoredState`.
* `FourDToric.decodeZ_mem_iff`: duality exchanges the two types of errors.

The code is due to Dennis, Kitaev, Landahl and Preskill, J. Math. Phys. 43, 4452 (2002).
Nothing here is claimed as new.
-/

import SKEFTHawking.FaultTolerance.IsingTorusMemory

noncomputable section

namespace SKEFTHawking.FaultTolerance

open Finset Matrix

/-! ### Clusters that change when the edges of a four-cycle are flipped -/

section FourCycle

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ρ] {H : Matrix ρ ι (ZMod 2)}
  {a b : ι → ρ}

/-- At least two of four statements hold. -/
private def TwoOf (p q m n : Prop) : Prop :=
  (p ∧ q) ∨ (p ∧ m) ∨ (p ∧ n) ∨ (q ∧ m) ∨ (q ∧ n) ∨ (m ∧ n)

private theorem twoOf_not {p q m n : Prop} (h : ¬TwoOf p q m n) : TwoOf (¬p) (¬q) (¬m) (¬n) := by
  unfold TwoOf at *
  by_cases p <;> by_cases q <;> by_cases m <;> by_cases n <;> simp_all

/-- `C` has an edge at the vertex `v`. -/
private def Meets (H : Matrix ρ ι (ZMod 2)) (C : Finset ι) (v : ρ) : Prop := ∃ e ∈ C, H v e ≠ 0

omit [Fintype ι] in
private theorem meets_of_changed (hH : HasEnds H a b) {F F' P C : Finset ι}
    (hoff : ∀ e ∉ P, e ∈ F' ↔ e ∈ F) (hC : IsCluster H F C) (hC' : ¬IsCluster H F' C) :
    ∃ v, (∃ f ∈ P, H v f ≠ 0) ∧ Meets H C v := by
  by_contra hcon
  push Not at hcon
  have hno : ∀ v, ∀ f ∈ P, H v f ≠ 0 → ∀ e ∈ C, H v e = 0 := fun v f hf hvf e he => by
    by_contra hve
    exact hcon v ⟨f, hf, hvf⟩ ⟨e, he, hve⟩
  have hdisj : ∀ e ∈ C, e ∉ P := fun e he hep => by
    have h1 : H (a e) e ≠ 0 := (hH.apply_ne_zero_iff (.inl ⟨rfl, rfl⟩)).2 (.inl rfl)
    exact h1 (hno _ e hep h1 e he)
  refine hC' ⟨fun e he => (hoff e (hdisj e he)).2 (hC.1 he), hC.2.1, hC.2.2.1,
    fun e he f hf hadj => ?_⟩
  obtain ⟨hf, hfC⟩ := mem_sdiff.1 hf
  by_cases hfp : f ∈ P
  · obtain ⟨-, r, hre, hrf⟩ := id hadj
    exact hre (hno r f hfp hrf e he)
  · exact hC.2.2.2 e he f (mem_sdiff.2 ⟨(hoff f hfp).1 hf, hfC⟩) hadj

omit [Fintype ι] in
private theorem exists_two_vertices (hH : HasEnds H a b) {F : Finset ι} {e₁ e₂ e₃ e₄ : ι}
    {u v w z : ρ} (j₁ : Joins a b e₁ u v) (j₂ : Joins a b e₂ w z) (j₃ : Joins a b e₃ u w)
    (j₄ : Joins a b e₄ v z) (h2 : TwoOf (e₁ ∈ F) (e₂ ∈ F) (e₃ ∈ F) (e₄ ∈ F)) :
    ∃ s t, ∀ C, IsCluster H F C →
      (∃ r, (∃ f ∈ ({e₁, e₂, e₃, e₄} : Finset ι), H r f ≠ 0) ∧ Meets H C r) →
        Meets H C s ∨ Meets H C t := by
  -- an edge of `F` passes the contact on from one end to the other
  have key : ∀ {e : ι} {p q : ρ}, Joins a b e p q → e ∈ F →
      ∀ C, IsCluster H F C → (Meets H C p ↔ Meets H C q) := by
    intro e p q hj he C hC
    have hp := (hH.apply_ne_zero_iff hj (r := p)).2 (.inl rfl)
    have hq := (hH.apply_ne_zero_iff hj (r := q)).2 (.inr rfl)
    exact ⟨fun ⟨f, hf, hpf⟩ => ⟨e, hC.mem_of_row he hf hp hpf, hq⟩,
      fun ⟨f, hf, hqf⟩ => ⟨e, hC.mem_of_row he hf hq hqf, hp⟩⟩
  have hcorner : ∀ C : Finset ι,
      (∃ r, (∃ f ∈ ({e₁, e₂, e₃, e₄} : Finset ι), H r f ≠ 0) ∧ Meets H C r) →
      Meets H C u ∨ Meets H C v ∨ Meets H C w ∨ Meets H C z := by
    rintro C ⟨r, ⟨f, hf, hr⟩, ht⟩
    simp only [mem_insert, mem_singleton] at hf
    obtain rfl | rfl | rfl | rfl := hf
    · obtain rfl | rfl := (hH.apply_ne_zero_iff j₁).1 hr <;> tauto
    · obtain rfl | rfl := (hH.apply_ne_zero_iff j₂).1 hr <;> tauto
    · obtain rfl | rfl := (hH.apply_ne_zero_iff j₃).1 hr <;> tauto
    · obtain rfl | rfl := (hH.apply_ne_zero_iff j₄).1 hr <;> tauto
  obtain ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ := h2
  · refine ⟨u, w, fun C hC ht => ?_⟩
    have := key j₁ h C hC; have := key j₂ h' C hC; have := hcorner C ht; tauto
  · refine ⟨u, z, fun C hC ht => ?_⟩
    have := key j₁ h C hC; have := key j₃ h' C hC; have := hcorner C ht; tauto
  · refine ⟨u, w, fun C hC ht => ?_⟩
    have := key j₁ h C hC; have := key j₄ h' C hC; have := hcorner C ht; tauto
  · refine ⟨u, v, fun C hC ht => ?_⟩
    have := key j₂ h C hC; have := key j₃ h' C hC; have := hcorner C ht; tauto
  · refine ⟨u, w, fun C hC ht => ?_⟩
    have := key j₂ h C hC; have := key j₄ h' C hC; have := hcorner C ht; tauto
  · refine ⟨u, v, fun C hC ht => ?_⟩
    have := key j₃ h C hC; have := key j₄ h' C hC; have := hcorner C ht; tauto

/-- If `F` and `F'` agree away from a four-cycle and `F` contains two of its edges, at most
two clusters of `F` are not clusters of `F'`. -/
private theorem card_changed_clusters_le (hH : HasEnds H a b) {F F' : Finset ι}
    {e₁ e₂ e₃ e₄ : ι} {u v w z : ρ} (j₁ : Joins a b e₁ u v) (j₂ : Joins a b e₂ w z)
    (j₃ : Joins a b e₃ u w) (j₄ : Joins a b e₄ v z)
    (hoff : ∀ e ∉ ({e₁, e₂, e₃, e₄} : Finset ι), e ∈ F' ↔ e ∈ F)
    (h2 : TwoOf (e₁ ∈ F) (e₂ ∈ F) (e₃ ∈ F) (e₄ ∈ F)) :
    (clusters H F \ clusters H F').card ≤ 2 := by
  classical
  obtain ⟨s, t, hst⟩ := exists_two_vertices hH j₁ j₂ j₃ j₄ h2
  have hone : ∀ r, ((clusters H F).filter fun C => Meets H C r).card ≤ 1 :=
    fun r => card_le_one.2 fun C hC D hD => by
      obtain ⟨hC, e, he, hre⟩ := mem_filter.1 hC
      obtain ⟨hD, f, hf, hrf⟩ := mem_filter.1 hD
      have hC := mem_clusters.1 hC
      have hD := mem_clusters.1 hD
      exact hC.eq_of_mem hD he (hD.mem_of_row (hC.1 he) hf hre hrf)
  refine (card_le_card (t := ((clusters H F).filter fun C => Meets H C s) ∪
    (clusters H F).filter fun C => Meets H C t) fun C hC => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add (hone s) (hone t)))
  obtain ⟨hC, hC'⟩ := mem_sdiff.1 hC
  rw [mem_clusters] at hC'
  have h := hst C (mem_clusters.1 hC) (meets_of_changed hH hoff (mem_clusters.1 hC) hC')
  rw [mem_union, mem_filter, mem_filter]
  tauto

end FourCycle

namespace TorusCells

open Function ToricCode

/-! ### Chains on the torus -/

/-- A binary chain on the torus `(ZMod L) ^ n` with cells of all dimensions. The cell
`(p, S)` has the corner `p` and extends by one step in each direction of `S`. -/
abbrev Chain (n L : ℕ) := (Fin n → ZMod L) → Finset (Fin n) → ZMod 2

variable {n L : ℕ}

/-- The part of the boundary in the direction `i`. -/
def bdAt (i : Fin n) : Chain n L →+ Chain n L where
  toFun c p S := if i ∈ S then 0 else c p (insert i S) + c (update p i (p i - 1)) (insert i S)
  map_zero' := by funext p S; simp
  map_add' c d := by
    funext p S
    by_cases h : i ∈ S
    · simp [h]
    · simp only [h, ite_false, Pi.add_apply]; ring

/-- The boundary of a chain. -/
def bd : Chain n L →+ Chain n L := ∑ i, bdAt i

/-- The value of `bdAt` on a cell. -/
theorem bdAt_apply (i : Fin n) (c : Chain n L) (p : Fin n → ZMod L) (S : Finset (Fin n)) :
    bdAt i c p S =
      if i ∈ S then 0 else c p (insert i S) + c (update p i (p i - 1)) (insert i S) := rfl

/-- The boundary is the sum of its parts in the `n` directions. -/
theorem bd_apply (c : Chain n L) (p : Fin n → ZMod L) (S : Finset (Fin n)) :
    bd c p S = ∑ i, bdAt i c p S := by
  simp [bd, AddMonoidHom.finsetSum_apply, Finset.sum_apply]

private theorem bdAt_comm {i j : Fin n} (h : i ≠ j) (c : Chain n L) :
    bdAt i (bdAt j c) = bdAt j (bdAt i c) := by
  funext p S
  by_cases hi : i ∈ S
  · simp [bdAt_apply, hi]
  by_cases hj : j ∈ S
  · simp [bdAt_apply, hj]
  simp only [bdAt_apply, hi, hj, mem_insert, h, h.symm, or_false, ite_false, update_of_ne h,
    update_of_ne h.symm, insert_comm i j S, update_comm h]
  ring

/-- The boundary of a boundary is zero. -/
theorem bd_bd (c : Chain n L) : bd (bd c) = 0 := by
  funext p S
  have h1 : bd (bd c) p S = ∑ x : Fin n × Fin n, bdAt x.1 (bdAt x.2 c) p S := by
    rw [bd_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp [bd, AddMonoidHom.finsetSum_apply, Finset.sum_apply]
  have h0 : ∀ i : Fin n, bdAt i (bdAt i c) p S = 0 := fun i => by
    by_cases hi : i ∈ S <;> simp [bdAt_apply, hi]
  rw [h1]
  refine sum_involution (fun x _ => x.swap) (fun x _ => ?_) (fun x _ hx h => hx ?_)
    (fun _ _ => mem_univ _) fun _ _ => rfl
  · by_cases h : x.1 = x.2
    · simp [h, h0]
    · rw [Prod.fst_swap, Prod.snd_swap, bdAt_comm h]
      exact CharTwo.add_self_eq_zero _
  · have h2 : x.2 = x.1 := congrArg Prod.fst h
    rw [h2, h0]

/-! ### Crossing numbers -/

variable [NeZero L]

/-- The parity of the cells of type `S` of a chain whose corner has the coordinates `a i`
for `i ∈ S`: the intersection number with a dual plane. -/
def crossings (S : Finset (Fin n)) (a : Fin n → ZMod L) : Chain n L →+ ZMod 2 where
  toFun c := ∑ p, if ∀ i ∈ S, p i = a i then c p S else 0
  map_zero' := by simp
  map_add' c d := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => by split_ifs <;> simp

/-- The crossing number as a sum over corners. -/
theorem crossings_apply (S : Finset (Fin n)) (a : Fin n → ZMod L) (c : Chain n L) :
    crossings S a c = ∑ p, if ∀ i ∈ S, p i = a i then c p S else 0 := rfl

private theorem sum_update_pred (i : Fin n) (g : (Fin n → ZMod L) → ZMod 2) :
    ∑ p, g (update p i (p i - 1)) = ∑ p, g p := by
  refine Fintype.sum_equiv (Equiv.subRight (Pi.single i 1)) _ _ fun p => ?_
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Summed over a dual plane that extends in the direction `k`, the part of the boundary in
the direction `k` cancels. -/
private theorem sum_bdAt_eq_zero {R S : Finset (Fin n)} {k : Fin n} (hk : k ∉ R)
    (a : Fin n → ZMod L) (b : Chain n L) :
    ∑ p, (if ∀ i ∈ R, p i = a i then bdAt k b p S else 0) = 0 := by
  by_cases hkS : k ∈ S
  · simp [bdAt_apply, hkS]
  have h1 := sum_update_pred k fun p => if ∀ i ∈ R, p i = a i then b p (insert k S) else 0
  have h2 : ∀ p : Fin n → ZMod L, (∀ i ∈ R, update p k (p k - 1) i = a i) ↔ ∀ i ∈ R, p i = a i :=
    fun p => forall₂_congr fun i hi => by rw [update_of_ne (ne_of_mem_of_not_mem hi hk)]
  simp only [h2] at h1
  have h3 : ∀ p : Fin n → ZMod L, (if ∀ i ∈ R, p i = a i then bdAt k b p S else 0) =
      (if ∀ i ∈ R, p i = a i then b p (insert k S) else 0) +
        if ∀ i ∈ R, p i = a i then b (update p k (p k - 1)) (insert k S) else 0 := fun p => by
    by_cases h : ∀ i ∈ R, p i = a i
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, bdAt_apply, ite_eq_right hkS]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]
  rw [sum_congr rfl fun p _ => h3 p, sum_add_distrib, h1]
  exact CharTwo.add_self_eq_zero _

/-- The crossing numbers of a boundary are zero. -/
theorem crossings_bd (S : Finset (Fin n)) (a : Fin n → ZMod L) (b : Chain n L) :
    crossings S a (bd b) = 0 := by
  have h : ∀ p : Fin n → ZMod L, (if ∀ i ∈ S, p i = a i then bd b p S else 0) =
      ∑ k, if ∀ i ∈ S, p i = a i then bdAt k b p S else 0 := fun p => by
    split_ifs
    · exact bd_apply _ _ _
    · simp
  rw [crossings_apply, sum_congr rfl fun p _ => h p, sum_comm]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ S
  · simp [bdAt_apply, hk]
  · exact sum_bdAt_eq_zero hk a b

/-- Moving the dual plane by one step changes the crossing number by the crossings of the
boundary with the plane thickened in that direction. -/
private theorem crossings_add_crossings {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (a : Fin n → ZMod L) (b : Chain n L) :
    crossings S a b + crossings S (update a i (a i - 1)) b =
      ∑ p, if ∀ j ∈ S, p j = a j then bd b p (S.erase i) else 0 := by
  have h : ∀ p : Fin n → ZMod L, (if ∀ j ∈ S, p j = a j then bd b p (S.erase i) else 0) =
      ∑ k, if ∀ j ∈ S, p j = a j then bdAt k b p (S.erase i) else 0 := fun p => by
    split_ifs
    · exact bd_apply _ _ _
    · simp
  rw [sum_congr rfl fun p _ => h p, sum_comm, sum_eq_single_of_mem i (mem_univ i)]
  · have h1 := sum_update_pred i fun p => if ∀ j ∈ S, p j = update a i (a i - 1) j then b p S else 0
    have h2 : ∀ p : Fin n → ZMod L, (∀ j ∈ S, update p i (p i - 1) j = update a i (a i - 1) j) ↔
        ∀ j ∈ S, p j = a j := fun p => forall₂_congr fun j _ => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp only [h2] at h1
    rw [crossings_apply, crossings_apply, ← h1, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · simp [bdAt_apply, insert_erase hi]
    · simp
  · intro k _ hk
    by_cases hkS : k ∈ S
    · simp [bdAt_apply, hkS, hk]
    · exact sum_bdAt_eq_zero hkS a b

private theorem interp_insert {α : Type*} (p q : Fin n → α) (R : Finset (Fin n)) (k : Fin n) :
    (fun j => if j ∈ insert k R then q j else p j) =
      update (fun j => if j ∈ R then q j else p j) k (q k) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- **Moving a dual plane.** The crossing number of `b` with the plane at `a` does not
change when the plane moves through positions in which its thickenings miss the boundary
of `b`. -/
theorem crossings_eq_of_avoid {S : Finset (Fin n)} {b : Chain n L} {A : Fin n → Set (ZMod L)}
    (hA : ∀ i ∈ S, ∀ p : Fin n → ZMod L, (∀ j ∈ S.erase i, p j ∈ A j) → bd b p (S.erase i) = 0)
    {a a' : Fin n → ZMod L} (ha : ∀ i ∈ S, a i ∈ A i) (ha' : ∀ i ∈ S, a' i ∈ A i) :
    crossings S a b = crossings S a' b := by
  have key : ∀ R : Finset (Fin n),
      crossings S a b = crossings S (fun j => if j ∈ R then a' j else a j) b := by
    intro R
    induction R using Finset.induction_on with
    | empty => simp
    | insert k R _ ih =>
      rw [interp_insert, ih]
      set m : Fin n → ZMod L := fun j => if j ∈ R then a' j else a j with hm
      have hmA : ∀ j ∈ S, m j ∈ A j := fun j hj => by
        simp only [hm]; split_ifs; exacts [ha' j hj, ha j hj]
      by_cases hk : k ∈ S
      · have h1 := const_of_diff_zero (a := fun x => crossings S (update m k x) b) (fun x => by
          have h2 := crossings_add_crossings hk (update m k x) b
          rw [update_idem, update_self] at h2
          rw [h2]
          refine sum_eq_zero fun p _ => ?_
          split_ifs with hp
          · refine hA k hk p fun j hj => ?_
            obtain ⟨hjk, hjS⟩ := mem_erase.1 hj
            rw [hp j hjS, update_of_ne hjk]
            exact hmA j hjS
          · rfl) (m k) (a' k)
        simpa using h1
      · rw [crossings_apply, crossings_apply]
        refine sum_congr rfl fun p _ => ?_
        have h1 : (∀ i ∈ S, p i = update m k (a' k) i) ↔ ∀ i ∈ S, p i = m i :=
          forall₂_congr fun i hi => by rw [update_of_ne (ne_of_mem_of_not_mem hi hk)]
        simp only [h1]
  have h := key univ
  simpa using h

/-! ### Closed chains without crossings are boundaries -/

/-- The sum of `u` over `0, 1, ..., x`. -/
private def prefixSum (u : ZMod L → ZMod 2) (x : ZMod L) : ZMod 2 :=
  ∑ m ∈ range (x.val + 1), u (m : ZMod L)

omit [NeZero L] in
private theorem prefixSum_zero (u : ZMod L → ZMod 2) : prefixSum u 0 = u 0 := by
  simp [prefixSum]

private theorem prefixSum_neg_one (u : ZMod L → ZMod 2) : prefixSum u (-1) = ∑ x, u x := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  rw [prefixSum, ZMod.val_neg_one]
  exact (Fin.sum_univ_eq_sum_range (fun j => u (j : ZMod (m + 1))) (m + 1)).symm.trans
    (sum_congr rfl fun i _ => by congr 1; exact Fin.cast_val_eq_self i)

private theorem prefixSum_step (u : ZMod L → ZMod 2) (x : ZMod L) :
    prefixSum u x + prefixSum u (x - 1) = u x + if x = 0 then ∑ y, u y else 0 := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_sub, prefixSum_zero, prefixSum_neg_one, ite_eq_left rfl]
  · have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero x).1 h)
    have h1 : (x - 1).val + 1 = x.val := by
      have hx' : x - 1 = ((x.val - 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hx', ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt x; omega)]
      omega
    rw [ite_eq_right hx, prefixSum, prefixSum, h1, sum_range_succ, ZMod.natCast_zmod_val]
    have := CharTwo.add_self_eq_zero (∑ m ∈ range x.val, u (m : ZMod L))
    linear_combination this

omit [NeZero L] in
private theorem prefixSum_add (u v : ZMod L → ZMod 2) (x : ZMod L) :
    prefixSum (fun y => u y + v y) x = prefixSum u x + prefixSum v x := sum_add_distrib

private theorem prefixSum_diff (u : ZMod L → ZMod 2) (x : ZMod L) :
    prefixSum (fun y => u y + u (y - 1)) x = u x + u (-1) := by
  have h := const_of_diff_zero (a := fun x => prefixSum (fun y => u y + u (y - 1)) x + u x)
    (fun x => by
      have h1 := prefixSum_step (fun y => u y + u (y - 1)) x
      rw [sum_add_distrib, sum_shift, CharTwo.add_self_eq_zero, ite_self, add_zero] at h1
      have h2 := CharTwo.add_self_eq_zero (u x + u (x - 1))
      linear_combination h1 + h2) x 0
  simp only [prefixSum_zero, zero_sub] at h
  have h2 := CharTwo.add_self_eq_zero (u x)
  have h3 := CharTwo.add_self_eq_zero (u 0)
  linear_combination h - h2 + h3

/-- The cone in the direction `i`: every cell is swept along the direction `i`. -/
private def cone (i : Fin n) (c : Chain n L) : Chain n L := fun p S =>
  if i ∈ S then prefixSum (fun x => c (update p i x) (S.erase i)) (p i) else 0

/-- What is left of a closed chain after the boundary of its cone is added. -/
private def proj (i : Fin n) (c : Chain n L) : Chain n L := fun p S =>
  if i ∈ S then c (update p i (-1)) S else if p i = 0 then ∑ x, c (update p i x) S else 0

private theorem bdAt_cone_self (i : Fin n) (c : Chain n L) (p : Fin n → ZMod L)
    (S : Finset (Fin n)) :
    bdAt i (cone i c) p S + cone i (bdAt i c) p S = c p S + proj i c p S := by
  by_cases hi : i ∈ S
  · have h1 := prefixSum_diff (fun x => c (update p i x) S) (p i)
    simp only [update_eq_self] at h1
    simpa [bdAt_apply, cone, proj, hi, insert_erase hi] using h1
  · have h1 := prefixSum_step (fun x => c (update p i x) S) (p i)
    simp only [update_eq_self] at h1
    simpa [bdAt_apply, cone, proj, hi, erase_insert hi] using h1

omit [NeZero L] in
private theorem bdAt_cone_of_ne {i j : Fin n} (h : j ≠ i) (c : Chain n L) (p : Fin n → ZMod L)
    (S : Finset (Fin n)) : bdAt j (cone i c) p S = cone i (bdAt j c) p S := by
  by_cases hj : j ∈ S
  · simp [bdAt_apply, cone, hj, h, prefixSum]
  by_cases hi : i ∈ S
  · simp only [bdAt_apply, cone, hj, hi, h, h.symm, mem_insert, mem_erase, ite_false, ite_true,
      or_true, and_false, ne_eq, not_false_eq_true, update_of_ne, prefixSum_add,
      erase_insert_of_ne h, update_comm h]
  · simp [bdAt_apply, cone, hj, hi, h.symm]

private theorem bd_cone (i : Fin n) {c : Chain n L} (hc : bd c = 0) :
    bd (cone i c) = c + proj i c := by
  funext p S
  have h1 : ∑ j, cone i (bdAt j c) p S = 0 := by
    have h2 : ∑ j, cone i (bdAt j c) p S = cone i (bd c) p S := by
      by_cases hi : i ∈ S
      · simp only [cone, hi, ite_true, prefixSum, bd_apply]
        rw [sum_comm]
      · simp [cone, hi]
    rw [h2, hc]
    simp [cone, prefixSum]
  rw [← add_sum_erase _ _ (mem_univ i)] at h1
  rw [bd_apply, ← add_sum_erase _ _ (mem_univ i), Pi.add_apply, Pi.add_apply, ← bdAt_cone_self,
    sum_congr rfl fun j hj => bdAt_cone_of_ne (ne_of_mem_erase hj) c p S]
  have h3 := CharTwo.add_self_eq_zero (cone i (bdAt i c) p S)
  linear_combination h1 - h3

/-- The chain is a product in the direction `i`, of a point or of the whole circle. -/
private def Straight (i : Fin n) (c : Chain n L) : Prop :=
  (∀ p S, i ∉ S → p i ≠ 0 → c p S = 0) ∧ ∀ p S x, i ∈ S → c (update p i x) S = c p S

private theorem proj_straight_self (i : Fin n) (c : Chain n L) : Straight i (proj i c) :=
  ⟨fun p S hi hp => by simp [proj, hi, hp], fun p S x hi => by simp [proj, hi]⟩

private theorem Straight.proj {i j : Fin n} (h : j ≠ i) {c : Chain n L} (hc : Straight j c) :
    Straight j (proj i c) := by
  refine ⟨fun p S hj hp => ?_, fun p S x hj => ?_⟩
  · have h1 : ∀ x, c (update p i x) S = 0 := fun x => hc.1 _ _ hj (by rwa [update_of_ne h])
    simp [TorusCells.proj, h1]
  · simp only [TorusCells.proj, update_of_ne h.symm, update_comm h, hc.2 _ _ _ hj]

private theorem exists_straight {c : Chain n L} (hc : bd c = 0) (R : Finset (Fin n)) :
    ∃ b, ∀ i ∈ R, Straight i (c + bd b) := by
  induction R using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert k R hk ih =>
    obtain ⟨b, hb⟩ := ih
    have h1 : bd (c + bd b) = 0 := by rw [map_add, hc, bd_bd, add_zero]
    have h2 : c + bd (b + cone k (c + bd b)) = proj k (c + bd b) := by
      rw [map_add, bd_cone k h1, ← add_assoc, ← add_assoc]
      have h3 : (c + bd b) + (c + bd b) = 0 := by
        funext p S; exact CharTwo.add_self_eq_zero (c p S + bd b p S)
      rw [h3, zero_add]
    refine ⟨b + cone k (c + bd b), fun i hi => ?_⟩
    rw [h2]
    obtain rfl | hi := mem_insert.1 hi
    · exact proj_straight_self _ _
    · exact (hb i hi).proj (ne_of_mem_of_not_mem hi hk)

/-- **Closed chains without crossings are boundaries.** A closed chain whose crossing numbers with
the dual planes through `-1` all vanish is a boundary. -/
theorem exists_bd_eq {c : Chain n L} (hc : bd c = 0) (hW : ∀ S, crossings S (fun _ => -1) c = 0) :
    ∃ b, bd b = c := by
  obtain ⟨b, hb⟩ := exists_straight hc univ
  refine ⟨b, ?_⟩
  set d := c + bd b with hd
  have hdW : ∀ S, crossings S (fun _ => -1) d = 0 := fun S => by
    rw [hd, map_add, hW, crossings_bd, add_zero]
  have hconst : ∀ (S : Finset (Fin n)) (p q : Fin n → ZMod L), (∀ i ∉ S, p i = q i) →
      d p S = d q S := by
    intro S p q hpq
    have key : ∀ R ⊆ S, d p S = d (fun j => if j ∈ R then q j else p j) S := by
      intro R
      induction R using Finset.induction_on with
      | empty => simp
      | insert k R _ ih =>
        intro hR
        rw [interp_insert, (hb k (mem_univ k)).2 _ _ _ (hR (mem_insert_self _ _))]
        exact ih ((subset_insert _ _).trans hR)
    rw [key S subset_rfl]
    congr 1
    funext j
    split_ifs with h
    exacts [rfl, hpq j h]
  have hd0 : d = 0 := by
    funext p S
    by_cases hp : ∀ i ∉ S, p i = 0
    · change d p S = 0
      rw [← hdW S, crossings_apply]
      let q : Fin n → ZMod L := fun i => if i ∈ S then -1 else 0
      rw [sum_eq_single_of_mem q (mem_univ q) fun r _ hr => ?_]
      · rw [ite_eq_left fun i hi => by simp [q, hi]]
        exact hconst S p q fun i hi => by simp [q, hi, hp i hi]
      · split_ifs with h1
        · by_contra h2
          refine hr (funext fun i => ?_)
          by_cases hi : i ∈ S
          · simp [q, hi, h1 i hi]
          · simp only [q, hi, ite_false]
            by_contra h3
            exact h2 ((hb i (mem_univ i)).1 r S hi h3)
        · rfl
    · push Not at hp
      obtain ⟨i, hi, hpi⟩ := hp
      exact (hb i (mem_univ i)).1 p S hi hpi
  funext p S
  have h1 := congrFun (congrFun hd0 p) S
  exact (CharTwo.add_eq_zero.1 (h1 : c p S + bd b p S = 0)).symm

omit [NeZero L] in
/-- A sum of flat subtori through the origin, one for each `S` with `w S = 1`. -/
def plane (w : Finset (Fin n) → ZMod 2) : Chain n L := fun p S =>
  if ∀ i ∉ S, p i = 0 then w S else 0

omit [NeZero L] in
/-- Flat subtori are closed. -/
theorem bd_plane (w : Finset (Fin n) → ZMod 2) : bd (plane w : Chain n L) = 0 := by
  funext p S
  rw [bd_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [bdAt_apply]
  split_ifs with hi
  · rfl
  · have h : (∀ j ∉ insert i S, update p i (p i - 1) j = 0) ↔ ∀ j ∉ insert i S, p j = 0 :=
      forall₂_congr fun j hj => by rw [
        update_of_ne (ne_of_mem_of_not_mem (mem_insert_self i S) hj).symm]
    simp only [plane, h]
    exact CharTwo.add_self_eq_zero _

/-- The crossing numbers of a sum of flat subtori are its coefficients. -/
theorem crossings_plane (w : Finset (Fin n) → ZMod 2) (S : Finset (Fin n)) (a : Fin n → ZMod L) :
    crossings S a (plane w) = w S := by
  rw [crossings_apply, sum_eq_single_of_mem (fun i => if i ∈ S then a i else 0) (mem_univ _)
    fun p _ hp => ?_]
  · rw [ite_eq_left fun i hi => by simp [hi], plane, ite_eq_left fun i hi => by simp [hi]]
  · split_ifs with h1
    · refine ite_eq_right fun h2 => hp (funext fun i => ?_)
      by_cases hi : i ∈ S
      · simp [hi, h1 i hi]
      · simp [hi, h2 i hi]
    · rfl

/-! ### Cells of one dimension and boundary matrices -/

/-- The cells of dimension `k`: a corner and `k` directions. -/
abbrev Cell (n L k : ℕ) := (Fin n → ZMod L) × {S : Finset (Fin n) // S.card = k}

variable {k : ℕ}

omit [NeZero L] in
/-- A chain of `k`-cells as a chain of cells of all dimensions. -/
def ext (k : ℕ) : (Cell n L k → ZMod 2) →+ Chain n L where
  toFun c p S := if h : S.card = k then c (p, ⟨S, h⟩) else 0
  map_zero' := by funext p S; simp
  map_add' c d := by
    funext p S
    by_cases h : S.card = k <;> simp [h]

omit [NeZero L] in
/-- The value of `ext` on a `k`-cell. -/
theorem ext_of_card (c : Cell n L k → ZMod 2) (p : Fin n → ZMod L) {S : Finset (Fin n)}
    (h : S.card = k) : ext k c p S = c (p, ⟨S, h⟩) := dite_eq_left h

omit [NeZero L] in
/-- `ext` is zero on cells of other dimensions. -/
theorem ext_of_card_ne (c : Cell n L k → ZMod 2) (p : Fin n → ZMod L) {S : Finset (Fin n)}
    (h : S.card ≠ k) : ext k c p S = 0 := dite_eq_right h

omit [NeZero L] in
/-- The boundary matrix from `k + 1`-cells to `k`-cells, as a sum of indicators. For `L ≥ 2`
its entry is `1` exactly when the small cell lies in the boundary of the large one. -/
def bdMatrix (n L k : ℕ) : Matrix (Cell n L k) (Cell n L (k + 1)) (ZMod 2) := fun r e =>
  ∑ i, if i ∉ r.2.1 ∧ e.2.1 = insert i r.2.1 then
    (if e.1 = r.1 then 1 else 0) + if e.1 = update r.1 i (r.1 i - 1) then 1 else 0 else 0

/-- The boundary matrix computes the boundary, entry by entry. -/
theorem bdMatrix_mulVec_apply (c : Cell n L (k + 1) → ZMod 2) (r : Cell n L k) :
    (bdMatrix n L k *ᵥ c) r = bd (ext (k + 1) c) r.1 r.2.1 := by
  obtain ⟨p, S, hS⟩ := r
  simp only [mulVec, dotProduct, bdMatrix, sum_mul]
  rw [sum_comm, bd_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [bdAt_apply, hi]
  have hT : (insert i S).card = k + 1 := by rw [card_insert_of_notMem hi, hS]
  rw [bdAt_apply, ite_eq_right hi, ext_of_card _ _ hT, ext_of_card _ _ hT,
    Fintype.sum_prod_type_right,
    sum_eq_single_of_mem ⟨insert i S, hT⟩ (mem_univ _) fun T _ hT' => ?_]
  · simp [hi, add_mul, sum_add_distrib]
  · have h1 : T.1 ≠ insert i S := fun h => hT' (Subtype.ext h)
    simp [h1]

/-- The boundary matrix computes the boundary. -/
theorem ext_bdMatrix_mulVec (c : Cell n L (k + 1) → ZMod 2) :
    ext k (bdMatrix n L k *ᵥ c) = bd (ext (k + 1) c) := by
  funext p S
  by_cases h : S.card = k
  · rw [ext_of_card _ _ h, bdMatrix_mulVec_apply]
  · rw [ext_of_card_ne _ _ h, bd_apply]
    refine (sum_eq_zero fun i _ => ?_).symm
    rw [bdAt_apply]
    split_ifs with hi
    · rfl
    · have h1 : (insert i S).card ≠ k + 1 := by rw [card_insert_of_notMem hi]; omega
      rw [ext_of_card_ne _ _ h1, ext_of_card_ne _ _ h1, add_zero]

omit [NeZero L] in
/-- `ext` loses nothing. -/
theorem ext_injective : Function.Injective (ext (n := n) (L := L) k) := fun c d h => by
  funext ⟨p, S, hS⟩
  have h1 := congrFun (congrFun h p) S
  rwa [ext_of_card _ _ hS, ext_of_card _ _ hS] at h1

/-- On the `k`-cells the boundary only sees the `k + 1`-cells. -/
theorem bdMatrix_mulVec_res (b : Chain n L) :
    (bdMatrix n L k *ᵥ fun x => b x.1 x.2.1) = fun x => bd b x.1 x.2.1 := by
  funext ⟨p, S, hS⟩
  rw [bdMatrix_mulVec_apply, bd_apply, bd_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [bdAt_apply]
  split_ifs with hi
  · rfl
  · have hT : (insert i S).card = k + 1 := by rw [card_insert_of_notMem hi, hS]
    rw [ext_of_card _ _ hT, ext_of_card _ _ hT]

/-- The composition of two boundary matrices is zero. -/
theorem bdMatrix_mul_bdMatrix : bdMatrix n L k * bdMatrix n L (k + 1) = 0 := by
  refine Matrix.ext_of_mulVec_single fun x => ext_injective ?_
  rw [← mulVec_mulVec, ext_bdMatrix_mulVec, ext_bdMatrix_mulVec, bd_bd, zero_mulVec, map_zero]

/-- A closed chain of `k + 1`-cells without crossings is the boundary of a chain of
`k + 2`-cells. -/
theorem exists_bdMatrix_mulVec_eq {c : Cell n L (k + 1) → ZMod 2} (hc : bdMatrix n L k *ᵥ c = 0)
    {a : Fin n → ZMod L} (hW : ∀ S, S.card = k + 1 → crossings S a (ext (k + 1) c) = 0) :
    ∃ b, bdMatrix n L (k + 1) *ᵥ b = c := by
  have h0 : bd (ext (k + 1) c) = 0 := by rw [← ext_bdMatrix_mulVec, hc, map_zero]
  obtain ⟨b, hb⟩ := exists_bd_eq h0 fun S => by
    by_cases hS : S.card = k + 1
    · rw [← hW S hS]
      refine crossings_eq_of_avoid (A := fun _ => Set.univ) (fun i _ p _ => ?_)
        (fun _ _ => trivial) fun _ _ => trivial
      rw [h0]; rfl
    · rw [crossings_apply]
      refine sum_eq_zero fun p _ => ?_
      rw [ext_of_card_ne _ _ hS, ite_self]
  refine ⟨fun x => b x.1 x.2.1, ?_⟩
  rw [bdMatrix_mulVec_res, hb]
  funext ⟨p, S, hS⟩
  exact ext_of_card _ _ hS

/-- The crossing numbers of a closed chain do not depend on the position of the plane. -/
theorem crossings_eq_of_closed {c : Cell n L (k + 1) → ZMod 2} (hc : bdMatrix n L k *ᵥ c = 0)
    (S : Finset (Fin n)) (a a' : Fin n → ZMod L) :
    crossings S a (ext (k + 1) c) = crossings S a' (ext (k + 1) c) := by
  refine crossings_eq_of_avoid (A := fun _ => Set.univ) (fun i _ p _ => ?_)
    (fun _ _ => trivial) fun _ _ => trivial
  rw [← ext_bdMatrix_mulVec, hc, map_zero]; rfl

omit [NeZero L] in
/-- The entry of a boundary matrix for cells whose directions differ by `i`. -/
theorem bdMatrix_apply_insert {p q : Fin n → ZMod L} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (hS : S.card = k) (hT : (insert i S).card = k + 1) :
    bdMatrix n L k (p, ⟨S, hS⟩) (q, ⟨insert i S, hT⟩) =
      (if q = p then 1 else 0) + if q = update p i (p i - 1) then 1 else 0 := by
  rw [bdMatrix, sum_eq_single_of_mem i (mem_univ i) fun j _ hj => ite_eq_right ?_]
  · simp [hi]
  · rintro ⟨h1, h2⟩
    have h3 : j ∈ insert i S := by simp only at h2; rw [h2]; exact mem_insert_self _ _
    exact (mem_insert.1 h3).elim hj h1

omit [NeZero L] in
private theorem eq_update_pred {p q : Fin n → ZMod L} {i : Fin n} :
    q = update p i (p i - 1) ↔ p = update q i (q i + 1) := by
  constructor <;>
  · rintro rfl
    simp

/-! ### The graph of the torus -/

omit [NeZero L] in
/-- The corner of an edge, as a vertex. -/
def tail (e : Cell n L 1) : Cell n L 0 := (e.1, ⟨∅, rfl⟩)

omit [NeZero L] in
/-- The other end of an edge. -/
def head (e : Cell n L 1) : Cell n L 0 :=
  (fun i => if i ∈ e.2.1 then e.1 i + 1 else e.1 i, ⟨∅, rfl⟩)

omit [NeZero L] in
private theorem head_single (p : Fin n → ZMod L) (i : Fin n) (h : ({i} : Finset (Fin n)).card = 1) :
    head (p, ⟨{i}, h⟩) = (update p i (p i + 1), ⟨∅, rfl⟩) := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases hj : j = i
  · subst hj; simp [head]
  · simp [head, hj]

omit [NeZero L] in
private theorem update_add_one_ne (hL : 2 ≤ L) (p : Fin n → ZMod L) (i : Fin n) :
    p ≠ update p i (p i + 1) := fun h => by
  have : Fact (1 < L) := ⟨hL⟩
  have h1 := congrFun h i
  rw [update_self] at h1
  exact one_ne_zero (left_eq_add.1 h1)

omit [NeZero L] in
/-- For `L ≥ 2` the boundary matrix from edges to vertices is the incidence matrix of the
graph of the torus. -/
theorem hasEnds_bdMatrix (hL : 2 ≤ L) : HasEnds (bdMatrix n L 0) tail head := by
  constructor
  · rintro ⟨p, S, hS⟩ h
    obtain ⟨i, rfl⟩ := card_eq_one.1 hS
    rw [head_single] at h
    exact update_add_one_ne hL p i (congrArg Prod.fst h)
  · rintro ⟨q, T, hT⟩ ⟨p, S, hS⟩
    obtain ⟨i, rfl⟩ := card_eq_one.1 hS
    obtain rfl := card_eq_zero.1 hT
    have h1 := bdMatrix_apply_insert (L := L) (p := q) (q := p) (notMem_empty i) hT hS
    refine h1.trans ?_
    rw [head_single]
    simp only [eq_update_pred (p := q) (q := p), tail, Prod.mk.injEq, and_true, eq_comm]

/-- A `k`-cell lies in the boundary of at most `2(n - k)` cells of dimension `k + 1`. For
`k = 0` this is the bound `2n` on the degree of a vertex. -/
theorem card_row_bdMatrix_le (r : Cell n L k) :
    (univ.filter fun e => bdMatrix n L k r e ≠ 0).card ≤ 2 * (n - k) := by
  let g : {i // i ∉ r.2.1} × Bool → Cell n L (k + 1) := fun x =>
    (if x.2 then update r.1 x.1 (r.1 x.1 - 1) else r.1,
      ⟨insert x.1.1 r.2.1, by rw [card_insert_of_notMem x.1.2, r.2.2]⟩)
  refine (card_le_card (t := univ.image g) ?_).trans (card_image_le.trans_eq ?_)
  · rintro ⟨p, S, hS⟩ he
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 he).2
    obtain ⟨⟨h1, h2⟩, h3⟩ := ite_ne_right_iff.1 hi
    simp only at h2 h3
    subst h2
    by_cases h4 : p = r.1
    · exact mem_image.2 ⟨(⟨i, h1⟩, false), mem_univ _, by simp [g, h4]⟩
    · by_cases h5 : p = update r.1 i (r.1 i - 1)
      · exact mem_image.2 ⟨(⟨i, h1⟩, true), mem_univ _, by simp [g, h5]⟩
      · simp [h4, h5] at h3
  · rw [card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm,
      Fintype.card_of_subtype r.2.1ᶜ (by simp), card_compl, Fintype.card_fin, r.2.2]

/-! ### Duality -/

omit [NeZero L] in
/-- The cell dual to `(p, S)`: the torus is inverted and `S` replaced by its complement. -/
def dualCell {k k' : ℕ} (h : k + k' = n) : Cell n L k ≃ Cell n L k' where
  toFun e := (-e.1, ⟨e.2.1ᶜ, by rw [card_compl, Fintype.card_fin, e.2.2]; omega⟩)
  invFun e := (-e.1, ⟨e.2.1ᶜ, by rw [card_compl, Fintype.card_fin, e.2.2]; omega⟩)
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

omit [NeZero L] in
/-- Duality turns the boundary matrix into the transpose of a boundary matrix. -/
theorem bdMatrix_dual {k k' : ℕ} (h : k + 1 + k' = n) (h' : k + (k' + 1) = n) (r : Cell n L k)
    (e : Cell n L (k + 1)) :
    bdMatrix n L k' (dualCell h e) (dualCell h' r) = bdMatrix n L k r e := by
  obtain ⟨p, S, hS⟩ := r
  obtain ⟨q, T, hT⟩ := e
  refine sum_congr rfl fun i _ => ?_
  have h1 : (i ∉ Tᶜ ∧ Sᶜ = insert i Tᶜ) ↔ (i ∉ S ∧ T = insert i S) := by
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : S = T.erase i := by rw [← compl_compl S, h2, compl_insert, compl_compl]
      rw [h3, insert_erase (by simpa using h1)]
      exact ⟨notMem_erase _ _, rfl⟩
    · rintro ⟨h1, rfl⟩
      rw [compl_insert, insert_erase (mem_compl.2 h1)]
      exact ⟨notMem_erase _ _, rfl⟩
  have h2 : (-p = update (-q) i ((-q) i - 1)) ↔ q = update p i (p i - 1) := by
    constructor <;> intro h
    · funext j
      have h3 := congrFun h j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.neg_apply, update_self] at h3 ⊢
        linear_combination h3
      · simpa [hj, eq_comm] using h3
    · rw [h]
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  have h3 : -p = -q ↔ q = p := by rw [neg_inj, eq_comm]
  simp only [dualCell, Equiv.coe_fn_mk, h1, h2, h3]

/-- The boundary of a `k + 1`-cell contains at most `2(k + 1)` cells. -/
theorem card_col_bdMatrix_le {k k' : ℕ} (h : k + 1 + k' = n) (e : Cell n L (k + 1)) :
    (univ.filter fun r => bdMatrix n L k r e ≠ 0).card ≤ 2 * (k + 1) := by
  have h1 := card_row_bdMatrix_le (dualCell h e)
  rw [show n - k' = k + 1 by omega] at h1
  refine le_trans (le_of_eq ?_) h1
  exact card_equiv (dualCell (by omega)) fun r => by
    rw [mem_filter, mem_filter, bdMatrix_dual h (by omega)]; simp

/-! ### The boundary of a face -/

omit [NeZero L] in
/-- The edge at `p` in the direction `i`. -/
def edgeAt (p : Fin n → ZMod L) (i : Fin n) : Cell n L 1 := (p, ⟨{i}, card_singleton i⟩)

omit [NeZero L] in
private theorem eq_edgeAt (e : Cell n L 1) : ∃ i, e = edgeAt e.1 i := by
  obtain ⟨p, S, hS⟩ := e
  obtain ⟨i, rfl⟩ := card_eq_one.1 hS
  exact ⟨i, rfl⟩

omit [NeZero L] in
/-- The four edges of the face at `q` in the directions `i` and `j`. -/
private def faceEdges (q : Fin n → ZMod L) (i j : Fin n) : Finset (Cell n L 1) :=
  {edgeAt q i, edgeAt (update q j (q j + 1)) i, edgeAt q j, edgeAt (update q i (q i + 1)) j}

omit [NeZero L] in
private theorem bdMatrix_edgeAt (p q : Fin n → ZMod L) {i j : Fin n} (hij : i ≠ j)
    (h : ({i, j} : Finset (Fin n)).card = 1 + 1) (k : Fin n) :
    bdMatrix n L 1 (edgeAt p k) (q, ⟨{i, j}, h⟩) =
      if k = i then (if q = p then 1 else 0) + if p = update q j (q j + 1) then 1 else 0
      else if k = j then (if q = p then 1 else 0) + if p = update q i (q i + 1) then 1 else 0
      else 0 := by
  simp only [← eq_update_pred (p := p) (q := q)]
  by_cases hi : k = i
  · subst hi
    have h1 : ({k, j} : Finset (Fin n)) = insert j {k} := pair_comm _ _
    have h2 : (q, ⟨{k, j}, h⟩) = ((q, ⟨insert j {k}, h1 ▸ h⟩) : Cell n L (1 + 1)) :=
      Prod.ext rfl (Subtype.ext h1)
    rw [ite_eq_left rfl, h2]
    exact bdMatrix_apply_insert (by simpa using hij.symm) _ _
  by_cases hj : k = j
  · subst hj
    rw [ite_eq_right hi, ite_eq_left rfl]
    exact bdMatrix_apply_insert (by simpa using hij) _ _
  · rw [ite_eq_right hi, ite_eq_right hj]
    refine sum_eq_zero fun m _ => ite_eq_right fun ⟨_, h2⟩ => ?_
    have h3 : k ∈ ({i, j} : Finset (Fin n)) := by
      simp only at h2; rw [h2]; exact mem_insert_of_mem (mem_singleton_self k)
    simp [hi, hj] at h3

omit [NeZero L] in
private theorem bdMatrix_face_of_notMem {q : Fin n → ZMod L} {i j : Fin n} (hij : i ≠ j)
    (h : ({i, j} : Finset (Fin n)).card = 1 + 1) {e : Cell n L 1} (he : e ∉ faceEdges q i j) :
    bdMatrix n L 1 e (q, ⟨{i, j}, h⟩) = 0 := by
  obtain ⟨k, hk⟩ := eq_edgeAt e
  rw [hk] at he ⊢
  generalize e.1 = p at he ⊢
  simp only [faceEdges, mem_insert, mem_singleton, not_or] at he
  rw [bdMatrix_edgeAt _ _ hij]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
    | rfl
    | (exfalso; subst_vars; simp_all)

omit [NeZero L] in
private theorem bdMatrix_face_of_mem (hL : 2 ≤ L) {q : Fin n → ZMod L} {i j : Fin n} (hij : i ≠ j)
    (h : ({i, j} : Finset (Fin n)).card = 1 + 1) {e : Cell n L 1} (he : e ∈ faceEdges q i j) :
    bdMatrix n L 1 e (q, ⟨{i, j}, h⟩) = 1 := by
  have h1 := update_add_one_ne hL q i
  have h2 := update_add_one_ne hL q j
  simp only [faceEdges, mem_insert, mem_singleton] at he
  obtain rfl | rfl | rfl | rfl := he <;>
    rw [bdMatrix_edgeAt _ _ hij] <;> simp [hij.symm, h1, h2]

/-! ### Filling a small closed set of edges -/

/-- The coordinates `p i` of the edges of `C` in the direction `i`. -/
def slices (i : Fin n) (C : Finset (Cell n L 1)) : Finset (ZMod L) :=
  (C.filter fun e => e.2.1 = {i}).image fun e => e.1 i

omit [NeZero L] in
private theorem mem_slices {C : Finset (Cell n L 1)} {p : Fin n → ZMod L} {i : Fin n}
    (h : edgeAt p i ∈ C) : p i ∈ slices i C :=
  mem_image.2 ⟨edgeAt p i, mem_filter.2 ⟨h, rfl⟩, rfl⟩

private theorem exists_notMem {B : Finset (ZMod L)} (h : B.card < L) : ∃ x, x ∉ B := by
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (univ : Finset (ZMod L)).card by rwa [card_univ, ZMod.card])
  exact ⟨x, hx⟩

omit [NeZero L] in
private theorem ext_restr_eq_zero {C : Finset (Cell n L 1)} {p : Fin n → ZMod L} {i : Fin n}
    (h : p i ∉ slices i C) : ext 1 (restr C 1) p {i} = 0 := by
  rw [ext_of_card _ _ (card_singleton i)]
  exact ite_eq_right fun h1 => h (mem_slices h1)

private theorem crossings_restr_eq_zero {C : Finset (Cell n L 1)} {a : Fin n → ZMod L} {i : Fin n}
    (h : a i ∉ slices i C) : crossings {i} a (ext 1 (restr C 1)) = 0 := by
  rw [crossings_apply]
  refine sum_eq_zero fun p _ => ?_
  split_ifs with hp
  · exact ext_restr_eq_zero (by rwa [hp i (mem_singleton_self i)])
  · rfl

/-- A closed set of fewer than `L` edges crosses every slice an even number of times, so it
crosses at most half as many slices as it has edges. -/
theorem two_mul_card_slices_le {C : Finset (Cell n L 1)} (hC : Undetected (bdMatrix n L 0) C)
    (hlt : C.card < L) (i : Fin n) : 2 * (slices i C).card ≤ C.card := by
  refine le_trans (mul_card_image_le_card _ _ fun x hx => ?_) (card_filter_le C _)
  obtain ⟨e, he, rfl⟩ := mem_image.1 hx
  obtain ⟨heC, hei⟩ := mem_filter.1 he
  have hee : e = edgeAt e.1 i := Prod.ext rfl (Subtype.ext hei)
  by_contra hcon
  -- otherwise this is the only crossing of the slice
  have huniq : ∀ p : Fin n → ZMod L, edgeAt p i ∈ C → p i = e.1 i → p = e.1 := fun p hp hpi => by
    have h2 : ((C.filter fun e => e.2.1 = {i}).filter fun x => x.1 i = e.1 i).card ≤ 1 := by
      simpa using Nat.lt_succ_iff.1 (not_le.1 hcon)
    have h1 := card_le_one.1 h2 (edgeAt p i)
      (mem_filter.2 ⟨mem_filter.2 ⟨hp, rfl⟩, hpi⟩) e (mem_filter.2 ⟨he, rfl⟩)
    exact congrArg Prod.fst h1
  obtain ⟨y, hy⟩ := exists_notMem (B := slices i C)
    ((card_image_le.trans (card_filter_le _ _)).trans_lt hlt)
  have h0 := (crossings_eq_of_closed hC {i} e.1 fun _ => y).trans (crossings_restr_eq_zero hy)
  rw [crossings_apply, sum_eq_single_of_mem e.1 (mem_univ _) fun p _ hp => ?_] at h0
  · rw [ite_eq_left fun _ _ => rfl, ext_of_card _ _ (card_singleton i)] at h0
    have h1 : restr C (1 : Cell n L 1 → ZMod 2) (edgeAt e.1 i) = 1 :=
      ite_eq_left (by rwa [← hee])
    exact one_ne_zero (h1.symm.trans h0)
  · split_ifs with h1
    · rw [ext_of_card _ _ (card_singleton i)]
      exact ite_eq_right fun h2 => hp (huniq p h2 (h1 i (mem_singleton_self i)))
    · rfl

/-- `b` is a filling of `C`: a set of faces with boundary `C` without crossings with the
dual planes at all positions that `C` avoids. -/
def IsFilling (C : Finset (Cell n L 1)) (b : Cell n L 2 → ZMod 2) : Prop :=
  bdMatrix n L 1 *ᵥ b = restr C 1 ∧ ∀ (S : Finset (Fin n)) (a : Fin n → ZMod L), S.card = 2 →
    (∀ i ∈ S, a i ∉ slices i C) → crossings S a (ext 2 b) = 0

/-- **Filling.** Every closed set of fewer than `L` edges has a filling. -/
theorem exists_isFilling {C : Finset (Cell n L 1)} (hC : Undetected (bdMatrix n L 0) C)
    (hlt : C.card < L) : ∃ b, IsFilling C b := by
  have hsl : ∀ i, ∃ x, x ∉ slices i C := fun i =>
    exists_notMem ((card_image_le.trans (card_filter_le _ _)).trans_lt hlt)
  choose a ha using hsl
  obtain ⟨b₀, hb₀⟩ := exists_bdMatrix_mulVec_eq (c := restr C 1) hC (a := a) fun S hS => by
    obtain ⟨i, rfl⟩ := card_eq_one.1 hS
    exact crossings_restr_eq_zero (ha i)
  -- flat tori correct the crossings at `a`
  let h : Cell n L 2 → ZMod 2 := fun x =>
    plane (fun S => crossings S a (ext 2 b₀)) x.1 x.2.1
  have hb : bdMatrix n L 1 *ᵥ (b₀ + h) = restr C 1 := by
    rw [mulVec_add, hb₀, bdMatrix_mulVec_res, bd_plane]
    exact add_zero _
  refine ⟨b₀ + h, hb, fun S a' hS ha' => ?_⟩
  have h1 : crossings S a (ext 2 (b₀ + h)) = 0 := by
    have h2 : crossings S a (ext 2 h) = crossings S a (ext 2 b₀) := by
      rw [← crossings_plane (fun S => crossings S a (ext 2 b₀)) S a, crossings_apply,
        crossings_apply]
      exact sum_congr rfl fun p _ => by rw [ext_of_card _ _ hS]
    rw [map_add, map_add, h2]
    exact CharTwo.add_self_eq_zero _
  rw [← h1]
  refine crossings_eq_of_avoid (A := fun i => {x | x ∉ slices i C}) (fun i hi p hp => ?_) ha'
    fun i _ => ha i
  rw [← ext_bdMatrix_mulVec (k := 1), hb]
  obtain ⟨j, hj⟩ := card_eq_one.1 (show (S.erase i).card = 1 by rw [card_erase_of_mem hi, hS])
  rw [hj] at hp ⊢
  exact ext_restr_eq_zero (hp j (mem_singleton_self j))

/-! ### The decoder -/

/-- The violated edges of a set of faces. -/
def syndrome (e : Cell n L 2 → ZMod 2) : Finset (Cell n L 1) := binSupp (bdMatrix n L 1 *ᵥ e)

/-- Every connected closed part of the syndrome has fewer than `ℓ` edges. -/
def SmallClusters (ℓ : ℕ) (e : Cell n L 2 → ZMod 2) : Prop :=
  ∀ T ⊆ syndrome e, Undetected (bdMatrix n L 0) T → NoCut (qubitGraph (bdMatrix n L 0)) T →
    T.card < ℓ

open Classical in
/-- A filling of `C`, chosen once and for all; zero by convention if there is none. `filling` is
a noncomputable choice; no claim about the cost of decoding. -/
def filling (C : Finset (Cell n L 1)) : Cell n L 2 → ZMod 2 :=
  if h : ∃ b, IsFilling C b then h.choose else 0

/-- The decoder: every cluster of violated edges is filled separately. `filling` is a
noncomputable choice; no claim about the cost of decoding. -/
def decode (s : Cell n L 1 → ZMod 2) : Cell n L 2 → ZMod 2 :=
  ∑ C ∈ clusters (bdMatrix n L 0) (binSupp s), filling C

/-- The error that is left after the correction. -/
def residual (e : Cell n L 2 → ZMod 2) : Cell n L 2 → ZMod 2 :=
  e + decode (bdMatrix n L 1 *ᵥ e)

private theorem isFilling_filling {C : Finset (Cell n L 1)} (hC : Undetected (bdMatrix n L 0) C)
    (hlt : C.card < L) : IsFilling C (filling C) := by
  have h := exists_isFilling hC hlt
  rw [filling, dite_eq_left h]
  exact h.choose_spec

private theorem restr_binSupp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ZMod 2) :
    restr (binSupp c) 1 = c := by
  rw [← restr_eq_restr_one subset_rfl]
  funext i
  by_cases h : c i = 0 <;> simp [restr, h]

/-- The syndrome is a closed set of edges. -/
theorem syndrome_undetected (e : Cell n L 2 → ZMod 2) :
    Undetected (bdMatrix n L 0) (syndrome e) := by
  rw [Undetected, syndrome, restr_binSupp_eq, mulVec_mulVec, bdMatrix_mul_bdMatrix, zero_mulVec]

private theorem SmallClusters.cluster {ℓ : ℕ} {e : Cell n L 2 → ZMod 2} (h : SmallClusters ℓ e)
    {C : Finset (Cell n L 1)} (hC : C ∈ clusters (bdMatrix n L 0) (syndrome e)) :
    Undetected (bdMatrix n L 0) C ∧ C.card < ℓ := by
  have hC := mem_clusters.1 hC
  have h1 := hC.undetected (syndrome_undetected e)
  exact ⟨h1, h C hC.1 h1 hC.2.2.1⟩

/-- **The correction restores the code space.** If all clusters have fewer than `L` edges,
nothing is violated after the correction. -/
theorem bdMatrix_mulVec_residual {ℓ : ℕ} (hℓ : ℓ ≤ L) {e : Cell n L 2 → ZMod 2}
    (h : SmallClusters ℓ e) :
    bdMatrix n L 1 *ᵥ residual e = 0 := by
  have h1 : bdMatrix n L 1 *ᵥ decode (bdMatrix n L 1 *ᵥ e) = bdMatrix n L 1 *ᵥ e := by
    rw [decode, mulVec_sum]
    change ∑ C ∈ clusters (bdMatrix n L 0) (syndrome e), _ = _
    rw [sum_congr rfl fun C hC =>
      (isFilling_filling (h.cluster hC).1 ((h.cluster hC).2.trans_le hℓ)).1, sum_clusters_restr,
      syndrome, restr_binSupp_eq]
  rw [residual, mulVec_add, h1]
  funext x
  exact CharTwo.add_self_eq_zero _

/-- A closed set of faces without crossings with the dual planes is a boundary of cubes,
and conversely. -/
theorem exists_bdMatrix_mulVec_eq_iff {c : Cell n L 2 → ZMod 2} (hc : bdMatrix n L 1 *ᵥ c = 0)
    (a : Fin n → ZMod L) :
    (∃ b, bdMatrix n L 2 *ᵥ b = c) ↔ ∀ S, S.card = 2 → crossings S a (ext 2 c) = 0 := by
  refine ⟨?_, fun h => exists_bdMatrix_mulVec_eq hc h⟩
  rintro ⟨b, rfl⟩ S _
  rw [ext_bdMatrix_mulVec, crossings_bd]

private theorem residual_flip_aux (hL : 2 ≤ L) {ℓ : ℕ} (hℓ : ℓ < L) {e : Cell n L 2 → ZMod 2}
    {q : Fin n → ZMod L} {i j : Fin n} (hij : i ≠ j)
    (hT : ({i, j} : Finset (Fin n)).card = 1 + 1) {e' : Cell n L 2 → ZMod 2}
    (he' : e' = e + Pi.single (q, ⟨{i, j}, hT⟩) 1) (h : SmallClusters ℓ e) (h' : SmallClusters ℓ e')
    (h2 : TwoOf (edgeAt q i ∈ syndrome e) (edgeAt (update q j (q j + 1)) i ∈ syndrome e)
      (edgeAt q j ∈ syndrome e) (edgeAt (update q i (q i + 1)) j ∈ syndrome e))
    (hoff : ∀ x ∉ faceEdges q i j, x ∈ syndrome e' ↔ x ∈ syndrome e) :
    ∃ b, bdMatrix n L 2 *ᵥ b = residual e + residual e' := by
  classical
  have hclosed : bdMatrix n L 1 *ᵥ (residual e + residual e') = 0 := by
    rw [mulVec_add, bdMatrix_mulVec_residual hℓ.le h, bdMatrix_mulVec_residual hℓ.le h', add_zero]
  refine (exists_bdMatrix_mulVec_eq_iff hclosed fun _ => 0).2 fun S hS => ?_
  set A := clusters (bdMatrix n L 0) (syndrome e) with hA
  set A' := clusters (bdMatrix n L 0) (syndrome e') with hA'
  have hchange : (A \ A').card ≤ 2 := by
    refine card_changed_clusters_le (hasEnds_bdMatrix hL) (e₁ := edgeAt q i)
      (e₂ := edgeAt (update q j (q j + 1)) i) (e₃ := edgeAt q j)
      (e₄ := edgeAt (update q i (q i + 1)) j) (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
      (.inl ⟨rfl, ?_⟩) (.inl ⟨?_, ?_⟩) hoff h2
    · exact head_single _ _ _
    · exact (head_single _ _ _).symm
    · rw [edgeAt, edgeAt, head_single, head_single, update_of_ne hij, update_of_ne hij.symm,
        update_comm hij]
  -- the slices of the clusters that change
  let bad : Fin n → Finset (ZMod L) := fun m => insert (q m) ((A \ A').biUnion (slices m))
  have hbad : ∀ m, (bad m).card < L := fun m => by
    have h1 := card_insert_le (q m) ((A \ A').biUnion (slices m))
    have h3 := card_biUnion_le_card_mul (A \ A') (slices m) ((ℓ - 1) / 2) fun C hC => by
      obtain ⟨h4, h5⟩ := h.cluster (mem_sdiff.1 hC).1
      have := two_mul_card_slices_le h4 (h5.trans hℓ) m
      omega
    have h4 := Nat.mul_le_mul_right ((ℓ - 1) / 2) hchange
    have h5 : (bad m).card ≤ 2 * ((ℓ - 1) / 2) + 1 :=
      h1.trans (Nat.add_le_add_right (h3.trans h4) 1)
    omega
  choose a ha using fun m => exists_notMem (hbad m)
  have haq : ∀ m, a m ≠ q m := fun m h3 => ha m (by rw [h3]; exact mem_insert_self _ _)
  have haC : ∀ C ∈ A \ A', ∀ m, a m ∉ slices m C := fun C hC m h3 =>
    ha m (mem_insert_of_mem (mem_biUnion.2 ⟨C, hC, h3⟩))
  have haC' : ∀ C ∈ A' \ A, ∀ m, a m ∉ slices m C := fun C hC m h3 => by
    obtain ⟨hCA', hCA⟩ := mem_sdiff.1 hC
    obtain ⟨x, hx, hxm⟩ := mem_image.1 h3
    obtain ⟨hxC, hxi⟩ := mem_filter.1 hx
    have hxe : x = edgeAt x.1 m := Prod.ext rfl (Subtype.ext hxi)
    by_cases hp : x ∈ faceEdges q i j
    · refine haq m ?_
      rw [← hxm]
      simp only [faceEdges, mem_insert, mem_singleton] at hp
      obtain rfl | rfl | rfl | rfl := hp
      · rfl
      · obtain rfl := singleton_inj.1 (hxi : ({i} : Finset (Fin n)) = {m})
        exact update_of_ne hij _ _
      · rfl
      · obtain rfl := singleton_inj.1 (hxi : ({j} : Finset (Fin n)) = {m})
        exact update_of_ne hij.symm _ _
    · have hC' := mem_clusters.1 hCA'
      obtain ⟨D, hD, hxD⟩ := exists_cluster_mem (H := bdMatrix n L 0) ((hoff x hp).1 (hC'.1 hxC))
      have hDA' : D ∉ A' := fun hDA' =>
        hCA ((mem_clusters.1 hDA').eq_of_mem hC' hxD hxC ▸ hD)
      refine haC D (mem_sdiff.2 ⟨hD, hDA'⟩) m ?_
      rw [← hxm]
      exact mem_slices (hxe ▸ hxD)
  rw [crossings_eq_of_closed hclosed S _ a]
  have hsum : ∑ C ∈ A, crossings S a (ext 2 (filling C)) =
      ∑ C ∈ A ∩ A', crossings S a (ext 2 (filling C)) :=
    (sum_subset inter_subset_left fun C hC hC' => by
      have hC1 : C ∈ A \ A' := mem_sdiff.2 ⟨hC, fun h => hC' (mem_inter.2 ⟨hC, h⟩)⟩
      obtain ⟨h1, h3⟩ := h.cluster hC
      exact (isFilling_filling h1 (h3.trans hℓ)).2 S a hS fun m _ => haC C hC1 m).symm
  have hsum' : ∑ C ∈ A', crossings S a (ext 2 (filling C)) =
      ∑ C ∈ A ∩ A', crossings S a (ext 2 (filling C)) :=
    (sum_subset inter_subset_right fun C hC hC' => by
      have hC1 : C ∈ A' \ A := mem_sdiff.2 ⟨hC, fun h => hC' (mem_inter.2 ⟨h, hC⟩)⟩
      obtain ⟨h1, h3⟩ := h'.cluster hC
      exact (isFilling_filling h1 (h3.trans hℓ)).2 S a hS fun m _ => haC' C hC1 m).symm
  have hsingle :
      crossings S a (ext 2 (Pi.single (q, ⟨{i, j}, hT⟩) 1 : Cell n L 2 → ZMod 2)) = 0 := by
    rw [crossings_apply]
    refine sum_eq_zero fun p _ => ?_
    split_ifs with hp
    · rw [ext_of_card _ _ hS, Pi.single_apply]
      refine ite_eq_right fun h3 => ?_
      obtain ⟨m, hm⟩ := card_pos.1 (by omega : 0 < S.card)
      exact haq m ((hp m hm).symm.trans (congrFun (congrArg Prod.fst h3) m))
    · rfl
  have hdec : ∀ x : Cell n L 2 → ZMod 2, crossings S a (ext 2 (residual x)) =
      crossings S a (ext 2 x) +
        ∑ C ∈ clusters (bdMatrix n L 0) (syndrome x), crossings S a (ext 2 (filling C)) :=
    fun x => by rw [residual, map_add, map_add, decode, map_sum, map_sum]; rfl
  rw [map_add, map_add, hdec, hdec, ← hA, ← hA', hsum, hsum', he', map_add, map_add, hsingle,
    add_zero]
  exact CharTwo.add_self_eq_zero _

/-- **One flip between small states keeps the class.** If every cluster of violated edges
has fewer than `ℓ < L` edges before and after one face is flipped, the residual errors
differ by a boundary of cubes. For `ℓ ≤ 4` such states have no violated edge at all, because a
nonempty closed set of fewer than `L` edges has at least four; the statement has content from
`ℓ = 5`, `L = 6` on. -/
theorem residual_flip {ℓ : ℕ} (hℓ : ℓ < L) {e : Cell n L 2 → ZMod 2} {f : Cell n L 2}
    (h : SmallClusters ℓ e) (h' : SmallClusters ℓ (e + Pi.single f 1)) :
    ∃ b, bdMatrix n L 2 *ᵥ b = residual e + residual (e + Pi.single f 1) := by
  have hL : 2 ≤ L := by
    have h1 := h ∅ (empty_subset _) (undetected_iff_sum.2 fun r => by simp)
      fun T hT hne _ => absurd (subset_empty.1 hT) hne.ne_empty
    rw [card_empty] at h1
    omega
  obtain ⟨q, T, hT⟩ := f
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hT
  have hsyn : ∀ x, x ∈ syndrome (e + Pi.single (q, ⟨{i, j}, hT⟩) 1) ↔
      (bdMatrix n L 1 *ᵥ e) x + bdMatrix n L 1 x (q, ⟨{i, j}, hT⟩) ≠ 0 := fun x => by
    rw [syndrome, mem_binSupp, mulVec_add, mulVec_single_one]; rfl
  have hoff : ∀ x ∉ faceEdges q i j,
      x ∈ syndrome (e + Pi.single (q, ⟨{i, j}, hT⟩) 1) ↔ x ∈ syndrome e := fun x hx => by
    rw [hsyn, bdMatrix_face_of_notMem hij hT hx, add_zero, syndrome, mem_binSupp]
  have hon : ∀ x ∈ faceEdges q i j,
      x ∈ syndrome (e + Pi.single (q, ⟨{i, j}, hT⟩) 1) ↔ x ∉ syndrome e := fun x hx => by
    rw [hsyn, bdMatrix_face_of_mem hL hij hT hx, syndrome, mem_binSupp]
    generalize (bdMatrix n L 1 *ᵥ e) x = y
    revert y; decide
  by_cases h2 : TwoOf (edgeAt q i ∈ syndrome e) (edgeAt (update q j (q j + 1)) i ∈ syndrome e)
      (edgeAt q j ∈ syndrome e) (edgeAt (update q i (q i + 1)) j ∈ syndrome e)
  · exact residual_flip_aux hL hℓ hij hT rfl h h' h2 hoff
  · have h3 := twoOf_not h2
    rw [← hon _ (by simp [faceEdges]), ← hon _ (by simp [faceEdges]),
      ← hon _ (by simp [faceEdges]), ← hon _ (by simp [faceEdges])] at h3
    obtain ⟨b, hb⟩ := residual_flip_aux hL hℓ hij hT (e' := e) (by
      rw [add_assoc]
      have h4 : (Pi.single (q, ⟨{i, j}, hT⟩) 1 + Pi.single (q, ⟨{i, j}, hT⟩) 1 :
          Cell n L 2 → ZMod 2) = 0 := funext fun _ => CharTwo.add_self_eq_zero _
      rw [h4, add_zero]) h' h h3 fun x hx => (hoff x hx).symm
    exact ⟨b, by rw [hb, add_comm]⟩

end TorusCells

/-! ### The four-dimensional toric code -/

namespace FourDToric

open TorusCells

/-- The edges of the lattice: `Z`-type checks. -/
abbrev Edge (L : ℕ) := Cell 4 L 1

/-- The faces of the lattice: qubits. -/
abbrev Face (L : ℕ) := Cell 4 L 2

/-- The cubes of the lattice: `X`-type checks. -/
abbrev Cube (L : ℕ) := Cell 4 L 3

/-- **The four-dimensional toric code.** The qubits are the faces of the `L⁴` torus. The
`X`-type check of a cube acts on its faces, the `Z`-type check of an edge on the faces that
contain it. -/
def code (L : ℕ) [NeZero L] : CSSCode (Cube L) (Edge L) (Face L) where
  HX := (bdMatrix 4 L 2)ᵀ
  HZ := bdMatrix 4 L 1
  orthogonal := by rw [← transpose_mul, bdMatrix_mul_bdMatrix, transpose_zero]

variable {L : ℕ} [NeZero L]

/-- Every check acts on at most six qubits and every qubit lies in at most four checks of
each type. -/
theorem code_degrees :
    (∀ e, (univ.filter fun f => (code L).HZ e f ≠ 0).card ≤ 6) ∧
    (∀ c, (univ.filter fun f => (code L).HX c f ≠ 0).card ≤ 6) ∧
    (∀ f, (univ.filter fun e => (code L).HZ e f ≠ 0).card ≤ 4) ∧
    ∀ f, (univ.filter fun c => (code L).HX c f ≠ 0).card ≤ 4 :=
  ⟨fun e => card_row_bdMatrix_le (k := 1) e, fun c => card_col_bdMatrix_le (k' := 1) rfl c,
    fun f => card_col_bdMatrix_le (k' := 2) rfl f, fun f => card_row_bdMatrix_le (k := 2) f⟩

/-- The trivial `X`-type operators are the boundaries of sets of cubes. -/
theorem mem_rowSpace_HX {v : Face L → ZMod 2} :
    v ∈ CSSCode.rowSpace (code L).HX ↔ ∃ b, bdMatrix 4 L 2 *ᵥ b = v := by
  refine (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).trans (exists_congr fun b => ?_)
  rw [show ∑ c, b c • (code L).HX c = bdMatrix 4 L 2 *ᵥ b from ?_]
  funext f
  rw [Finset.sum_apply]
  exact sum_congr rfl fun c _ => mul_comm _ _

/-- The pairs of directions: one logical qubit for each of the six. -/
abbrev Pair := {S : Finset (Fin 4) // S.card = 2}

/-- A sum of flat tori through the origin, one for each pair of directions with `w S = 1`:
the logical operators of `X` type. -/
def flat (L : ℕ) (w : Pair → ZMod 2) : Face L → ZMod 2 := fun f =>
  if ∀ i ∉ f.2.1, f.1 i = 0 then w f.2 else 0

omit [NeZero L] in
private theorem flat_eq (w : Pair → ZMod 2) :
    flat L w = fun f => (plane (fun S => if h : S.card = 2 then w ⟨S, h⟩ else 0) :
      Chain 4 L) f.1 f.2.1 := by
  funext ⟨p, S, hS⟩
  simp [flat, plane, hS]

/-- Flat tori violate no check. -/
theorem HZ_mulVec_flat (w : Pair → ZMod 2) : (code L).HZ *ᵥ flat L w = 0 := by
  change bdMatrix 4 L 1 *ᵥ _ = 0
  rw [flat_eq, bdMatrix_mulVec_res, bd_plane]; rfl

private theorem crossings_flat (w : Pair → ZMod 2) (S : Pair) (a : Fin 4 → ZMod L) :
    crossings S.1 a (ext 2 (flat L w)) = w S := by
  have h := crossings_plane (fun S => if h : S.card = 2 then w ⟨S, h⟩ else 0) S.1 a
  rw [dite_eq_left S.2] at h
  refine Eq.trans ?_ h
  rw [crossings_apply, crossings_apply, flat_eq]
  exact sum_congr rfl fun p _ => by rw [ext_of_card _ _ S.2]

/-- **The `64` classes of `X` type.** Every `X`-type operator that violates no check is, up to
stabilizers, exactly one of the `2 ^ 6` sums of flat tori. -/
theorem existsUnique_flat {c : Face L → ZMod 2} (hc : (code L).HZ *ᵥ c = 0) :
    ∃! w, c + flat L w ∈ CSSCode.rowSpace (code L).HX := by
  have hc' : ∀ w, bdMatrix 4 L 1 *ᵥ (c + flat L w) = 0 := fun w => by
    have h1 := HZ_mulVec_flat (L := L) w
    change bdMatrix 4 L 1 *ᵥ c = 0 at hc
    change bdMatrix 4 L 1 *ᵥ flat L w = 0 at h1
    rw [mulVec_add, hc, h1, add_zero]
  have h : ∀ w, c + flat L w ∈ CSSCode.rowSpace (code L).HX ↔
      w = fun S => crossings S.1 (fun _ => 0) (ext 2 c) := fun w => by
    rw [mem_rowSpace_HX, exists_bdMatrix_mulVec_eq_iff (hc' w) fun _ => 0]
    simp only [map_add]
    constructor
    · intro h
      funext S
      have h1 := h S.1 S.2
      rw [crossings_flat] at h1
      exact (CharTwo.add_eq_zero.1 h1).symm
    · rintro rfl S hS
      rw [crossings_flat _ ⟨S, hS⟩]
      exact CharTwo.add_self_eq_zero _
  exact ⟨_, (h _).2 rfl, fun w hw => (h w).1 hw⟩

/-! ### The two error types -/

/-- The duality on faces. -/
def dualFace : Equiv.Perm (Face L) := dualCell rfl

/-- The cube dual to an edge. -/
def dualEdge : Edge L ≃ Cube L := dualCell rfl

/-- The syndrome of a `Z`-type error is the syndrome of an `X`-type error on the dual
lattice. -/
theorem HX_mulVec_dual (e : Face L → ZMod 2) :
    ((code L).HX *ᵥ e) ∘ dualEdge = (code L).HZ *ᵥ (e ∘ dualFace) := by
  funext r
  refine (Equiv.sum_comp dualFace _).symm.trans (sum_congr rfl fun f _ => ?_)
  exact congrArg (· * e (dualFace f)) (bdMatrix_dual (k := 1) (k' := 2) rfl rfl r f)

/-- Duality exchanges the two types of trivial operators. -/
theorem mem_rowSpace_HZ {v : Face L → ZMod 2} :
    v ∈ CSSCode.rowSpace (code L).HZ ↔ v ∘ dualFace ∈ CSSCode.rowSpace (code L).HX := by
  have hinv : ∀ f : Face L, dualFace (dualFace f) = f := dualFace.left_inv
  have key : ∀ b : Edge L → ZMod 2, (∑ e, b e • (code L).HZ e) ∘ dualFace =
      bdMatrix 4 L 2 *ᵥ (b ∘ dualEdge.symm) := fun b => by
    funext f
    rw [Function.comp_apply, Finset.sum_apply]
    refine Eq.trans (sum_congr rfl fun r _ => ?_) (Equiv.sum_comp dualEdge _)
    have h1 : bdMatrix 4 L 2 (dualFace (dualFace f)) (dualEdge r) = bdMatrix 4 L 1 r (dualFace f) :=
      bdMatrix_dual (k := 1) (k' := 2) rfl rfl r (dualFace f)
    rw [hinv] at h1
    change b r * bdMatrix 4 L 1 r (dualFace f) =
      bdMatrix 4 L 2 f (dualEdge r) * b (dualEdge.symm (dualEdge r))
    rw [h1, Equiv.symm_apply_apply, mul_comm]
  have hinj : ∀ u u' : Face L → ZMod 2, u ∘ dualFace = u' ∘ dualFace → u = u' := fun u u' h =>
    dualFace.surjective.injective_comp_right h
  rw [mem_rowSpace_HX]
  refine (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).trans ?_
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, (key b).symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨b ∘ dualEdge, hinj _ _ ?_⟩
    rw [key, ← hb]
    congr 1
    funext c
    simp

/-- The decoder for `Z`-type errors: the decoder for `X`-type errors on the dual lattice. -/
def decodeZ (s : Cube L → ZMod 2) : Face L → ZMod 2 := decode (s ∘ dualEdge) ∘ dualFace

/-- After the correction of a `Z`-type error the same class is left as on the dual lattice. -/
theorem decodeZ_mem_iff (e z : Face L → ZMod 2) :
    e + decodeZ ((code L).HX *ᵥ e) + z ∈ CSSCode.rowSpace (code L).HZ ↔
      TorusCells.residual (e ∘ dualFace) + z ∘ dualFace ∈ CSSCode.rowSpace (code L).HX := by
  have hinv : ∀ f : Face L, dualFace (dualFace f) = f := dualFace.left_inv
  rw [mem_rowSpace_HZ]
  have h : (e + decodeZ ((code L).HX *ᵥ e) + z) ∘ dualFace =
      TorusCells.residual (e ∘ dualFace) + z ∘ dualFace := by
    funext f
    simp only [decodeZ, HX_mulVec_dual, Function.comp_apply, Pi.add_apply, hinv,
      TorusCells.residual]
    rfl
  rw [h]

end FourDToric

end SKEFTHawking.FaultTolerance
