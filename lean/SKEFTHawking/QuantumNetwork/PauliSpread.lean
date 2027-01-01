import SKEFTHawking.QuantumNetwork.ShallowCircuitOrder

/-!
# Error probability of a sum of independent steps on a finite group

Let `G` be a finite commutative group and let `p j` be probability laws on `G`, one for each step
`j`. The law of the sum of independent steps is `sumLaw p`, the iterated convolution
(`sumLaw_zero`, `sumLaw_succ`). With `ε(p) = 1 - p 0` (`lawError`):

* `ε(sumLaw p) ≤ 1 - ∏ (1 - ε_j)` (`lawError_sumLaw_le`). If all `ε_j < 1`, equality holds
  exactly when no nonempty choice of nonzero support elements, at most one from each step, sums to
  zero (`lawError_sumLaw_eq_iff`).
* `(1 - ∏ (1 - 2 ε_j)) / 2 ≤ ε(sumLaw p)` when at most two of the `ε_j` exceed `1/2`
  (`le_lawError_sumLaw`). For two steps there is no condition
  (`lawError_lawConv_mem_Icc`). With three large `ε_j` it can fail
  (`exists_three_steps_lawError_lt`).

On an elementary abelian `2`-group, which is a vector space over `ZMod 2`, the upper bound is
attained by steps supported on `{0, g j}` with linearly independent `g j`
(`lawError_sumLaw_eq_of_linearIndependent`), in particular by `2 N` steps on `(ZMod 2) ^ (2 N)`
(`lawError_sumLaw_basis`). Conversely, if it is attained and all `0 < ε_j < 1`, any choice of
nonzero support elements is linearly independent
(`linearIndependent_of_lawError_sumLaw_eq`), so the number of steps is at most the dimension
(`card_le_finrank_of_lawError_sumLaw_eq`).

## Transfer to Pauli channels

The `N`-qubit Pauli strings up to phases form the group `(ZMod 2) ^ (2 N)`. A Pauli channel is a
probability law on this group, the composition of Pauli channels is the convolution of the laws
(`krausMap_pauliStringKraus_comp` in `PauliChain.lean`), and the diamond distance to the identity
(half the diamond norm of the difference) is the weight `ε` outside the identity string
(`diamondDistGen_pauliChain_eq` in `PauliChain.lean`). The statements in this file are about laws on
`G` only.

`PauliChain.lean` already has, for chains of Pauli channels, the two-step bounds
(`pauliError_conv_mem_Icc`), the upper bound (`diamondDistGen_pauliChain_le`) and the lower bound
when all `ε_j ≤ 1/2` (`le_diamondDistGen_pauliChain`), and the same two product bounds for Clifford
circuits with Pauli noise (`diamondDistGen_noisyCircuit_le`, `le_diamondDistGen_noisyCircuit`). New
here compared with that file are the lower bound with at most two large errors, the exact criterion
for attaining the upper bound, its attainment by `2 N` independent steps, the bound on the number of
steps by the dimension, and the setting of general finite commutative groups.

`PauliSpreadChannel.lean` identifies the two settings (`pauliBitLaw_pauliChainLaw`) and transfers
the new statements to channels:

* at most two large errors: `le_diamondDistGen_pauliChain_of_countP_le_two` and, for Clifford
  circuits, `le_diamondDistGen_noisyCircuit_of_countP_le_two`;
* attainment by `2 N` steps: `diamondDistGen_singleQubitXZ_chain`;
* at most `2 N` steps: `length_le_of_diamondDistGen_pauliChain_eq` and
  `length_le_of_diamondDistGen_noisyCircuit_eq`;
* the exact criterion: `diamondDistGen_pauliChain_eq_iff`.

The facts are elementary and no novelty is claimed.
-/

namespace SKEFTHawking.QuantumNetwork

open ShallowCircuitOrder

section Laws

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- The weight outside zero of a law, `ε(p) = 1 - p 0`. -/
def lawError (p : G → ℝ) : ℝ := 1 - p 0

/-- The convolution `(p ∗ q)(u) = ∑ s, p s * q (u - s)`. If `x + x = 0` in `G`, then
`u - s = s + u` (`lawConv_eq_sum_add`). -/
def lawConv (p q : G → ℝ) (u : G) : ℝ := ∑ s, p s * q (u - s)

/-- On an elementary abelian `2`-group the convolution is `∑ s, p s * q (s + u)`. -/
theorem lawConv_eq_sum_add [Module (ZMod 2) G] (p q : G → ℝ) (u : G) :
    lawConv p q u = ∑ s, p s * q (s + u) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ZModModule.sub_eq_add, add_comm]

variable [DecidableEq G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The law of the sum of independent steps with laws `p j`: the weight of `u` is the sum of
`∏ j, p j (s j)` over all tuples `s` with `∑ j, s j = u`. It does not depend on an order of the
steps. For steps indexed by `Fin n` it is the iterated convolution (`sumLaw_zero`,
`sumLaw_succ`). -/
def sumLaw (p : ι → G → ℝ) (u : G) : ℝ :=
  ∑ s : ι → G, if ∑ j, s j = u then ∏ j, p j (s j) else 0

/-- With no step the sum is zero. -/
theorem sumLaw_zero (p : Fin 0 → G → ℝ) : sumLaw p = Pi.single 0 1 := by
  funext u
  simp [sumLaw, Pi.single_apply, eq_comm]

/-- Adding a first step is a convolution, so `sumLaw p = p 0 ∗ (p 1 ∗ ⋯)`. -/
theorem sumLaw_succ {n : ℕ} (p : Fin (n + 1) → G → ℝ) :
    sumLaw p = lawConv (p 0) (sumLaw fun j : Fin n => p j.succ) := by
  funext u
  simp only [sumLaw, lawConv, Finset.mul_sum]
  rw [← (Fin.consEquiv fun _ => G).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s _ => ?_
  simp [Fin.consEquiv, Fin.sum_univ_succ, Fin.prod_univ_succ, eq_sub_iff_add_eq, add_comm]

/-! ### Basic facts -/

/-- The sum of independent steps has a probability law. -/
theorem isLaw_sumLaw {p : ι → G → ℝ} (hp : ∀ j, IsLaw (p j)) : IsLaw (sumLaw p) := by
  refine ⟨fun u => Finset.sum_nonneg fun s _ => ?_, ?_⟩
  · split_ifs
    · exact Finset.prod_nonneg fun j _ => (hp j).nonneg _
    · exact le_rfl
  · simp only [sumLaw]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun j _ => (hp j).sum_eq_one

/-- Splitting off the step `i`: replace it by the step that stays at zero. -/
private theorem sumLaw_split (p : ι → G → ℝ) (i : ι) (u : G) :
    sumLaw p u = ∑ g, p i g * sumLaw (Function.update p i (Pi.single 0 1)) (u - g) := by
  have h1 : ∀ g, sumLaw (Function.update p i (Pi.single 0 1)) (u - g)
      = ∑ s : ι → G, if ∑ j, s j = u then
          (if s i = g then 1 else 0) * ∏ j ∈ Finset.univ.erase i, p j (s j) else 0 := by
    intro g
    rw [sumLaw, ← (Equiv.subRight (Pi.single i g : ι → G)).sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : ∑ j, (Equiv.subRight (Pi.single i g : ι → G)) s j = ∑ j, s j - g := by
      simp [Finset.sum_sub_distrib]
    rw [hs]
    simp only [sub_left_inj]
    refine if_congr Iff.rfl ?_ rfl
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [Pi.single_apply, sub_eq_zero]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hj', Pi.single_eq_of_ne hj']
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm, sumLaw]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp
  · simp

private theorem sumLaw_const_single :
    sumLaw (fun _ : ι => (Pi.single 0 1 : G → ℝ)) = Pi.single 0 1 := by
  funext u
  rw [sumLaw, Finset.sum_eq_single (0 : ι → G)]
  · simp [Pi.single_apply, eq_comm]
  · intro s _ hs
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj _), ite_self]
  · simp

private theorem isLaw_single : IsLaw (Pi.single 0 1 : G → ℝ) :=
  ⟨fun u => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩

/-! ### The lower bound -/

/-- For two laws, the weight at zero of `∑ g, p g * q (-g)` is at most
`p 0 * q 0 + (1 - p 0) * (1 - q 0)`. -/
private theorem sum_mul_neg_le {p q : G → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    ∑ g, p g * q (0 - g) ≤ p 0 * q 0 + (1 - p 0) * (1 - q 0) := by
  have hps : ∑ g ∈ Finset.univ.erase (0 : G), p g = 1 - p 0 := by
    rw [← hp.sum_eq_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G))]
    ring
  have hqs : ∀ g ≠ (0 : G), q g ≤ 1 - q 0 := by
    intro g hg
    have h := Finset.add_le_sum (fun i _ => hq.nonneg i) (Finset.mem_univ g)
      (Finset.mem_univ (0 : G)) hg
    rw [hq.sum_eq_one] at h
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G)), sub_zero, ← hps, Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun g hg => ?_)
  exact mul_le_mul_of_nonneg_left
    (hqs _ (by rw [zero_sub]; exact neg_ne_zero.mpr (Finset.ne_of_mem_erase hg))) (hp.nonneg g)

/-- **Two steps.** For any two laws on a finite commutative group,
`(1 - (1 - 2 ε₁)(1 - 2 ε₂)) / 2 ≤ ε(p ∗ q) ≤ 1 - (1 - ε₁)(1 - ε₂)`, without a condition on the
size of `ε₁` and `ε₂`. -/
theorem lawError_lawConv_mem_Icc {p q : G → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    lawError (lawConv p q) ∈
      Set.Icc ((1 - (1 - 2 * lawError p) * (1 - 2 * lawError q)) / 2)
        (1 - (1 - lawError p) * (1 - lawError q)) := by
  have h1 := sum_mul_neg_le hp hq
  have h2 := Finset.single_le_sum (f := fun g => p g * q (0 - g))
    (fun g _ => mul_nonneg (hp.nonneg g) (hq.nonneg _)) (Finset.mem_univ (0 : G))
  simp only [sub_zero] at h2
  constructor <;> simp only [lawError, lawConv] <;> nlinarith

/-- **Lower bound for many steps.** If at most two of the steps have `ε_j > 1/2`, then
`(1 - ∏ (1 - 2 ε_j)) / 2 ≤ ε(sumLaw p)`. The position of the large steps does not matter. With
three large steps the bound can fail (`exists_three_steps_lawError_lt`). -/
theorem le_lawError_sumLaw {p : ι → G → ℝ} (hp : ∀ j, IsLaw (p j))
    (hlarge : (Finset.univ.filter fun j => 1 / 2 < lawError (p j)).card ≤ 2) :
    (1 - ∏ j, (1 - 2 * lawError (p j))) / 2 ≤ lawError (sumLaw p) := by
  -- keep the steps in `S` and replace the others by the step that stays at zero
  let P : Finset ι → ι → G → ℝ := fun S j => if j ∈ S then p j else Pi.single 0 1
  have hP : ∀ S j, IsLaw (P S j) := fun S j => by
    by_cases h : j ∈ S
    · simpa [P, h] using hp j
    · simpa [P, h] using (isLaw_single (G := G))
  have hup : ∀ S i, i ∉ S → Function.update (P (insert i S)) i (Pi.single 0 1) = P S := by
    intro S i hi
    funext j
    by_cases h : j = i
    · subst h; simp [P, hi]
    · simp [P, h]
  have hempty : sumLaw (P ∅) = Pi.single 0 1 := by
    simpa [P] using (sumLaw_const_single (G := G) (ι := ι))
  have hsingle : ∀ i, sumLaw (P {i}) 0 = p i 0 := by
    intro i
    rw [sumLaw_split _ i]
    have h := hup ∅ i (Finset.notMem_empty i)
    rw [insert_empty_eq] at h
    rw [h, hempty]
    simp [P, Pi.single_apply]
  have hstep : ∀ S i, i ∉ S → sumLaw (P (insert i S)) 0
      ≤ p i 0 * sumLaw (P S) 0 + (1 - p i 0) * (1 - sumLaw (P S) 0) := by
    intro S i hi
    rw [sumLaw_split _ i, hup S i hi]
    have h : P (insert i S) i = p i := by simp [P]
    rw [h]
    exact sum_mul_neg_le (hp i) (isLaw_sumLaw (hP S))
  -- the large steps first
  set B := Finset.univ.filter fun j => 1 / 2 < lawError (p j) with hB
  have hbase : 2 * sumLaw (P B) 0 - 1 ≤ ∏ j ∈ B, (1 - 2 * lawError (p j)) := by
    rcases Nat.lt_or_ge B.card 1 with h0 | h0
    · rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0), hempty]
      norm_num
    rcases Nat.lt_or_ge B.card 2 with h1 | h1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (le_antisymm (Nat.le_of_lt_succ h1) h0)
      rw [hi, hsingle, Finset.prod_singleton, lawError]
      linarith
    · obtain ⟨i, k, hik, hi⟩ := Finset.card_eq_two.mp (le_antisymm hlarge h1)
      have h := hstep {k} i (by simpa using hik)
      rw [hsingle] at h
      rw [hi, Finset.prod_pair hik]
      simp only [lawError]
      linarith
  have hind : ∀ T : Finset ι, (∀ j ∈ T, j ∉ B) →
      2 * sumLaw (P (T ∪ B)) 0 - 1 ≤ ∏ j ∈ T ∪ B, (1 - 2 * lawError (p j)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using hbase
    | insert i T hi ih =>
      intro hT
      have hiB := hT i (Finset.mem_insert_self i T)
      have hi' : i ∉ T ∪ B := by simp [hi, hiB]
      have hsmall : 0 ≤ 1 - 2 * lawError (p i) := by
        simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiB
        linarith
      have h := hstep (T ∪ B) i hi'
      have h2 := mul_le_mul_of_nonneg_left
        (ih fun j hj => hT j (Finset.mem_insert_of_mem hj)) hsmall
      rw [Finset.insert_union, Finset.prod_insert hi']
      refine le_trans ?_ h2
      simp only [lawError]
      linarith
  have h := hind Bᶜ fun j hj => Finset.mem_compl.mp hj
  have hall : P (Bᶜ ∪ B) = p := by
    rw [Finset.union_comm, Finset.union_compl]
    funext j
    simp [P]
  rw [hall, Finset.union_comm, Finset.union_compl] at h
  rw [lawError]
  linarith

/-! ### The upper bound and when it is attained -/

private theorem sumLaw_zero_eq_add (p : ι → G → ℝ) :
    sumLaw p 0 = ∏ j, p j 0 + ∑ s ∈ Finset.univ.erase (0 : ι → G),
      if ∑ j, s j = 0 then ∏ j, p j (s j) else 0 := by
  rw [sumLaw, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ι → G))]
  simp

/-- **Upper bound.** `ε(sumLaw p) ≤ 1 - ∏ (1 - ε_j)`: the sum is zero at least when every step is
zero. -/
theorem lawError_sumLaw_le {p : ι → G → ℝ} (hp : ∀ j u, 0 ≤ p j u) :
    lawError (sumLaw p) ≤ 1 - ∏ j, (1 - lawError (p j)) := by
  have h : 0 ≤ ∑ s ∈ Finset.univ.erase (0 : ι → G),
      if ∑ j, s j = 0 then ∏ j, p j (s j) else 0 := by
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs
    · exact Finset.prod_nonneg fun j _ => hp j _
    · exact le_rfl
  simp only [lawError, sub_sub_cancel]
  rw [sumLaw_zero_eq_add]
  linarith

/-- The upper bound is attained exactly when every nonzero tuple with sum zero has weight zero. -/
private theorem lawError_sumLaw_eq_iff_tuple {p : ι → G → ℝ} (hp : ∀ j u, 0 ≤ p j u) :
    lawError (sumLaw p) = 1 - ∏ j, (1 - lawError (p j))
      ↔ ∀ s : ι → G, s ≠ 0 → ∑ j, s j = 0 → ∏ j, p j (s j) = 0 := by
  have hnn : ∀ s ∈ Finset.univ.erase (0 : ι → G),
      0 ≤ if ∑ j, s j = 0 then ∏ j, p j (s j) else 0 := by
    intro s _
    split_ifs
    · exact Finset.prod_nonneg fun j _ => hp j _
    · exact le_rfl
  have h0 := Finset.sum_eq_zero_iff_of_nonneg hnn
  simp only [lawError, sub_sub_cancel, sub_right_inj]
  rw [sumLaw_zero_eq_add, add_eq_left, h0]
  constructor
  · intro h s hs hsum
    have := h s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
    rwa [ite_eq_left hsum] at this
  · intro h s hs
    split_ifs with hsum
    · exact h s (Finset.ne_of_mem_erase hs) hsum
    · rfl

/-- **When the upper bound is attained.** If every step is zero with positive probability, then
`ε(sumLaw p) = 1 - ∏ (1 - ε_j)` holds exactly when no nonempty set `S` of steps and choice of
nonzero elements `g j` of positive weight for `j ∈ S` satisfy `∑ j ∈ S, g j = 0`. The hypothesis
`0 < p j 0` is needed only for the direction from left to right: on the Pauli labels of one qubit,
the three steps certain `X`, certain `X`, certain `Z` attain the bound (both sides are `1`) although
`X + X = 0`. -/
theorem lawError_sumLaw_eq_iff {p : ι → G → ℝ} (hp : ∀ j u, 0 ≤ p j u) (h0 : ∀ j, 0 < p j 0) :
    lawError (sumLaw p) = 1 - ∏ j, (1 - lawError (p j))
      ↔ ∀ (S : Finset ι) (g : ι → G), S.Nonempty → (∀ j ∈ S, g j ≠ 0 ∧ 0 < p j (g j)) →
          ∑ j ∈ S, g j ≠ 0 := by
  rw [lawError_sumLaw_eq_iff_tuple hp]
  constructor
  · intro h S g hS hg hsum
    obtain ⟨i, hi⟩ := hS
    have hne : (fun j => if j ∈ S then g j else 0) ≠ 0 := by
      intro hz
      have := congrFun hz i
      simp only [hi, ite_true, Pi.zero_apply] at this
      exact (hg i hi).1 this
    have hz := h _ hne (by simpa [Finset.sum_ite_mem] using hsum)
    refine absurd hz (Finset.prod_pos fun j _ => ?_).ne'
    by_cases hj : j ∈ S
    · simpa [hj] using (hg j hj).2
    · simpa [hj] using h0 j
  · intro h s hs hsum
    by_contra hne
    have hpos : ∀ j, 0 < p j (s j) := fun j =>
      lt_of_le_of_ne (hp j _) (Ne.symm (Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ j)))
    refine h (Finset.univ.filter fun j => s j ≠ 0) s ?_ ?_ ?_
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
      exact ⟨j, by simpa using hj⟩
    · intro j hj
      exact ⟨(Finset.mem_filter.mp hj).2, hpos j⟩
    · rw [Finset.sum_filter_ne_zero, hsum]

end Laws

/-! ### Elementary abelian `2`-groups -/

section ElementaryTwo

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem zmod_two_eq_one {c : ZMod 2} (h : c ≠ 0) : c = 1 := by
  revert h
  revert c
  decide

/-- **The upper bound is attained by independent directions.** If step `j` is supported on
`{0, g j}` and the `g j` are linearly independent over `ZMod 2`, then
`ε(sumLaw p) = 1 - ∏ (1 - ε_j)`. -/
theorem lawError_sumLaw_eq_of_linearIndependent {p : ι → G → ℝ} (hp : ∀ j u, 0 ≤ p j u)
    {g : ι → G} (hsupp : ∀ j u, u ≠ 0 → u ≠ g j → p j u = 0) (hg : LinearIndependent (ZMod 2) g) :
    lawError (sumLaw p) = 1 - ∏ j, (1 - lawError (p j)) := by
  rw [lawError_sumLaw_eq_iff_tuple hp]
  intro s hs hsum
  by_contra hne
  have hmem : ∀ j, s j = 0 ∨ s j = g j := by
    intro j
    by_contra hj
    rw [not_or] at hj
    exact Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ j) (hsupp j _ hj.1 hj.2)
  have hc : ∀ j, (if s j = 0 then (0 : ZMod 2) else 1) • g j = s j := by
    intro j
    by_cases h : s j = 0
    · simp [h]
    · rw [ite_eq_right h, one_smul, (hmem j).resolve_left h]
  have h := Fintype.linearIndependent_iff.mp hg (fun j => if s j = 0 then 0 else 1)
    (by simp only [hc, hsum])
  refine hs (funext fun j => ?_)
  by_contra hj
  have hj' : ¬s j = 0 := hj
  exact one_ne_zero ((ite_eq_right hj').symm.trans (h j))

/-- **Converse.** If the upper bound is attained, every step is zero with positive probability, and
`g j` is a nonzero element of positive weight for step `j`, then the `g j` are linearly
independent over `ZMod 2`: no nonempty subset of them sums to zero. -/
theorem linearIndependent_of_lawError_sumLaw_eq {p : ι → G → ℝ} (hp : ∀ j u, 0 ≤ p j u)
    (h0 : ∀ j, 0 < p j 0) (heq : lawError (sumLaw p) = 1 - ∏ j, (1 - lawError (p j)))
    {g : ι → G} (hg : ∀ j, g j ≠ 0 ∧ 0 < p j (g j)) : LinearIndependent (ZMod 2) g := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  rw [not_forall] at hne
  obtain ⟨i, hi⟩ := hne
  refine (lawError_sumLaw_eq_iff hp h0).mp heq (Finset.univ.filter fun j => c j ≠ 0) g
    ⟨i, by simpa using hi⟩ (fun j _ => hg j) ?_
  rw [← hc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : c j = 0
  · simp [hj]
  · simp [zmod_two_eq_one hj]

/-- If the upper bound is attained by laws with `0 < ε_j < 1`, then the number of steps is at most
the dimension of `G` over `ZMod 2`. For `N`-qubit Pauli labels this is `2 N`. -/
theorem card_le_finrank_of_lawError_sumLaw_eq {p : ι → G → ℝ} (hp : ∀ j, IsLaw (p j))
    (hε : ∀ j, 0 < lawError (p j) ∧ lawError (p j) < 1)
    (heq : lawError (sumLaw p) = 1 - ∏ j, (1 - lawError (p j))) :
    Fintype.card ι ≤ Module.finrank (ZMod 2) G := by
  have hex : ∀ j, ∃ g, g ≠ 0 ∧ 0 < p j g := by
    intro j
    by_contra hne
    push Not at hne
    have h : ∑ u, p j u = p j 0 :=
      Finset.sum_eq_single 0 (fun u _ hu => le_antisymm (hne u hu) ((hp j).nonneg u)) (by simp)
    have h1 := (hε j).1
    rw [lawError, ← h, (hp j).sum_eq_one] at h1
    linarith
  choose g hg using hex
  exact (linearIndependent_of_lawError_sumLaw_eq (fun j => (hp j).nonneg)
    (fun j => by have := (hε j).2; rw [lawError] at this; linarith) heq hg).fintype_card_le_finrank

/-- The law of a step that is `g` with probability `e` and zero otherwise. -/
def twoPointLaw (g : G) (e : ℝ) (u : G) : ℝ :=
  (if u = 0 then 1 - e else 0) + if u = g then e else 0

omit [Module (ZMod 2) G] in
/-- `twoPointLaw g e` is a probability law for `0 ≤ e ≤ 1`. -/
theorem isLaw_twoPointLaw (g : G) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    IsLaw (twoPointLaw g e) := by
  refine ⟨fun u => ?_, ?_⟩
  · unfold twoPointLaw
    have := sub_nonneg.mpr he1
    positivity
  · simp [twoPointLaw, Finset.sum_add_distrib]

omit [Fintype G] [Module (ZMod 2) G] in
/-- For `g ≠ 0` the weight of `twoPointLaw g e` outside zero is `e`. -/
theorem lawError_twoPointLaw {g : G} (hg : g ≠ 0) (e : ℝ) : lawError (twoPointLaw g e) = e := by
  simp [lawError, twoPointLaw, hg.symm]

/-- **`2 N` steps attain the upper bound on `(ZMod 2) ^ (2 N)`.** Step `j` adds the `j`-th basis
vector with probability `e j`. Then `ε(sumLaw) = 1 - ∏ (1 - e j)`. For `N`-qubit Pauli labels the
steps are `X` or `Z` errors on single qubits. -/
theorem lawError_sumLaw_basis (N : ℕ) {e : Fin (2 * N) → ℝ} (he0 : ∀ j, 0 ≤ e j)
    (he1 : ∀ j, e j ≤ 1) :
    lawError (sumLaw fun j => twoPointLaw (Pi.single j 1 : Fin (2 * N) → ZMod 2) (e j))
      = 1 - ∏ j, (1 - e j) := by
  rw [lawError_sumLaw_eq_of_linearIndependent
    (fun j => (isLaw_twoPointLaw _ (he0 j) (he1 j)).nonneg)
    (g := fun j => Pi.single j 1)
    (fun j u hu hu' => by simp [twoPointLaw, hu, hu'])
    (Pi.linearIndependent_single_one (Fin (2 * N)) (ZMod 2))]
  refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  rw [lawError_twoPointLaw (by simp)]

/-- **Three large steps can violate the lower bound.** On `(ZMod 2) ^ 2`, the Pauli labels of one
qubit, take the steps `X`, `Y = X + Z` and `Z`, each with probability `e`, for `3/4 < e ≤ 1`. The
error of the sum is `1 - (1 - e)³ - e³`, which is smaller than `(1 - (1 - 2 e)³) / 2`. For `e = 1`
the sum `X + Y + Z` is zero with certainty, and the lower bound would be `1`. -/
theorem exists_three_steps_lawError_lt {e : ℝ} (he : 3 / 4 < e) (he1 : e ≤ 1) :
    ∃ p : Fin 3 → ZMod 2 × ZMod 2 → ℝ, (∀ j, IsLaw (p j)) ∧ (∀ j, lawError (p j) = e)
      ∧ lawError (sumLaw p) = 1 - (1 - e) ^ 3 - e ^ 3
      ∧ lawError (sumLaw p) < (1 - ∏ j, (1 - 2 * lawError (p j))) / 2 := by
  have hne : ∀ j, (![(1, 0), (1, 1), (0, 1)] : Fin 3 → ZMod 2 × ZMod 2) j ≠ 0 := by decide
  have hval : lawError (sumLaw fun j =>
      twoPointLaw ((![(1, 0), (1, 1), (0, 1)] : Fin 3 → ZMod 2 × ZMod 2) j) e)
      = 1 - (1 - e) ^ 3 - e ^ 3 := by
    have hsum : ∀ f : ZMod 2 × ZMod 2 → ℝ,
        ∑ x, f x = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
      intro f
      rw [Fintype.sum_prod_type]
      exact (Fin.sum_univ_two _).trans
        (congrArg₂ _ (Fin.sum_univ_two _) (Fin.sum_univ_two _))
    rw [lawError, sumLaw_succ, lawConv, hsum]
    simp only [sumLaw_succ, sumLaw_zero, lawConv, hsum, twoPointLaw, Pi.single_apply]
    simp (decide := true)
    ring
  refine ⟨fun j => twoPointLaw ((![(1, 0), (1, 1), (0, 1)] : Fin 3 → ZMod 2 × ZMod 2) j) e,
    fun j => isLaw_twoPointLaw _ (by linarith) he1, fun j => lawError_twoPointLaw (hne j) e,
    hval, ?_⟩
  rw [hval]
  simp only [lawError_twoPointLaw (hne _), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  nlinarith [mul_pos (pow_pos (by linarith : (0 : ℝ) < e) 2) (by linarith : 0 < 4 * e - 3)]

end ElementaryTwo

end SKEFTHawking.QuantumNetwork
