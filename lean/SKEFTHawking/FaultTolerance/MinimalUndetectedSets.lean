/-
Minimal undetected sets of a sparse binary check matrix, and their number.

A set of columns of `H : Matrix ρ ι (ZMod 2)` is undetected when every row has
an even number of nonzero entries in it, and minimal undetected when it is also
nonempty and no nonempty proper subset is undetected.

`card_minUndetected_le`: if every row has at most `w` nonzero entries, at most
`(w - 1) ^ (m - 1)` minimal undetected sets of size `m` contain a given column.
The number of rows through a column does not enter.

`exists_minUndetected_cluster`: a wrong outcome of minimum-weight decoding comes
with a minimal undetected set that has at least `d` elements and carries errors
on at least half of them. Minimal undetected sets have no cut in the qubit graph
(`MinUndetected.noCut`). Hence the theorem gives the conclusion of `exists_cluster`
(`exists_cluster_of_minUndetected`), and the count `card_noCut_le` applies to these
sets too (`card_minUndetected_le_choose`).

The count and its use for decoding are due to Dumer, Kovalev and Pryadko,
PRL 115, 050502 (arXiv:1412.6172); nothing here is claimed as new.

Not covered: no noise threshold is stated here. `RowWeightThreshold` has those for hidden
errors, and `FlaggedLossThreshold` those for single columns that are flagged as lost. A
circuit version in which a flag marks a whole fault location with several columns is
not covered and needs its own count: this one is for the plain columns of one
fixed matrix.
-/

import SKEFTHawking.FaultTolerance.MinWeightClusters

namespace SKEFTHawking.FaultTolerance

open Finset Matrix

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator vector of `K` has zero syndrome. See `undetected_iff_even` for
the form with row intersections. -/
def Undetected (H : Matrix ρ ι (ZMod 2)) (K : Finset ι) : Prop := H *ᵥ restr K 1 = 0

/-- A nonempty undetected set without a smaller nonempty undetected subset. -/
def MinUndetected (H : Matrix ρ ι (ZMod 2)) (K : Finset ι) : Prop :=
  K.Nonempty ∧ Undetected H K ∧ ∀ T ⊆ K, T.Nonempty → Undetected H T → T = K

/-- A set is undetected when the entries of every row over it add up to zero. -/
theorem undetected_iff_sum {H : Matrix ρ ι (ZMod 2)} {K : Finset ι} :
    Undetected H K ↔ ∀ r, ∑ i ∈ K, H r i = 0 := by
  simp [Undetected, funext_iff, mulVec, dotProduct, restr]

/-- A set is undetected when every row has an even number of nonzero entries in it. -/
theorem undetected_iff_even {H : Matrix ρ ι (ZMod 2)} {K : Finset ι} :
    Undetected H K ↔ ∀ r, Even (K.filter fun i => H r i ≠ 0).card := by
  rw [undetected_iff_sum]
  refine forall_congr' fun r => ?_
  have h : ∑ i ∈ K, H r i = ((K.filter fun i => H r i ≠ 0).card : ZMod 2) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    generalize H r i = x
    revert x; decide
  rw [h, ZMod.natCast_eq_zero_iff_even]

/-- Removing an undetected subset from an undetected set leaves an undetected set. -/
theorem Undetected.sdiff {H : Matrix ρ ι (ZMod 2)} {K T : Finset ι} (hK : Undetected H K)
    (hT : Undetected H T) (h : T ⊆ K) : Undetected H (K \ T) := by
  unfold Undetected at *
  rwa [← restr_add_restr_sdiff h, mulVec_add, hT, zero_add] at hK

/-! ### The count -/

/-- The search step, iterated. Let `S` be nonempty with `S.card + n = m`. If
`S` lies properly in a minimal undetected set, some row `r` is violated by `S`,
and `r` depends on `S` only. Every minimal undetected `K ⊇ S` contains a further
column of the support of `r`, and at most `w - 1` columns of that support lie
outside `S`. -/
private theorem card_extending_le {H : Matrix ρ ι (ZMod 2)} {w m : ℕ}
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) (n : ℕ) :
    ∀ S : Finset ι, S.Nonempty → S.card + n = m → ∀ 𝒮 : Finset (Finset ι),
      (∀ K ∈ 𝒮, S ⊆ K ∧ K.card = m ∧ MinUndetected H K) → 𝒮.card ≤ (w - 1) ^ n := by
  induction n with
  | zero =>
    intro S _ hn 𝒮 h𝒮
    have hS : ∀ K ∈ 𝒮, S = K := fun K hK =>
      eq_of_subset_of_card_le (h𝒮 K hK).1 (by have := (h𝒮 K hK).2.1; omega)
    rw [pow_zero, card_le_one]
    exact fun K hK L hL => (hS K hK).symm.trans (hS L hL)
  | succ n ih =>
    intro S hS hn 𝒮 h𝒮
    obtain rfl | ⟨K₀, hK₀⟩ := 𝒮.eq_empty_or_nonempty
    · simp
    -- a row violated by `S`
    obtain ⟨r, hr⟩ : ∃ r, ∑ i ∈ S, H r i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨hSK, hcard, -, -, hmin⟩ := h𝒮 K₀ hK₀
      have := hmin S hSK hS (undetected_iff_sum.2 hcon)
      rw [← this] at hcard
      omega
    -- the columns of that row outside `S`
    let N : Finset ι := (univ.filter fun i => H r i ≠ 0) \ S
    have hN : N.card ≤ w - 1 := by
      obtain ⟨a, haS, ha⟩ := exists_ne_zero_of_sum_ne_zero hr
      have hsub : N ⊆ (univ.filter fun i => H r i ≠ 0).erase a := fun j hj => by
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
        exact mem_erase.2 ⟨by rintro rfl; exact h2 haS, h1⟩
      refine (card_le_card hsub).trans ?_
      rw [card_erase_of_mem (by simpa using ha)]
      exact Nat.sub_le_sub_right (hrow r) 1
    have hcover : 𝒮 ⊆ N.biUnion fun j => 𝒮.filter fun K => j ∈ K := by
      intro K hK
      obtain ⟨hSK, -, -, hK0, -⟩ := h𝒮 K hK
      obtain ⟨j, hjK, hjS, hj⟩ : ∃ j ∈ K, j ∉ S ∧ H r j ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hr ((sum_subset hSK hcon).trans (undetected_iff_sum.1 hK0 r))
      exact mem_biUnion.2 ⟨j, mem_sdiff.2 ⟨by simpa using hj, hjS⟩, mem_filter.2 ⟨hK, hjK⟩⟩
    calc 𝒮.card ≤ N.card * (w - 1) ^ n :=
          (card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ fun j hj =>
            ih (insert j S) (insert_nonempty _ _)
              (by rw [card_insert_of_notMem (mem_sdiff.1 hj).2]; omega) _ fun K hK => by
                obtain ⟨hK, hjK⟩ := mem_filter.1 hK
                exact ⟨insert_subset hjK (h𝒮 K hK).1, (h𝒮 K hK).2⟩)
      _ ≤ (w - 1) * (w - 1) ^ n := Nat.mul_le_mul_right _ hN
      _ = (w - 1) ^ (n + 1) := (pow_succ' _ _).symm

/-- **Number of minimal undetected sets.** If every row of `H` has at most `w`
nonzero entries, at most `(w - 1) ^ (m - 1)` minimal undetected sets of size `m`
contain the column `i` (Dumer, Kovalev and Pryadko, arXiv:1412.6172). The subtraction
is truncated: for `w = 0` the matrix is zero and the bound is the one for `w = 1`. -/
theorem card_minUndetected_le {H : Matrix ρ ι (ZMod 2)} {w m : ℕ}
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) (i : ι) (𝒮 : Finset (Finset ι))
    (h𝒮 : ∀ K ∈ 𝒮, i ∈ K ∧ K.card = m ∧ MinUndetected H K) :
    𝒮.card ≤ (w - 1) ^ (m - 1) := by
  obtain rfl | ⟨K₀, hK₀⟩ := 𝒮.eq_empty_or_nonempty
  · simp
  have hm : 0 < m := (h𝒮 K₀ hK₀).2.1 ▸ card_pos.2 ⟨i, (h𝒮 K₀ hK₀).1⟩
  exact card_extending_le hrow (m - 1) {i} (singleton_nonempty i)
    (by rw [card_singleton]; omega) 𝒮 fun K hK =>
      ⟨singleton_subset_iff.2 (h𝒮 K hK).1, (h𝒮 K hK).2⟩

/-! ### Decomposition -/

/-- A nonempty undetected set contains a minimal one. -/
theorem Undetected.exists_minUndetected_subset {H : Matrix ρ ι (ZMod 2)} {K : Finset ι}
    (hK : Undetected H K) (hne : K.Nonempty) : ∃ T ⊆ K, MinUndetected H T := by
  classical
  obtain ⟨T, hT, hmin⟩ := exists_min_image
    (K.powerset.filter fun T => T.Nonempty ∧ Undetected H T) card ⟨K, by simp [hne, hK]⟩
  simp only [mem_filter, mem_powerset] at hT hmin
  exact ⟨T, hT.1, hT.2.1, hT.2.2, fun U hU hUne hU0 =>
    eq_of_subset_of_card_le hU (hmin U ⟨hU.trans hT.1, hUne, hU0⟩)⟩

/-- Every undetected set is a disjoint union of minimal undetected sets. -/
theorem Undetected.exists_decomposition {H : Matrix ρ ι (ZMod 2)} {K : Finset ι}
    (hK : Undetected H K) :
    ∃ P : Finset (Finset ι), (∀ T ∈ P, MinUndetected H T) ∧
      (P : Set (Finset ι)).PairwiseDisjoint id ∧ P.biUnion id = K := by
  induction K using Finset.strongInduction with
  | H K ih =>
    obtain rfl | hne := K.eq_empty_or_nonempty
    · exact ⟨∅, by simp⟩
    obtain ⟨T, hTK, hT⟩ := hK.exists_minUndetected_subset hne
    obtain ⟨P, hP, hdisj, hU⟩ := ih (K \ T) (sdiff_ssubset hTK hT.1) (hK.sdiff hT.2.1 hTK)
    refine ⟨insert T P, ?_, ?_, ?_⟩
    · simpa [hT] using hP
    · rw [coe_insert]
      refine hdisj.insert fun U hU' _ => ?_
      have : U ⊆ K \ T := hU ▸ subset_biUnion_of_mem id hU'
      exact disjoint_sdiff.mono_right this
    · rw [biUnion_insert, hU, id, union_sdiff_of_subset hTK]

/-! ### The link to decoding -/

/-- A minimal undetected set has no cut in the qubit graph. -/
theorem MinUndetected.noCut {H : Matrix ρ ι (ZMod 2)} {K : Finset ι} (hK : MinUndetected H K) :
    NoCut (qubitGraph H) K := by
  intro T hTK hT hne
  by_contra hcut
  push Not at hcut
  exact hne (hK.2.2 T hTK hT (mulVec_restr_eq_zero hTK hcut hK.2.1))

/-- The count from the degree of the qubit graph, `card_noCut_le`, for minimal
undetected sets. It needs a bound on the degree and not on the row weight. -/
theorem card_minUndetected_le_choose {H : Matrix ρ ι (ZMod 2)} [DecidableRel (qubitGraph H).Adj]
    {k m : ℕ} (hdeg : ∀ i, (qubitGraph H).degree i ≤ k + 1) (i : ι) (𝒮 : Finset (Finset ι))
    (h𝒮 : ∀ K ∈ 𝒮, i ∈ K ∧ K.card = m ∧ MinUndetected H K) :
    𝒮.card ≤ (m * k + 1).choose (m - 1) :=
  card_noCut_le _ hdeg i 𝒮 fun K hK => ⟨(h𝒮 K hK).1, (h𝒮 K hK).2.1, (h𝒮 K hK).2.2.noCut⟩

/-- On a subset of its support a binary vector is the indicator of that subset. -/
theorem restr_eq_restr_one {c : ι → ZMod 2} {K : Finset ι} (h : K ⊆ binSupp c) :
    restr K c = restr K 1 := by
  funext i
  by_cases hi : i ∈ K
  · have h1 := mem_binSupp.1 (h hi)
    simp only [restr, hi, ↓reduceIte, Pi.one_apply]
    revert h1
    generalize c i = x
    revert x; decide
  · simp [restr, hi]

/-- A zero-syndrome vector outside `W` has a part on a minimal undetected set
that is still outside `W`. -/
theorem exists_minUndetected_part {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {c : ι → ZMod 2} (hc : H *ᵥ c = 0) (hW : c ∉ W) :
    ∃ K ⊆ binSupp c, MinUndetected H K ∧ restr K c ∉ W := by
  have hself : restr (binSupp c) c = c := by
    funext i
    by_cases h : c i = 0 <;> simp [restr, h]
  have h0 : Undetected H (binSupp c) := by
    rw [Undetected, ← restr_eq_restr_one subset_rfl, hself, hc]
  obtain ⟨P, hP, hdisj, hU⟩ := h0.exists_decomposition
  by_contra hcon
  push Not at hcon
  have hsum : c = ∑ T ∈ P, restr T c := by
    funext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ binSupp c
    · obtain ⟨T, hT, hiT⟩ := mem_biUnion.1 (hU ▸ hi)
      rw [sum_eq_single_of_mem T hT]
      · exact (ite_eq_left hiT).symm
      · intro U hU' hne
        exact ite_eq_right fun hiU => disjoint_left.1 (hdisj hU' hT hne) hiU hiT
    · have hi0 : c i = 0 := by simpa using hi
      simp [restr, hi0]
  refine hW (hsum ▸ W.sum_mem fun T hT => hcon T ?_ (hP T hT))
  exact hU ▸ subset_biUnion_of_mem id hT

/-- **Minimal undetected sets behind a wrong outcome.** If minimum-weight
decoding of the error `e` leaves a residual outside `W`, the residual is nonzero
at every column of some minimal undetected set `K` of at least `d` columns, its part on `K` is
outside `W`, and `e` is nonzero on at least half of `K`. By
`restr_eq_restr_one` that part is the indicator of `K`. -/
theorem exists_minUndetected_cluster {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D) {e : ι → ZMod 2}
    (he : e + D (H *ᵥ e) ∉ W) :
    ∃ K ⊆ binSupp (e + D (H *ᵥ e)), MinUndetected H K ∧ restr K (e + D (H *ᵥ e)) ∉ W ∧
      d ≤ K.card ∧ K.card ≤ 2 * (binSupp e ∩ K).card := by
  obtain ⟨K, hKc, hK, hKW⟩ := exists_minUndetected_part (mulVec_residual_eq_zero hD e) he
  have hK0 : H *ᵥ restr K (e + D (H *ᵥ e)) = 0 := by
    rw [restr_eq_restr_one hKc]; exact hK.2.1
  exact ⟨K, hKc, hK, hKW, binSupp_restr hKc ▸ hd _ hK0 hKW, card_le_two_mul_error hD hKc hK0⟩

/-- The statement of `exists_cluster`, obtained from `exists_minUndetected_cluster`:
the minimal undetected set is a nonempty set without a cut. -/
theorem exists_cluster_of_minUndetected {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D) {e : ι → ZMod 2}
    (he : e + D (H *ᵥ e) ∉ W) :
    ∃ K : Finset ι, NoCut (qubitGraph H) K ∧ K.Nonempty ∧ d ≤ K.card ∧
      K.card ≤ 2 * (binSupp e ∩ K).card := by
  obtain ⟨K, -, hK, -, hdK, hhalf⟩ := exists_minUndetected_cluster hd hD he
  exact ⟨K, hK.noCut, hK.1, hdK, hhalf⟩

/-! ### Controls -/

/-- Three checks of weight three on seven columns, arranged as a binary tree
with root `0`, children `1, 2` and leaves `3, 4` and `5, 6`. -/
def treeChecks : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![1, 1, 1, 0, 0, 0, 0;
     0, 1, 0, 1, 1, 0, 0;
     0, 0, 1, 0, 0, 1, 1]

/-- The bound of `card_minUndetected_le` is attained at `w = 3`, `m = 3`: four
minimal undetected triples contain the root of `treeChecks`. Attainment for
other `w` and `m` is not shown here. -/
theorem card_minUndetected_attained :
    (∀ r, (univ.filter fun i => treeChecks r i ≠ 0).card ≤ 3) ∧
    ∃ 𝒮 : Finset (Finset (Fin 7)),
      (∀ K ∈ 𝒮, 0 ∈ K ∧ K.card = 3 ∧ MinUndetected treeChecks K) ∧
      𝒮.card = (3 - 1) ^ (3 - 1) := by
  refine ⟨by decide, {{0, 1, 3}, {0, 1, 4}, {0, 2, 5}, {0, 2, 6}}, ?_, by decide⟩
  simp only [MinUndetected, undetected_iff_sum, forall_mem_insert, mem_singleton, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Three disjoint checks of weight two. -/
def pairChecks : Matrix (Fin 3) (Fin 6) (ZMod 2) :=
  !![1, 1, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 1, 1]

/-- Minimality is needed in `card_minUndetected_le`: for `pairChecks`, with
`w = 2` and `m = 4`, more than `(w - 1) ^ (m - 1)` undetected sets contain the
column `0`. -/
theorem card_undetected_exceeds :
    (∀ r, (univ.filter fun i => pairChecks r i ≠ 0).card ≤ 2) ∧
    ∃ 𝒮 : Finset (Finset (Fin 6)),
      (∀ K ∈ 𝒮, 0 ∈ K ∧ K.card = 4 ∧ Undetected pairChecks K) ∧
      (2 - 1) ^ (4 - 1) < 𝒮.card := by
  refine ⟨by decide, {{0, 1, 2, 3}, {0, 1, 4, 5}}, ?_, by decide⟩
  simp only [undetected_iff_sum]
  decide

end SKEFTHawking.FaultTolerance
