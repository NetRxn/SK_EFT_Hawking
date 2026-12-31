/-
Minimum-weight decoding of a binary check matrix, and the clusters behind its
failures.

The checks are the rows of `H : Matrix ρ ι (ZMod 2)` and `W` is the submodule
of trivial operators, the row space of the other check matrix of a CSS code. An
error `e` has syndrome `H *ᵥ e`; the decoder returns a correction of smallest
weight with that syndrome; the outcome is wrong when `e` plus the correction,
which has zero syndrome, is not in `W`.

`exists_cluster`: a wrong outcome comes with a vertex set of the qubit graph
that is connected, has at least `d` elements, and carries errors on at least
half of them. Here `d` bounds from below the weight of every zero-syndrome
vector outside `W`, and two qubits are adjacent when a check contains both.
-/

import SKEFTHawking.FaultTolerance.ConnectedSetCount

namespace SKEFTHawking.FaultTolerance

open Finset Matrix

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of positions where a binary vector is nonzero. -/
def binSupp (e : ι → ZMod 2) : Finset ι := univ.filter fun i => e i ≠ 0

omit [DecidableEq ι] in
@[simp] theorem mem_binSupp {e : ι → ZMod 2} {i : ι} : i ∈ binSupp e ↔ e i ≠ 0 := by
  simp [binSupp]

/-- Two qubits are adjacent when they are distinct and share a check. -/
def qubitGraph (H : Matrix ρ ι (ZMod 2)) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ r, H r i ≠ 0 ∧ H r j ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `D` maps the syndrome of every error to a correction with the same syndrome
and at most the weight of the error. -/
def IsMinWeightDecoder (H : Matrix ρ ι (ZMod 2)) (D : (ρ → ZMod 2) → ι → ZMod 2) : Prop :=
  ∀ e : ι → ZMod 2, H *ᵥ D (H *ᵥ e) = H *ᵥ e ∧ (binSupp (D (H *ᵥ e))).card ≤ (binSupp e).card

omit [DecidableEq ι] in
/-- A minimum-weight decoder exists for every check matrix. -/
theorem exists_isMinWeightDecoder (H : Matrix ρ ι (ZMod 2)) :
    ∃ D, IsMinWeightDecoder H D := by
  classical
  have key : ∀ s : ρ → ZMod 2, ∃ c : ι → ZMod 2, ∀ e : ι → ZMod 2, H *ᵥ e = s →
      H *ᵥ c = s ∧ (binSupp c).card ≤ (binSupp e).card := by
    intro s
    by_cases hs : ∃ e : ι → ZMod 2, H *ᵥ e = s
    · obtain ⟨c, hc, hmin⟩ := exists_min_image
        (univ.filter fun e : ι → ZMod 2 => H *ᵥ e = s) (fun e => (binSupp e).card)
        (by obtain ⟨e, he⟩ := hs; exact ⟨e, by simpa using he⟩)
      exact ⟨c, fun e he => ⟨by simpa using hc, hmin e (by simpa using he)⟩⟩
    · exact ⟨0, fun e he => absurd ⟨e, he⟩ hs⟩
  choose D hD using key
  exact ⟨D, fun e => hD _ e rfl⟩

/-- The part of a vector on the set `K`. -/
def restr (K : Finset ι) (c : ι → ZMod 2) : ι → ZMod 2 := fun i => if i ∈ K then c i else 0

omit [Fintype ι] in
theorem restr_add_restr_sdiff {K T : Finset ι} (h : T ⊆ K) (c : ι → ZMod 2) :
    restr T c + restr (K \ T) c = restr K c := by
  funext i
  by_cases h1 : i ∈ T
  · simp [restr, h1, h h1]
  · by_cases h2 : i ∈ K <;> simp [restr, h1, h2]

/-- If no check meets both `T` and `K \ T`, each part of a zero-syndrome vector
has zero syndrome. -/
theorem mulVec_restr_eq_zero {H : Matrix ρ ι (ZMod 2)} {K T : Finset ι} (h : T ⊆ K)
    (hcut : ∀ a ∈ T, ∀ u ∈ K \ T, ¬(qubitGraph H).Adj a u) {c : ι → ZMod 2}
    (hc : H *ᵥ restr K c = 0) : H *ᵥ restr T c = 0 := by
  funext r
  by_cases hr : ∃ a ∈ T, H r a ≠ 0
  · obtain ⟨a, ha, hra⟩ := hr
    have hz : (H *ᵥ restr (K \ T) c) r = 0 := by
      refine sum_eq_zero fun u _ => ?_
      by_cases hu : u ∈ K \ T
      · have hne : a ≠ u := by rintro rfl; exact (mem_sdiff.1 hu).2 ha
        have : H r u = 0 := by
          by_contra hru
          exact hcut a ha u hu ⟨hne, r, hra, hru⟩
        simp [this]
      · simp [restr, hu]
    have h1 := congrFun hc r
    rw [← restr_add_restr_sdiff h c, mulVec_add, Pi.add_apply, hz, add_zero] at h1
    exact h1
  · push Not at hr
    refine sum_eq_zero fun u _ => ?_
    by_cases hu : u ∈ T
    · simp [hr u hu]
    · simp [restr, hu]

/-- A zero-syndrome vector outside `W` has a part on a set without a cut that
is still a zero-syndrome vector outside `W`. -/
theorem exists_noCut_part {H : Matrix ρ ι (ZMod 2)} {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {c : ι → ZMod 2} (hc : H *ᵥ c = 0) (hW : c ∉ W) :
    ∃ K ⊆ binSupp c, NoCut (qubitGraph H) K ∧ H *ᵥ restr K c = 0 ∧ restr K c ∉ W := by
  classical
  have hself : restr (binSupp c) c = c := by
    funext i
    by_cases h : c i = 0 <;> simp [restr, h]
  obtain ⟨K, hK, hmin⟩ := exists_min_image
    ((binSupp c).powerset.filter fun K => H *ᵥ restr K c = 0 ∧ restr K c ∉ W) card
    ⟨binSupp c, by simp [hself, hc, hW]⟩
  simp only [mem_filter, mem_powerset] at hK hmin
  obtain ⟨hKc, hK0, hKW⟩ := hK
  refine ⟨K, hKc, fun T hTK hT hne => ?_, hK0, hKW⟩
  by_contra hcut
  push Not at hcut
  have h1 := mulVec_restr_eq_zero hTK hcut hK0
  have h2 : H *ᵥ restr (K \ T) c = 0 := by
    have := hK0
    rwa [← restr_add_restr_sdiff hTK c, mulVec_add, h1, zero_add] at this
  have hlt : T.card < K.card := card_lt_card (hTK.ssubset_of_ne hne)
  have hpos := hT.card_pos
  have hsd := card_sdiff_of_subset hTK
  by_cases hTW : restr T c ∈ W
  · have hUW : restr (K \ T) c ∉ W := fun hU =>
      hKW (restr_add_restr_sdiff hTK c ▸ W.add_mem hTW hU)
    have := hmin (K \ T) ⟨sdiff_subset.trans hKc, h2, hUW⟩
    omega
  · have := hmin T ⟨hTK.trans hKc, h1, hTW⟩
    omega

/-- On a set where the residual has zero syndrome, a correction of smallest
weight has at most as many entries as the error. -/
theorem card_correction_le {H : Matrix ρ ι (ZMod 2)} {D : (ρ → ZMod 2) → ι → ZMod 2}
    (hD : IsMinWeightDecoder H D) (e : ι → ZMod 2) {K : Finset ι}
    (hK : H *ᵥ restr K (e + D (H *ᵥ e)) = 0) :
    (binSupp (D (H *ᵥ e)) ∩ K).card ≤ (binSupp e ∩ K).card := by
  set c := D (H *ᵥ e) with hcdef
  -- replacing the correction by the error on `K` keeps the syndrome
  set c' := c + restr K (e + c) with hc'
  have hsyn : H *ᵥ c' = H *ᵥ e := by rw [hc', mulVec_add, hK, add_zero, (hD e).1]
  have hle : (binSupp c).card ≤ (binSupp c').card := by
    have := (hD c').2
    rwa [hsyn] at this
  have hon : binSupp c' ∩ K = binSupp e ∩ K := by
    ext i
    by_cases hi : i ∈ K
    · have : c' i = e i := by
        simp only [hc', Pi.add_apply, restr, hi, ↓reduceIte]
        rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
      simp [hi, this]
    · simp [hi]
  have hoff : binSupp c' \ K = binSupp c \ K := by
    ext i
    by_cases hi : i ∈ K
    · simp [hi]
    · simp [hi, hc', restr]
  have h1 := card_inter_add_card_sdiff (binSupp c) K
  have h2 := card_inter_add_card_sdiff (binSupp c') K
  rw [hon, hoff] at h2
  omega

omit [DecidableEq ι] in
/-- An error and its minimum-weight correction add up to a vector with zero syndrome. -/
theorem mulVec_residual_eq_zero {H : Matrix ρ ι (ZMod 2)} {D : (ρ → ZMod 2) → ι → ZMod 2}
    (hD : IsMinWeightDecoder H D) (e : ι → ZMod 2) : H *ᵥ (e + D (H *ᵥ e)) = 0 := by
  rw [mulVec_add, (hD e).1]
  funext r
  exact CharTwo.add_self_eq_zero _

/-- The part of a vector on a subset of its support has that subset as support. -/
theorem binSupp_restr {c : ι → ZMod 2} {K : Finset ι} (h : K ⊆ binSupp c) :
    binSupp (restr K c) = K := by
  ext i
  by_cases hi : i ∈ K
  · simpa [restr, hi] using mem_binSupp.1 (h hi)
  · simp [restr, hi]

/-- If the residual is nonzero on all of `K` and its part on `K` has zero
syndrome, the error is nonzero on at least half of `K`. -/
theorem card_le_two_mul_error {H : Matrix ρ ι (ZMod 2)} {D : (ρ → ZMod 2) → ι → ZMod 2}
    (hD : IsMinWeightDecoder H D) {e : ι → ZMod 2} {K : Finset ι}
    (hKc : K ⊆ binSupp (e + D (H *ᵥ e))) (hK0 : H *ᵥ restr K (e + D (H *ᵥ e)) = 0) :
    K.card ≤ 2 * (binSupp e ∩ K).card := by
  have hle := card_correction_le hD e hK0
  have hcover : K ⊆ (binSupp e ∩ K) ∪ (binSupp (D (H *ᵥ e)) ∩ K) := fun i hi => by
    have hne := mem_binSupp.1 (hKc hi)
    rw [mem_union, mem_inter, mem_inter, mem_binSupp, mem_binSupp]
    by_contra hcon
    push Not at hcon
    have h1 : e i = 0 := by by_contra h; exact hcon.1 h hi
    have h2 : D (H *ᵥ e) i = 0 := by by_contra h; exact hcon.2 h hi
    exact hne (by simp [h1, h2])
  have := (card_le_card hcover).trans (card_union_le _ _)
  omega

/-- **Clusters behind a wrong outcome.** If minimum-weight decoding of the
error `e` leaves a residual outside `W`, some connected set of at least `d`
qubits has errors on at least half of them. -/
theorem exists_cluster {H : Matrix ρ ι (ZMod 2)} {W : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D) {e : ι → ZMod 2}
    (he : e + D (H *ᵥ e) ∉ W) :
    ∃ K : Finset ι, NoCut (qubitGraph H) K ∧ K.Nonempty ∧ d ≤ K.card ∧
      K.card ≤ 2 * (binSupp e ∩ K).card := by
  obtain ⟨K, hKc, hcut, hK0, hKW⟩ := exists_noCut_part (mulVec_residual_eq_zero hD e) he
  refine ⟨K, hcut, ?_, binSupp_restr hKc ▸ hd _ hK0 hKW, card_le_two_mul_error hD hKc hK0⟩
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  refine hKW ?_
  convert W.zero_mem
  funext i; simp [restr]

end SKEFTHawking.FaultTolerance
