/-
Noise thresholds for flagged losses together with hidden errors.

Setting. Some columns are flagged, for example because the qubit was lost and the
loss was noticed. The decoder knows the set `A` of flagged columns and the syndrome.
It returns a correction with that syndrome which has as few corrected columns outside
`A` as possible (`IsFlagDecoder`); corrections on flagged columns are free. The noise is
`FlaggedStoch` at rates `q`, `p`: for disjoint finite sets `A'`, `B'` of columns,
`A'` is flagged and `B'` carries hidden errors with probability at most
`q^|A'| p^|B'|`. Independence is not assumed.

Meaning of failure. A lost qubit is replaced by a fresh one in an arbitrary state before the
syndrome is measured. For a maximally mixed state this is a uniformly random Pauli
error at a known place. Here the error `e` on flagged columns is arbitrary, and it may depend
on everything else. Failure is the event that the error plus the correction, flagged
columns included, is not a trivial operator.

Results. Every check has weight at most `w`, and `y = (w - 1) (q + 2 √p)`.

* `exists_minUndetected_cluster_flagged`: a wrong outcome comes with a minimal undetected
  set of at least `d` columns that has hidden errors on at least half of its unflagged
  columns.
* `measure_flaggedFailure_le_div`: for distance at least `d ≥ 1` and `y < 1` the failure
  probability is at most `(n / (d (w - 1))) y^d / (1 - y)` per check matrix. So `y < 1`
  is a threshold condition for families whose distance grows faster than `log n`.
  `measure_flaggedFailure_le`: every `d`, without the factor `1/d`.
* `measure_lossFailure_le_div`: no hidden errors. The condition is `q < 1 / (w - 1)`.
  `measure_hiddenFailure_le_div`: no flags. The bound is that of
  `measure_decodingFailure_le_of_sqrt_div`, with the condition `p < rowThreshold w`.
* `measure_repeated_flaggedFailure_le_div`: `T` faulty rounds and a perfect one for one check
  matrix, so for one error type, with flags on space-time locations, so that measured bits may be
  lost too. Here `w + 1` replaces `w - 1`.
* `CSSCode.measure_flaggedFailure_le_div`, `ToricCode.toric_measure_flaggedFailure_le_div`:
  both error types. For the toric code the prefactor is `(4/3) L` and `y = 3 (q + 2 √p)`.
  `ToricCode.exists_forall_toric_flaggedFailure_le`: the failure probability tends to zero.
* `FlaggedStoch.of_iIndepFun`, `flaggedStoch_independentLaw`: independent locations satisfy
  the joint law. Correlated laws that satisfy it are in `FlaggedNoise`.
* `separate_laws_not_flaggedStoch`: local stochastic flags at rate `q` and local stochastic hidden
  errors at rate `p` do not give the joint law, for `0 < q, p < 1`. The law used for this is in
  `separate_laws_joint_eq_min`, where both events happen at once with probability `min q p`.
  `separate_laws_break_bound`: then the bound of
  `measure_flaggedFailure_le_div` can fail too, here on five columns with `q = 1/10` and
  `p = 1/10000`. `FlaggedStoch.of_separate`: separate laws at the rates `q²` and `p²` are enough.
* `ToricCode.flagged_example`: the `3 × 3` torus with independent locations, `q = 1/30` and
  `p = 1/3600`. The failure probability is positive and at most `1/25`.

Method. Let `K` be a minimal undetected set of size `m` as above. Sum over its flagged part
`S`: there are at most `2^(m - |S|)` choices of half of the rest, so `K` is bad with probability
at most `∑_S q^|S| (2 √p)^(m - |S|) = (q + 2 √p)^m`. The sum over `K` is
`sum_minUndetected_le`, in which each set is counted once; this gives the factor `1/d`.

Limits. The rows are assumed to have weight at most some `w ≥ 2`, which also covers rows of
weight one. The rates are proved sufficient and are not claimed to be optimal. Except in
`measure_repeated_flaggedFailure_le_div` the syndrome is measured once and perfectly. Faults
inside the circuits that measure the checks are not covered: there a flag marks a location
with several possible faults, while here it marks one column. A leaked qubit that stays
in place and disturbs its checks is not covered either. Efficient decoding is not discussed, and no
statement about the rates of a device is made.

Source. The count of minimal undetected sets and its use for decoding are due to Dumer, Kovalev
and Pryadko, PRL 115, 050502 (arXiv:1412.6172). Nothing here is claimed as new.
-/

import SKEFTHawking.FaultTolerance.CSSTwoPhases
import SKEFTHawking.FaultTolerance.ToricRowWeightExample

namespace SKEFTHawking.FaultTolerance

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

/-! ### The noise -/

section Noise

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- **Joint law of flags and hidden errors** at rates `q` and `p`: for disjoint finite sets
`A` and `B` of locations, the probability that all of `A` is flagged and all of `B` has
hidden errors is at most `q ^ |A| * p ^ |B|`. The failure bounds of this file hold for every
choice of Pauli error on the flagged columns; coherent combinations are not modelled. -/
def FlaggedStoch (μ : Measure Ω) (flag hid : ι → Set Ω) (q p : ℝ≥0∞) : Prop :=
  ∀ A B : Finset ι, Disjoint A B →
    μ ((⋂ i ∈ A, flag i) ∩ ⋂ i ∈ B, hid i) ≤ q ^ A.card * p ^ B.card

variable {μ : Measure Ω} {flag hid : ι → Set Ω} {q p : ℝ≥0∞}

/-- The flags alone are local stochastic at rate `q`. -/
theorem FlaggedStoch.flags (h : FlaggedStoch μ flag hid q p) : LocalStoch μ flag q := fun R => by
  simpa using h R ∅ (disjoint_empty_right R)

/-- The hidden errors alone are local stochastic at rate `p`. -/
theorem FlaggedStoch.hidden (h : FlaggedStoch μ flag hid q p) : LocalStoch μ hid p := fun R => by
  simpa using h ∅ R (disjoint_empty_left R)

/-- The rates can be raised. -/
theorem FlaggedStoch.mono (h : FlaggedStoch μ flag hid q p) {q' p' : ℝ≥0∞} (hq : q ≤ q')
    (hp : p ≤ p') : FlaggedStoch μ flag hid q' p' := fun A B hAB =>
  (h A B hAB).trans (by gcongr)

/-- The law restricted to some of the locations. -/
theorem FlaggedStoch.comp_injective {κ : Type*} (h : FlaggedStoch μ flag hid q p) {f : κ → ι}
    (hf : Function.Injective f) : FlaggedStoch μ (flag ∘ f) (hid ∘ f) q p := fun A B hAB => by
  classical
  have h1 := h (A.image f) (B.image f) ((disjoint_image hf).2 hAB)
  rwa [set_biInter_finset_image, set_biInter_finset_image, card_image_of_injective _ hf,
    card_image_of_injective _ hf] at h1

/-- Local stochastic losses without hidden errors. -/
theorem FlaggedStoch.of_flag (h : LocalStoch μ flag q) : FlaggedStoch μ flag (fun _ => ∅) q 0 :=
  fun A B _ => by
    obtain rfl | ⟨i, hi⟩ := B.eq_empty_or_nonempty
    · simpa using h A
    · have h0 : (⋂ i ∈ B, (∅ : Set Ω)) = ∅ := Set.biInter_const (s := (B : Set ι)) ⟨i, hi⟩ _
      simp [h0]

/-- Local stochastic errors without flags. -/
theorem FlaggedStoch.of_hidden (h : LocalStoch μ hid p) : FlaggedStoch μ (fun _ => ∅) hid 0 p :=
  fun A B _ => by
    obtain rfl | ⟨i, hi⟩ := A.eq_empty_or_nonempty
    · simpa using h B
    · have h0 : (⋂ i ∈ A, (∅ : Set Ω)) = ∅ := Set.biInter_const (s := (A : Set ι)) ⟨i, hi⟩ _
      simp [h0]

/-- **Forgetting the flags.** The locations that are flagged or have a hidden error are local
stochastic at rate `q + p`. So a decoder that ignores the flags is covered by the theorems of
`RowWeightThreshold` at the rate `q + p`. -/
theorem FlaggedStoch.localStoch_union (h : FlaggedStoch μ flag hid q p) :
    LocalStoch μ (fun i => flag i ∪ hid i) (q + p) := fun R => by
  classical
  have hsub : (⋂ i ∈ R, (flag i ∪ hid i)) ⊆
      ⋃ S ∈ R.powerset, (⋂ i ∈ S, flag i) ∩ ⋂ i ∈ R \ S, hid i := fun ω hω => by
    simp only [Set.mem_iInter] at hω
    simp only [Set.mem_iUnion]
    refine ⟨R.filter fun i => ω ∈ flag i, by simp, ?_, ?_⟩ <;> simp only [Set.mem_iInter]
    · exact fun i hi => (mem_filter.1 hi).2
    · intro i hi
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
      exact (hω i h1).resolve_left fun h3 => h2 (mem_filter.2 ⟨h1, h3⟩)
  calc _ ≤ ∑ S ∈ R.powerset, μ ((⋂ i ∈ S, flag i) ∩ ⋂ i ∈ R \ S, hid i) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ S ∈ R.powerset, q ^ S.card * p ^ (R.card - S.card) := sum_le_sum fun S hS =>
        (h S (R \ S) disjoint_sdiff).trans_eq (by rw [card_sdiff_of_subset (mem_powerset.1 hS)])
    _ = _ := sum_pow_mul_eq_add_pow _ _ _

/-- **One set of locations.** The probability that, for some `S ⊆ K`, the locations of `S` are
flagged and at least half of `K \ S` has hidden errors, is at most `(q + 2 √p) ^ |K|`. -/
theorem FlaggedStoch.measure_half_le [DecidableEq ι] {q p : ℝ≥0}
    (h : FlaggedStoch μ flag hid q p) (hp : p ≤ 1) (K : Finset ι) :
    μ (⋃ S ∈ K.powerset, ⋃ R ∈ (K \ S).powersetCard (((K \ S).card + 1) / 2),
        (⋂ i ∈ S, flag i) ∩ ⋂ i ∈ R, hid i) ≤
      ((q + 2 * NNReal.sqrt p : ℝ≥0) : ℝ≥0∞) ^ K.card := by
  have hs1 : NNReal.sqrt p ≤ 1 := NNReal.sqrt_le_one.2 hp
  have hterm : ∀ S ∈ K.powerset,
      μ (⋃ R ∈ (K \ S).powersetCard (((K \ S).card + 1) / 2),
        (⋂ i ∈ S, flag i) ∩ ⋂ i ∈ R, hid i) ≤
      ((q ^ S.card * (2 * NNReal.sqrt p) ^ (K.card - S.card) : ℝ≥0) : ℝ≥0∞) := fun S hS => by
    rw [← card_sdiff_of_subset (mem_powerset.1 hS)]
    set j := (K \ S).card with hj
    have h1 : p ^ ((j + 1) / 2) ≤ NNReal.sqrt p ^ j := by
      calc p ^ ((j + 1) / 2) = NNReal.sqrt p ^ (2 * ((j + 1) / 2)) := by
            rw [pow_mul, NNReal.sq_sqrt]
        _ ≤ _ := pow_le_pow_of_le_one zero_le hs1 (by omega)
    have h2 : (j.choose ((j + 1) / 2) : ℝ≥0) ≤ 2 ^ j := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have h3 : (j.choose ((j + 1) / 2) : ℝ≥0) * (q ^ S.card * p ^ ((j + 1) / 2)) ≤
        q ^ S.card * (2 * NNReal.sqrt p) ^ j := by
      calc _ ≤ 2 ^ j * (q ^ S.card * NNReal.sqrt p ^ j) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    calc _ ≤ ∑ R ∈ (K \ S).powersetCard ((j + 1) / 2),
          μ ((⋂ i ∈ S, flag i) ∩ ⋂ i ∈ R, hid i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _R ∈ (K \ S).powersetCard ((j + 1) / 2),
          (q : ℝ≥0∞) ^ S.card * (p : ℝ≥0∞) ^ ((j + 1) / 2) := sum_le_sum fun R hR => by
            obtain ⟨hR1, hR2⟩ := mem_powersetCard.1 hR
            exact (h S R (disjoint_sdiff.mono_right hR1)).trans_eq (by rw [hR2])
      _ = (j.choose ((j + 1) / 2) : ℝ≥0∞) *
          ((q : ℝ≥0∞) ^ S.card * (p : ℝ≥0∞) ^ ((j + 1) / 2)) := by
            rw [sum_const, card_powersetCard, nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast h3
  calc _ ≤ ∑ S ∈ K.powerset,
        ((q ^ S.card * (2 * NNReal.sqrt p) ^ (K.card - S.card) : ℝ≥0) : ℝ≥0∞) :=
        (measure_biUnion_finset_le _ _).trans (sum_le_sum hterm)
    _ = _ := by rw [← ENNReal.ofNNReal_finsetSum, sum_pow_mul_eq_add_pow, ENNReal.coe_pow]

end Noise

/-! ### The decoder -/

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι]

/-- `D A` maps the syndrome of every error to a correction with the same syndrome and with at
most as many entries outside the flagged set `A` as the error has there. -/
def IsFlagDecoder (H : Matrix ρ ι (ZMod 2))
    (D : Finset ι → (ρ → ZMod 2) → ι → ZMod 2) : Prop :=
  ∀ (A : Finset ι) (e : ι → ZMod 2), H *ᵥ D A (H *ᵥ e) = H *ᵥ e ∧
    (binSupp (D A (H *ᵥ e)) \ A).card ≤ (binSupp e \ A).card

/-- Such a decoder exists for every check matrix. -/
theorem exists_isFlagDecoder (H : Matrix ρ ι (ZMod 2)) : ∃ D, IsFlagDecoder H D := by
  classical
  have key : ∀ (A : Finset ι) (s : ρ → ZMod 2), ∃ c : ι → ZMod 2, ∀ e : ι → ZMod 2, H *ᵥ e = s →
      H *ᵥ c = s ∧ (binSupp c \ A).card ≤ (binSupp e \ A).card := by
    intro A s
    by_cases hs : ∃ e : ι → ZMod 2, H *ᵥ e = s
    · obtain ⟨c, hc, hmin⟩ := exists_min_image
        (univ.filter fun e : ι → ZMod 2 => H *ᵥ e = s) (fun e => (binSupp e \ A).card)
        (by obtain ⟨e, he⟩ := hs; exact ⟨e, by simpa using he⟩)
      exact ⟨c, fun e he => ⟨by simpa using hc, hmin e (by simpa using he)⟩⟩
    · exact ⟨0, fun e he => absurd ⟨e, he⟩ hs⟩
  choose D hD using key
  exact ⟨D, fun A e => hD A _ e rfl⟩

/-- Without flags it is a minimum-weight decoder. -/
theorem IsFlagDecoder.isMinWeightDecoder {H : Matrix ρ ι (ZMod 2)}
    {D : Finset ι → (ρ → ZMod 2) → ι → ZMod 2} (hD : IsFlagDecoder H D) :
    IsMinWeightDecoder H (D ∅) := fun e => by simpa using hD ∅ e

/-- Every minimum-weight decoder is the part without flags of a flag decoder. -/
theorem IsMinWeightDecoder.exists_isFlagDecoder {H : Matrix ρ ι (ZMod 2)}
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D) :
    ∃ D', IsFlagDecoder H D' ∧ D' ∅ = D := by
  obtain ⟨D₀, hD₀⟩ := FaultTolerance.exists_isFlagDecoder H
  refine ⟨Function.update D₀ ∅ D, fun A e => ?_, by simp⟩
  by_cases hA : A = ∅
  · subst hA; simpa using hD e
  · simpa [hA] using hD₀ A e

/-- The error and its correction add up to a vector with zero syndrome. -/
theorem IsFlagDecoder.mulVec_residual {H : Matrix ρ ι (ZMod 2)}
    {D : Finset ι → (ρ → ZMod 2) → ι → ZMod 2} (hD : IsFlagDecoder H D) (A : Finset ι)
    (e : ι → ZMod 2) : H *ᵥ (e + D A (H *ᵥ e)) = 0 := by
  rw [mulVec_add, (hD A e).1]
  exact funext fun _ => CharTwo.add_self_eq_zero _

/-- **Half of the unflagged columns.** If the residual is nonzero on all of `K` and its part on
`K` has zero syndrome, the error is nonzero on at least half of the unflagged columns of
`K`. Nothing is said about the flagged ones. -/
theorem IsFlagDecoder.card_sdiff_le {H : Matrix ρ ι (ZMod 2)}
    {D : Finset ι → (ρ → ZMod 2) → ι → ZMod 2} (hD : IsFlagDecoder H D) {A : Finset ι}
    {e : ι → ZMod 2} {K : Finset ι} (hKc : K ⊆ binSupp (e + D A (H *ᵥ e)))
    (hK0 : H *ᵥ restr K (e + D A (H *ᵥ e)) = 0) :
    (K \ A).card ≤ 2 * ((binSupp e \ A) ∩ K).card := by
  set c := D A (H *ᵥ e) with hcdef
  -- replacing the correction by the error on `K` keeps the syndrome
  set c' := c + restr K (e + c) with hc'
  have hsyn : H *ᵥ c' = H *ᵥ e := by rw [hc', mulVec_add, hK0, add_zero, (hD A e).1]
  have hle : (binSupp c \ A).card ≤ (binSupp c' \ A).card := by
    have := (hD A c').2
    rwa [hsyn] at this
  have hon : ∀ i ∈ K, c' i = e i := fun i hi => by
    simp only [hc', Pi.add_apply, restr, hi, ↓reduceIte]
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have h1 := card_inter_add_card_sdiff (binSupp c \ A) K
  have h2 := card_inter_add_card_sdiff (binSupp c' \ A) K
  have h3 : (binSupp c' \ A) ∩ K = (binSupp e \ A) ∩ K := by
    ext i
    by_cases hi : i ∈ K
    · simp [hi, hon i hi]
    · simp [hi]
  have h4 : (binSupp c' \ A) \ K = (binSupp c \ A) \ K := by
    ext i
    by_cases hi : i ∈ K
    · simp [hi]
    · simp [hi, hc', restr]
  rw [h3, h4] at h2
  have hcover : K \ A ⊆ ((binSupp e \ A) ∩ K) ∪ ((binSupp c \ A) ∩ K) := fun i hi => by
    obtain ⟨hiK, hiA⟩ := mem_sdiff.1 hi
    have hne := mem_binSupp.1 (hKc hiK)
    by_contra hcon
    simp only [mem_union, mem_inter, mem_sdiff, mem_binSupp, hiK, hiA, not_false_eq_true, and_true,
      not_or, not_not] at hcon
    exact hne (by simp [hcon.1, hcon.2])
  have := (card_le_card hcover).trans (card_union_le _ _)
  omega

/-- **Minimal undetected sets behind a wrong outcome, with flags.** If decoding with the
flagged set `A` leaves a residual outside `W`, there is a minimal undetected set `K` of at
least `d` columns with errors on at least half of its unflagged columns. The set may
consist of flagged columns only. -/
theorem exists_minUndetected_cluster_flagged {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : Finset ι → (ρ → ZMod 2) → ι → ZMod 2} (hD : IsFlagDecoder H D) {A : Finset ι}
    {e : ι → ZMod 2} (he : e + D A (H *ᵥ e) ∉ W) :
    ∃ K, MinUndetected H K ∧ d ≤ K.card ∧ (K \ A).card ≤ 2 * ((binSupp e \ A) ∩ K).card := by
  obtain ⟨K, hKc, hK, hKW⟩ := exists_minUndetected_part (hD.mulVec_residual A e) he
  have hK0 : H *ᵥ restr K (e + D A (H *ᵥ e)) = 0 := by
    rw [restr_eq_restr_one hKc]; exact hK.2.1
  exact ⟨K, hK, binSupp_restr hKc ▸ hd _ hK0 hKW, hD.card_sdiff_le hKc hK0⟩

/-! ### One perfect measurement -/

section Threshold

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {flag hid : ι → Set Ω} {q p : ℝ≥0}

/-- **Failure probability with flagged losses and hidden errors.** Let every row of `H` have at
most `w ≥ 2` nonzero entries, and let every zero-syndrome vector outside `W` have weight at
least `d ≥ 1`. The columns `A ω` are flagged, the error `e ω` is arbitrary on them, and outside
them it is supported on hidden errors. If flags and hidden errors have the joint law
`FlaggedStoch` at rates `q`, `p` and `y = (w - 1) (q + 2 √p) < 1`, a decoder that uses the
flags leaves a residual outside `W` with probability at most
`(n / (d (w - 1))) y^d / (1 - y)`. -/
theorem measure_flaggedFailure_le_div {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ} (hw : 2 ≤ w)
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) (hd1 : 1 ≤ d)
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : Finset ι → (ρ → ZMod 2) → ι → ZMod 2} (hD : IsFlagDecoder H D)
    (hloc : FlaggedStoch μ flag hid q p) (hy : ((w : ℝ) - 1) * (q + 2 * √(p : ℝ)) < 1)
    {A : Ω → Finset ι} (hA : ∀ ω, ∀ i ∈ A ω, ω ∈ flag i)
    {e : Ω → ι → ZMod 2} (he : ∀ ω, ∀ i ∉ A ω, e ω i ≠ 0 → ω ∈ hid i) :
    μ {ω | e ω + D (A ω) (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / (d * ((w : ℝ) - 1)) *
        ((((w : ℝ) - 1) * (q + 2 * √(p : ℝ))) ^ d /
          (1 - ((w : ℝ) - 1) * (q + 2 * √(p : ℝ))))) := by
  classical
  have hw' : (1 : ℝ) ≤ (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hs0 := Real.sqrt_nonneg (p : ℝ)
  have hx0 : 0 ≤ (q : ℝ) + 2 * √(p : ℝ) := by positivity
  have hp1 : p ≤ 1 := by
    have h1 := (le_mul_of_one_le_left hx0 hw').trans_lt hy
    have h2 : √(p : ℝ) ≤ 1 := by linarith [q.coe_nonneg]
    exact_mod_cast Real.sqrt_le_one.1 h2
  let bad : Finset ι → Set Ω := fun K =>
    ⋃ S ∈ K.powerset, ⋃ R ∈ (K \ S).powersetCard (((K \ S).card + 1) / 2),
      (⋂ i ∈ S, flag i) ∩ ⋂ i ∈ R, hid i
  let F : Finset (Finset ι) := univ.filter fun K => MinUndetected H K ∧ d ≤ K.card
  have hsub : {ω | e ω + D (A ω) (H *ᵥ e ω) ∉ W} ⊆ ⋃ K ∈ F, bad K := fun ω hω => by
    obtain ⟨K, hK, hdK, hhalf⟩ := exists_minUndetected_cluster_flagged hd hD hω
    have hS : K \ (A ω ∩ K) = K \ A ω := by ext i; simp +contextual
    obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq
      (show ((K \ A ω).card + 1) / 2 ≤ ((binSupp (e ω) \ A ω) ∩ K).card by omega)
    simp only [bad, Set.mem_iUnion]
    refine ⟨K, mem_filter.2 ⟨mem_univ _, hK, hdK⟩, A ω ∩ K, mem_powerset.2 inter_subset_right, R,
      mem_powersetCard.2 ⟨fun i hi => ?_, by rw [hS, hRc]⟩, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := mem_inter.1 (hR hi)
      exact hS ▸ mem_sdiff.2 ⟨h2, (mem_sdiff.1 h1).2⟩
    · simp only [Set.mem_iInter]
      exact fun i hi => hA ω i (mem_inter.1 hi).1
    · simp only [Set.mem_iInter]
      intro i hi
      obtain ⟨h1, h2⟩ := mem_sdiff.1 (mem_inter.1 (hR hi)).1
      exact he ω i h2 (mem_binSupp.1 h1)
  have hx : ((q + 2 * NNReal.sqrt p : ℝ≥0) : ℝ) = q + 2 * √(p : ℝ) := by push_cast; rfl
  calc _ ≤ ∑ K ∈ F, μ (bad K) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ K ∈ F, ENNReal.ofReal (((q : ℝ) + 2 * √(p : ℝ)) ^ K.card) := sum_le_sum fun K _ =>
        (hloc.measure_half_le hp1 K).trans_eq (by
          rw [← hx, ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal])
    _ = ENNReal.ofReal (∑ K ∈ F, ((q : ℝ) + 2 * √(p : ℝ)) ^ K.card) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (sum_minUndetected_le hw hd1 hrow hx0 hy)

/-- **The bound for every `d`**, without the factor `1/d`. At `d = 0` it is at least
`n / (w - 1)`, so that it can be below one only for `n < w - 1`. -/
theorem measure_flaggedFailure_le {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ} (hw : 2 ≤ w)
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w)
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : Finset ι → (ρ → ZMod 2) → ι → ZMod 2} (hD : IsFlagDecoder H D)
    (hloc : FlaggedStoch μ flag hid q p) (hy : ((w : ℝ) - 1) * (q + 2 * √(p : ℝ)) < 1)
    {A : Ω → Finset ι} (hA : ∀ ω, ∀ i ∈ A ω, ω ∈ flag i)
    {e : Ω → ι → ZMod 2} (he : ∀ ω, ∀ i ∉ A ω, e ω i ≠ 0 → ω ∈ hid i) :
    μ {ω | e ω + D (A ω) (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / ((w : ℝ) - 1) *
        ((((w : ℝ) - 1) * (q + 2 * √(p : ℝ))) ^ d /
          (1 - ((w : ℝ) - 1) * (q + 2 * √(p : ℝ))))) := by
  have hw' : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  refine (measure_flaggedFailure_le_div hw hrow (le_max_right d 1) (fun c hc hW =>
    max_le (hd c hc hW) (card_pos.2 (ne_empty_iff_nonempty.1 fun h0 => hW ?_))) hD hloc hy hA
      he).trans (ENNReal.ofReal_le_ofReal
        (div_max_mul_geom_le (Nat.cast_nonneg _) hw' (by positivity) hy d))
  have hc0 : c = 0 := funext fun i => by
    by_contra hi
    exact notMem_empty i (h0 ▸ mem_binSupp.2 hi)
  exact hc0 ▸ W.zero_mem

/-- **Losses only.** If all errors are on flagged columns and the flags are local stochastic at
rate `q < 1 / (w - 1)`, the failure probability is at most
`(n / (d (w - 1))) ((w - 1) q)^d / (1 - (w - 1) q)`. -/
theorem measure_lossFailure_le_div {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ} (hw : 2 ≤ w)
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) (hd1 : 1 ≤ d)
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : Finset ι → (ρ → ZMod 2) → ι → ZMod 2} (hD : IsFlagDecoder H D)
    (hloc : LocalStoch μ flag q) (hq : (q : ℝ) < 1 / ((w : ℝ) - 1))
    {A : Ω → Finset ι} (hA : ∀ ω, ∀ i ∈ A ω, ω ∈ flag i)
    {e : Ω → ι → ZMod 2} (he : ∀ ω, ∀ i ∉ A ω, e ω i = 0) :
    μ {ω | e ω + D (A ω) (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / (d * ((w : ℝ) - 1)) *
        ((((w : ℝ) - 1) * q) ^ d / (1 - ((w : ℝ) - 1) * q))) := by
  have hw' : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hq' : ((w : ℝ) - 1) * q < 1 := by rwa [lt_div_iff₀' hw'] at hq
  simpa using measure_flaggedFailure_le_div (p := 0) hw hrow hd1 hd hD
    (by simpa using FlaggedStoch.of_flag hloc) (by simpa using hq') hA
    fun ω i hi hne => absurd (he ω i hi) hne

/-- **Hidden errors only (consistency check).** Without flags the bound with flags gives back the
bound of `measure_decodingFailure_le_of_sqrt_div`; the statement adds nothing to that theorem. By
`lt_rowThreshold_iff` the condition is `2 (w - 1) √p < 1`. -/
theorem measure_hiddenFailure_le_div {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ} (hw : 2 ≤ w)
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) (hd1 : 1 ≤ d)
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D)
    (hloc : LocalStoch μ hid p) (hp : (p : ℝ) < rowThreshold w)
    {e : Ω → ι → ZMod 2} (he : ∀ ω i, e ω i ≠ 0 → ω ∈ hid i) :
    μ {ω | e ω + D (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / (d * ((w : ℝ) - 1)) *
        ((2 * ((w : ℝ) - 1) * √(p : ℝ)) ^ d / (1 - 2 * ((w : ℝ) - 1) * √(p : ℝ)))) := by
  obtain ⟨D', hD', rfl⟩ := hD.exists_isFlagDecoder
  have h1 : ((w : ℝ) - 1) * ((0 : ℝ≥0) + 2 * √(p : ℝ)) = 2 * ((w : ℝ) - 1) * √(p : ℝ) := by
    push_cast; ring
  have h := measure_flaggedFailure_le_div (q := 0) (A := fun _ => ∅) hw hrow hd1 hd hD'
    (by simpa using FlaggedStoch.of_hidden hloc) (h1 ▸ (lt_rowThreshold_iff hw _).1 hp)
    (fun _ i hi => absurd hi (notMem_empty i)) fun ω i _ => he ω i
  rwa [h1] at h

end Threshold

/-! ### Repeated faulty measurement -/

section Repeated

variable [Fintype ρ] [DecidableEq ρ] {T : ℕ}

/-- `D A` maps every record to a history with the same record and with at most as many entries
outside the flagged set `A` of space-time locations as any history with that record. -/
def IsFlagHistoryDecoder (H : Matrix ρ ι (ZMod 2))
    (D : Finset (Loc ι ρ T) → (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2) : Prop :=
  ∀ (A : Finset (Loc ι ρ T)) (h : Loc ι ρ T → ZMod 2), record H (D A (record H h)) = record H h ∧
    (binSupp (D A (record H h)) \ A).card ≤ (binSupp h \ A).card

/-- A flag decoder of records is a flag decoder of syndrome changes. -/
theorem IsFlagHistoryDecoder.exists_isFlagDecoder {H : Matrix ρ ι (ZMod 2)}
    {D : Finset (Loc ι ρ T) → (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2}
    (hD : IsFlagHistoryDecoder H D) :
    ∃ D', IsFlagDecoder (historyMatrix H T) D' ∧
      ∀ A h, D' A (historyMatrix H T *ᵥ h) = D A (record H h) := by
  classical
  let pre : (Fin (T + 1) × ρ → ZMod 2) → Loc ι ρ T → ZMod 2 := fun s =>
    if hs : ∃ h, historyMatrix H T *ᵥ h = s then hs.choose else 0
  have key : ∀ h : Loc ι ρ T → ZMod 2,
      record H (pre (historyMatrix H T *ᵥ h)) = record H h := fun h => by
    have hs : ∃ h' : Loc ι ρ T → ZMod 2, historyMatrix H T *ᵥ h' = historyMatrix H T *ᵥ h :=
      ⟨h, rfl⟩
    simp only [pre, dite_eq_left hs]
    exact (record_eq_iff H _ _).2 hs.choose_spec
  refine ⟨fun A s => D A (record H (pre s)), fun A h => ?_, fun A h => by simp only [key]⟩
  simp only [key]
  exact ⟨(record_eq_iff H _ _).1 (hD A h).1, (hD A h).2⟩

/-- A flag decoder of records exists. -/
theorem exists_isFlagHistoryDecoder (H : Matrix ρ ι (ZMod 2)) (T : ℕ) :
    ∃ D : Finset (Loc ι ρ T) → (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2,
      IsFlagHistoryDecoder H D := by
  classical
  obtain ⟨D, hD⟩ := exists_isFlagDecoder (historyMatrix H T)
  let pre : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2 := fun σ =>
    if hσ : ∃ h, record H h = σ then hσ.choose else 0
  have hpre : ∀ h : Loc ι ρ T → ZMod 2, record H (pre (record H h)) = record H h := fun h => by
    have hσ : ∃ h' : Loc ι ρ T → ZMod 2, record H h' = record H h := ⟨h, rfl⟩
    simp only [pre, dite_eq_left hσ]
    exact hσ.choose_spec
  refine ⟨fun A σ => D A (historyMatrix H T *ᵥ pre σ), fun A h => ?_⟩
  have h1 := (record_eq_iff H _ _).1 (hpre h)
  simp only [h1]
  exact ⟨(record_eq_iff H _ _).2 (hD A h).1, (hD A h).2⟩

/-- **Repeated measurement with flagged losses and hidden errors.** The checks of `H` have
weight at most `w`, and every zero-syndrome vector outside `W` has weight at least `d ≥ 1`. In
`T` faulty rounds and a perfect one, qubits and measured bits may be flagged or carry hidden
errors, with the joint law `FlaggedStoch` at rates `q`, `p` on the
`N = n (T + 1) + |ρ| T` space-time locations. If `y = (w + 1) (q + 2 √p) < 1`, the error left
after decoding the record with the flags is outside `W` with probability at most
`(N / (d (w + 1))) y^d / (1 - y)`. A flag belongs to one round: a qubit lost in round `t`
is replaced before the checks of that round are measured. -/
theorem measure_repeated_flaggedFailure_le_div {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ}
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) (hd1 : 1 ≤ d)
    (hd : ∀ x : ι → ZMod 2, H *ᵥ x = 0 → x ∉ W → d ≤ (binSupp x).card)
    {D : Finset (Loc ι ρ T) → (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2}
    (hD : IsFlagHistoryDecoder H D)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {flag hid : Loc ι ρ T → Set Ω} {q p : ℝ≥0}
    (hloc : FlaggedStoch μ flag hid q p) (hy : ((w : ℝ) + 1) * (q + 2 * √(p : ℝ)) < 1)
    {A : Ω → Finset (Loc ι ρ T)} (hA : ∀ ω, ∀ x ∈ A ω, ω ∈ flag x)
    {h : Ω → Loc ι ρ T → ZMod 2} (hh : ∀ ω, ∀ x ∉ A ω, h ω x ≠ 0 → ω ∈ hid x) :
    μ {ω | total (h ω) + total (D (A ω) (record H (h ω))) ∉ W} ≤
      ENNReal.ofReal ((Fintype.card ι * (T + 1) + Fintype.card ρ * T : ℕ) / (d * ((w : ℝ) + 1)) *
        ((((w : ℝ) + 1) * (q + 2 * √(p : ℝ))) ^ d /
          (1 - ((w : ℝ) + 1) * (q + 2 * √(p : ℝ))))) := by
  obtain ⟨D', hD', hDD'⟩ := hD.exists_isFlagDecoder
  have hw : ((w + 2 : ℕ) : ℝ) - 1 = (w : ℝ) + 1 := by push_cast; ring
  have hmain := measure_flaggedFailure_le_div (W := W.comap total) (by omega : 2 ≤ w + 2)
    (historyMatrix_row_card hrow) hd1
    (fun x hx hxW => (hd _ (mulVec_total_eq_zero hx) hxW).trans (card_binSupp_total_le x))
    hD' hloc (by rw [hw]; exact hy) hA hh
  have hcard : Fintype.card (Loc ι ρ T) = Fintype.card ι * (T + 1) + Fintype.card ρ * T := by
    simp [mul_comm]
  rw [hcard, hw] at hmain
  refine le_trans (le_of_eq ?_) hmain
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Submodule.mem_comap, map_add, hDD']

end Repeated

/-! ### Both error types -/

/-- **CSS codes with flagged losses and hidden errors.** Every check has weight at most `w ≥ 2`
and the distance is at least `d ≥ 1`. A flag on a qubit is known to both decoders, and both
parts of the error are arbitrary on flagged qubits. Outside them, `hid i` covers `X` and `Z`
errors on qubit `i` together. If `y = (w - 1) (q + 2 √p) < 1`, separate decoding of the two types
fails with probability at most `(2n / (d (w - 1))) y^d / (1 - y)`. -/
theorem CSSCode.measure_flaggedFailure_le_div (Q : CSSCode ρ ρ' ι) {d w : ℕ}
    (hd : Q.DistanceAtLeast d) (hd1 : 1 ≤ d) (hw : 2 ≤ w)
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    {DX : Finset ι → (ρ' → ZMod 2) → ι → ZMod 2} (hDX : IsFlagDecoder Q.HZ DX)
    {DZ : Finset ι → (ρ → ZMod 2) → ι → ZMod 2} (hDZ : IsFlagDecoder Q.HX DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {flag hid : ι → Set Ω} {q p : ℝ≥0}
    (hloc : FlaggedStoch μ flag hid q p) (hy : ((w : ℝ) - 1) * (q + 2 * √(p : ℝ)) < 1)
    {A : Ω → Finset ι} (hA : ∀ ω, ∀ i ∈ A ω, ω ∈ flag i)
    {eX eZ : Ω → ι → ZMod 2} (heX : ∀ ω, ∀ i ∉ A ω, eX ω i ≠ 0 → ω ∈ hid i)
    (heZ : ∀ ω, ∀ i ∉ A ω, eZ ω i ≠ 0 → ω ∈ hid i) :
    μ {ω | Q.LogicalFailure (DX (A ω)) (DZ (A ω)) (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (2 * Fintype.card ι / (d * ((w : ℝ) - 1)) *
        ((((w : ℝ) - 1) * (q + 2 * √(p : ℝ))) ^ d /
          (1 - ((w : ℝ) - 1) * (q + 2 * √(p : ℝ))))) := by
  have h1 := FaultTolerance.measure_flaggedFailure_le_div hw hrowZ hd1 hd.1 hDX hloc hy hA heX
  have h2 := FaultTolerance.measure_flaggedFailure_le_div hw hrowX hd1 hd.2 hDZ hloc hy hA heZ
  have hnn := shareBound_nonneg (Fintype.card ι) d hw (x := q + 2 * √(p : ℝ)) (by positivity) hy
  unfold shareBound at hnn
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add hnn hnn]
  congr 1; ring

/-! ### The toric code -/

namespace ToricCode

/-- **Toric code with flagged losses and hidden errors.** On the `L × L` torus with one perfect
measurement, flagged losses at rate `q` and hidden errors at rate `p` with
`y = 3 (q + 2 √p) < 1` give a wrong outcome with probability at most
`(4/3) L y^L / (1 - y)`. Without hidden errors the condition is `q < 1/3`, without losses it
is `p < 1/36`. -/
theorem toric_measure_flaggedFailure_le_div (L : ℕ) [NeZero L]
    {DX DZ : Finset (Edge L) → (Site L → ZMod 2) → Edge L → ZMod 2}
    (hDX : IsFlagDecoder (code L).HZ DX) (hDZ : IsFlagDecoder (code L).HX DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {flag hid : Edge L → Set Ω} {q p : ℝ≥0}
    (hloc : FlaggedStoch μ flag hid q p) (hy : 3 * (q + 2 * √(p : ℝ)) < 1)
    {A : Ω → Finset (Edge L)} (hA : ∀ ω, ∀ i ∈ A ω, ω ∈ flag i)
    {eX eZ : Ω → Edge L → ZMod 2} (heX : ∀ ω, ∀ i ∉ A ω, eX ω i ≠ 0 → ω ∈ hid i)
    (heZ : ∀ ω, ∀ i ∉ A ω, eZ ω i ≠ 0 → ω ∈ hid i) :
    μ {ω | (code L).LogicalFailure (DX (A ω)) (DZ (A ω)) (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (4 / 3 * (L : ℝ) *
        ((3 * (q + 2 * √(p : ℝ))) ^ L / (1 - 3 * (q + 2 * √(p : ℝ))))) := by
  have h3 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  have h := (code L).measure_flaggedFailure_le_div (d := L) (w := 4) (distanceAtLeast L)
    NeZero.one_le (by norm_num) starMatrix_row_card faceMatrix_row_card hDX hDZ hloc
    (by rw [h3]; exact hy) hA heX heZ
  have hcard : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hpre : 2 * (2 * (L : ℝ) ^ 2) / (L * 3) = 4 / 3 * L := by field_simp; norm_num
  rwa [h3, hcard, hpre] at h

/-- **Vanishing failure probability with losses.** For rates with `3 (q + 2 √p) < 1` and each
`ε > 0`, every sufficiently large torus fails with probability at most `ε`, uniformly over the
joint laws at these rates, the decoders, and the errors on flagged edges. -/
theorem exists_forall_toric_flaggedFailure_le {q p : ℝ≥0} (hy : 3 * (q + 2 * √(p : ℝ)) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {DX DZ : Finset (Edge L) → (Site L → ZMod 2) → Edge L → ZMod 2},
        IsFlagDecoder (code L).HZ DX → IsFlagDecoder (code L).HX DZ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {flag hid : Edge L → Set Ω},
        FlaggedStoch μ flag hid q p →
      ∀ {A : Ω → Finset (Edge L)}, (∀ ω, ∀ i ∈ A ω, ω ∈ flag i) →
      ∀ {eX eZ : Ω → Edge L → ZMod 2}, (∀ ω, ∀ i ∉ A ω, eX ω i ≠ 0 → ω ∈ hid i) →
        (∀ ω, ∀ i ∉ A ω, eZ ω i ≠ 0 → ω ∈ hid i) →
        μ {ω | (code L).LogicalFailure (DX (A ω)) (DZ (A ω)) (eX ω) (eZ ω)} ≤
          ENNReal.ofReal ε := by
  set y := 3 * ((q : ℝ) + 2 * √(p : ℝ)) with hydef
  have hy0 : 0 ≤ y := by positivity
  have hlim : Filter.Tendsto (fun L : ℕ => 4 / 3 / (1 - y) * ((L : ℝ) ^ 1 * y ^ L))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1 hy0 hy).const_mul (4 / 3 / (1 - y))
  obtain ⟨L₀, hL₀⟩ := (hlim.eventually_le_const hε).exists_forall_of_atTop
  refine ⟨L₀, fun L _ hL DX DZ hDX hDZ Ω _ μ flag hid hloc A hA eX eZ heX heZ =>
    (toric_measure_flaggedFailure_le_div L hDX hDZ hloc hy hA heX heZ).trans
      (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hL₀ L hL)))⟩
  rw [← hydef]
  ring

end ToricCode

/-! ### Independent locations -/

section Independent

open ProbabilityTheory

/-- **Independent locations satisfy the joint law.** The state of location `i` is `X i`; it is
flagged for `X i ∈ F i` and has a hidden error for `X i ∈ G i`. If the states are independent,
each location is flagged with probability at most `q` and has a hidden error with probability at
most `p`, the joint law holds. Flag and hidden error at one location may depend on each
other. A bound `p` on the probability of an error given that there is no flag is sufficient when
hidden errors are counted only on unflagged locations. -/
theorem FlaggedStoch.of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ι → Type*} [∀ i, MeasurableSpace (S i)] {X : ∀ i, Ω → S i} (h : iIndepFun X μ)
    {F G : ∀ i, Set (S i)} (hF : ∀ i, MeasurableSet (F i)) (hG : ∀ i, MeasurableSet (G i))
    {q p : ℝ≥0∞} (hq : ∀ i, μ (X i ⁻¹' F i) ≤ q) (hp : ∀ i, μ (X i ⁻¹' G i) ≤ p) :
    FlaggedStoch μ (fun i => X i ⁻¹' F i) (fun i => X i ⁻¹' G i) q p := fun A B hAB => by
  classical
  let E : ∀ i, Set (S i) := fun i => if i ∈ A then F i else G i
  have hEA : ∀ i ∈ A, E i = F i := fun i hi => ite_eq_left hi
  have hEB : ∀ i ∈ B, E i = G i := fun i hi => ite_eq_right (disjoint_right.1 hAB hi)
  have hE : ∀ i ∈ A ∪ B, MeasurableSet (E i) := fun i _ => by
    by_cases hi : i ∈ A
    · simpa [E, hi] using hF i
    · simpa [E, hi] using hG i
  have hset : (⋂ i ∈ A, X i ⁻¹' F i) ∩ ⋂ i ∈ B, X i ⁻¹' G i = ⋂ i ∈ A ∪ B, X i ⁻¹' E i := by
    rw [set_biInter_inter]
    congr 1
    · exact Set.iInter₂_congr fun i hi => by rw [hEA i hi]
    · exact Set.iInter₂_congr fun i hi => by rw [hEB i hi]
  rw [hset, h.measure_inter_preimage_eq_mul _ hE, prod_union hAB]
  exact mul_le_mul' (prod_le_pow_card _ _ _ fun i hi => by rw [hEA i hi]; exact hq i)
    (prod_le_pow_card _ _ _ fun i hi => by rw [hEB i hi]; exact hp i)

/-- The state of one location: no fault, a flagged loss, or a hidden error. -/
inductive ColumnState
  | ok
  | flagged
  | hidden
  deriving DecidableEq, Fintype

instance : MeasurableSpace ColumnState := ⊤

instance : DiscreteMeasurableSpace ColumnState := ⟨fun _ => trivial⟩

instance : Nonempty ColumnState := ⟨.ok⟩

/-- One location: flagged with probability `q`; if it is not flagged, a hidden error with
probability `p`. -/
noncomputable def columnLaw (q p : ℝ≥0∞) : Measure ColumnState :=
  q • Measure.dirac .flagged + ((1 - q) * p) • Measure.dirac .hidden +
    ((1 - q) * (1 - p)) • Measure.dirac .ok

/-- The probability of a flag. -/
theorem columnLaw_flagged (q p : ℝ≥0∞) : columnLaw q p {.flagged} = q := by
  simp [columnLaw]

/-- The probability of a hidden error. -/
theorem columnLaw_hidden (q p : ℝ≥0∞) : columnLaw q p {.hidden} = (1 - q) * p := by
  simp [columnLaw]

/-- The probability of no fault. -/
theorem columnLaw_ok (q p : ℝ≥0∞) : columnLaw q p {.ok} = (1 - q) * (1 - p) := by
  simp [columnLaw]

/-- For rates at most one the three probabilities add up to one. -/
theorem isProbabilityMeasure_columnLaw {q p : ℝ≥0∞} (hq : q ≤ 1) (hp : p ≤ 1) :
    IsProbabilityMeasure (columnLaw q p) := ⟨by
  have h : columnLaw q p Set.univ = q + (1 - q) * p + (1 - q) * (1 - p) := by simp [columnLaw]
  rw [h, add_assoc, ← mul_add, add_tsub_cancel_of_le hp, mul_one, add_tsub_cancel_of_le hq]⟩

/-- All locations independent, each with the law `columnLaw q p`. -/
noncomputable def independentLaw (ι : Type*) [Fintype ι] (q p : ℝ≥0∞) :
    Measure (ι → ColumnState) := Measure.pi fun _ => columnLaw q p

/-- In the independent law the state of each location has the law `columnLaw q p`. -/
theorem independentLaw_eval {ι : Type*} [Fintype ι] {q p : ℝ≥0∞} (hq : q ≤ 1) (hp : p ≤ 1)
    (i : ι) (s : ColumnState) : independentLaw ι q p {σ | σ i = s} = columnLaw q p {s} := by
  have := isProbabilityMeasure_columnLaw hq hp
  have h := (measurePreserving_eval (fun _ : ι => columnLaw q p) i).measure_preimage
    (measurableSet_singleton s).nullMeasurableSet
  exact h

/-- In the independent law the states of the locations are independent. -/
theorem iIndepFun_independentLaw (ι : Type*) [Fintype ι] {q p : ℝ≥0∞} (hq : q ≤ 1)
    (hp : p ≤ 1) : iIndepFun (fun (i : ι) (σ : ι → ColumnState) => σ i) (independentLaw ι q p) := by
  have := isProbabilityMeasure_columnLaw hq hp
  exact iIndepFun_pi (μ := fun _ : ι => columnLaw q p)
    (X := fun _ => (id : ColumnState → ColumnState)) fun _ => aemeasurable_id

/-- **The independent law satisfies the joint law.** Each location is flagged with probability
`q` and, if it is not flagged, has a hidden error with probability `p`. -/
theorem flaggedStoch_independentLaw (ι : Type*) [Fintype ι] {q p : ℝ≥0∞} (hq : q ≤ 1)
    (hp : p ≤ 1) : FlaggedStoch (independentLaw ι q p) (fun i => {σ | σ i = .flagged})
      (fun i => {σ | σ i = .hidden}) q p := by
  have hset : ∀ (s : ColumnState) (i : ι),
      {σ : ι → ColumnState | σ i = s} = (fun σ => σ i) ⁻¹' {s} := fun s i => by ext σ; simp
  have h1 := fun (i : ι) (s : ColumnState) => independentLaw_eval hq hp i s
  simp only [hset] at h1 ⊢
  have h2 : ∀ i : ι, independentLaw ι q p ((fun σ => σ i) ⁻¹' {.flagged}) ≤ q := fun i => by
    rw [h1, columnLaw_flagged]
  have h3 : ∀ i : ι, independentLaw ι q p ((fun σ => σ i) ⁻¹' {.hidden}) ≤ p := fun i => by
    rw [h1, columnLaw_hidden]
    have h4 : 1 - q ≤ 1 := tsub_le_self
    calc (1 - q) * p ≤ 1 * p := by gcongr
      _ = p := one_mul p
  have h5 : ∀ (s : ColumnState) (_ : ι), MeasurableSet ({s} : Set ColumnState) := fun s _ =>
    measurableSet_singleton s
  exact FlaggedStoch.of_iIndepFun (iIndepFun_independentLaw ι hq hp) (h5 .flagged)
    (h5 .hidden) h2 h3

end Independent

/-! ### Separate laws for flags and hidden errors -/

section Separate

/-- **Separate laws give a joint law at the square roots of the rates.** If the flags are local
stochastic at rate `q²` and the hidden errors at rate `p²`, in whatever way they depend on each
other, the joint law holds at the rates `q` and `p`. -/
theorem FlaggedStoch.of_separate {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {flag hid : ι → Set Ω} {q p : ℝ≥0∞} (hflag : LocalStoch μ flag (q ^ 2))
    (hhid : LocalStoch μ hid (p ^ 2)) : FlaggedStoch μ flag hid q p := fun A B _ => by
  have h1 : μ ((⋂ i ∈ A, flag i) ∩ ⋂ i ∈ B, hid i) ≤ q ^ A.card * q ^ A.card := by
    rw [← pow_add, ← two_mul, pow_mul]
    exact (measure_mono Set.inter_subset_left).trans (hflag A)
  have h2 : μ ((⋂ i ∈ A, flag i) ∩ ⋂ i ∈ B, hid i) ≤ p ^ B.card * p ^ B.card := by
    rw [← pow_add, ← two_mul, pow_mul]
    exact (measure_mono Set.inter_subset_right).trans (hhid B)
  rcases le_total (q ^ A.card) (p ^ B.card) with h | h
  · exact h1.trans (by gcongr)
  · exact h2.trans (by gcongr)

/-- A common burst of probability `ε` on the locations of `S` is local stochastic at rate `q` if
`ε ≤ q ^ |S|`. The other locations never fail. -/
theorem localStoch_burst {ι : Type*} [DecidableEq ι] (S : Finset ι) {ε q : ℝ≥0∞} (hq : q ≤ 1)
    (hε : ε ≤ q ^ S.card) :
    LocalStoch (allOrNothing ε) (fun i => if i ∈ S then ({true} : Set Bool) else ∅) q :=
  fun R => by
    have hε1 : ε ≤ 1 := hε.trans (pow_le_one hq _)
    obtain rfl | ⟨i, hi⟩ := R.eq_empty_or_nonempty
    · rw [card_empty, pow_zero]
      exact (measure_mono (Set.subset_univ _)).trans (allOrNothing_univ hε1).le
    by_cases hRS : R ⊆ S
    · refine (measure_mono (Set.biInter_subset_of_mem hi)).trans ?_
      rw [ite_eq_left (hRS hi), allOrNothing_true]
      exact hε.trans (pow_le_pow_right_of_le_one hq (card_le_card hRS))
    · obtain ⟨j, hj, hjS⟩ := not_subset.1 hRS
      have h0 : (⋂ i ∈ R, if i ∈ S then ({true} : Set Bool) else ∅) = ∅ :=
        Set.subset_empty_iff.1 ((Set.biInter_subset_of_mem hj).trans (ite_eq_right hjS).subset)
      rw [h0, measure_empty]
      exact zero_le

/-- **Separate bounds allow a joint probability of `min q p`.** For all rates `q, p ≤ 1` there are
two locations and a law for which the flags are local stochastic at rate `q` and the hidden
errors at rate `p`, and location `0` is flagged and location `1` has a hidden error, both at
once, with probability `min q p`. Both events are one event here. For rates strictly between `0`
and `1` this is more than `q p`; see `separate_laws_not_flaggedStoch`. -/
theorem separate_laws_joint_eq_min {q p : ℝ≥0∞} (hq1 : q ≤ 1) (hp1 : p ≤ 1) :
    ∃ flag hid : Fin 2 → Set Bool,
      LocalStoch (allOrNothing (min q p)) flag q ∧ LocalStoch (allOrNothing (min q p)) hid p ∧
      allOrNothing (min q p) (flag 0 ∩ hid 1) = min q p :=
  ⟨fun i => if i ∈ ({0} : Finset (Fin 2)) then {true} else ∅,
    fun i => if i ∈ ({1} : Finset (Fin 2)) then {true} else ∅,
    localStoch_burst _ hq1 (by simp), localStoch_burst _ hp1 (by simp),
    by simp [allOrNothing_true]⟩

/-- **Separate bounds do not give the joint bound.** For rates `0 < q, p < 1` the probability
`min q p` of `separate_laws_joint_eq_min` is larger than `q p`, so that law does not satisfy
`FlaggedStoch` at the rates `q`, `p`. -/
theorem separate_laws_not_flaggedStoch {q p : ℝ≥0∞} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p)
    (hp1 : p < 1) :
    q * p < min q p ∧ ∃ flag hid : Fin 2 → Set Bool,
      LocalStoch (allOrNothing (min q p)) flag q ∧ LocalStoch (allOrNothing (min q p)) hid p ∧
      ¬FlaggedStoch (allOrNothing (min q p)) flag hid q p := by
  have hlt : q * p < min q p := by
    have hqt := (hq1.trans ENNReal.one_lt_top).ne
    have hpt := (hp1.trans ENNReal.one_lt_top).ne
    refine lt_min ?_ ?_
    · calc q * p < q * 1 := ENNReal.mul_lt_mul_right hq0.ne' hqt hp1
        _ = q := mul_one q
    · calc q * p < 1 * p := ENNReal.mul_lt_mul_left hp0.ne' hpt hq1
        _ = p := one_mul p
  obtain ⟨flag, hid, h1, h2, h3⟩ := separate_laws_joint_eq_min hq1.le hp1.le
  refine ⟨hlt, flag, hid, h1, h2, fun h => ?_⟩
  have h4 := h {0} {1} (by simp)
  simp only [mem_singleton, Set.iInter_iInter_eq_left, h3, card_singleton, pow_one] at h4
  exact h4.not_gt hlt

/-- The checks of neighbouring columns on a line of five columns. -/
def chainChecks : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  !![1, 1, 0, 0, 0;
     0, 1, 1, 0, 0;
     0, 0, 1, 1, 0;
     0, 0, 0, 1, 1]

/-- During the burst the first four columns are flagged. -/
def burstFlags (ω : Bool) : Finset (Fin 5) := if ω then {0, 1, 2, 3} else ∅

/-- During the burst all five columns are in error, the last one without a flag. -/
def burstError (ω : Bool) : Fin 5 → ZMod 2 := if ω then 1 else 0

/-- `chainChecks` has rows of weight two, and a nonzero vector with zero syndrome has weight
five. So the hypotheses of `measure_flaggedFailure_le_div` on the code hold with `w = 2`,
`d = 5` and `W = 0`. -/
theorem chainChecks_spec :
    (∀ r, (univ.filter fun i => chainChecks r i ≠ 0).card ≤ 2) ∧
      ∀ c : Fin 5 → ZMod 2, chainChecks *ᵥ c = 0 → c ∉ (⊥ : Submodule (ZMod 2) (Fin 5 → ZMod 2)) →
        5 ≤ (binSupp c).card := by
  refine ⟨by decide, fun c hc hW => ?_⟩
  rw [Submodule.mem_bot] at hW
  revert c
  decide

/-- **With separate laws the bound itself fails.** For `chainChecks`, `q = 1/10` and
`p = 1/10000`, let the burst have probability `1/10000`. Flags and errors satisfy all
hypotheses of `measure_flaggedFailure_le_div` except the joint law: the flags are local
stochastic at rate `q` and the hidden errors at rate `p`. Every decoder that uses the flags fails
during the burst, and the probability `1/10000` of that exceeds the bound for `w = 2`, `d = 5`,
`n = 5`, which is less than `3/100000`. -/
theorem separate_laws_break_bound {D : Finset (Fin 5) → (Fin 4 → ZMod 2) → Fin 5 → ZMod 2}
    (hD : IsFlagDecoder chainChecks D) :
    ∃ (flag hid : Fin 5 → Set Bool) (q p : ℝ≥0), (q : ℝ) = 1 / 10 ∧ (p : ℝ) = 1 / 10000 ∧
      LocalStoch (allOrNothing p) flag q ∧ LocalStoch (allOrNothing p) hid p ∧
      (∀ ω, ∀ i ∈ burstFlags ω, ω ∈ flag i) ∧
      (∀ ω, ∀ i ∉ burstFlags ω, burstError ω i ≠ 0 → ω ∈ hid i) ∧
      ENNReal.ofReal (Fintype.card (Fin 5) / ((5 : ℕ) * (((2 : ℕ) : ℝ) - 1)) *
        (((((2 : ℕ) : ℝ) - 1) * (q + 2 * √(p : ℝ))) ^ 5 /
          (1 - (((2 : ℕ) : ℝ) - 1) * (q + 2 * √(p : ℝ))))) <
      allOrNothing p {ω | burstError ω + D (burstFlags ω) (chainChecks *ᵥ burstError ω) ∉
        (⊥ : Submodule (ZMod 2) (Fin 5 → ZMod 2))} := by
  have hp1 : ((1 / 10000 : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; norm_num
  have hq1 : ((1 / 10 : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; norm_num
  refine ⟨fun i => if i ∈ ({0, 1, 2, 3} : Finset (Fin 5)) then {true} else ∅,
    fun i => if i ∈ ({4} : Finset (Fin 5)) then {true} else ∅, 1 / 10, 1 / 10000, by simp,
    by simp, localStoch_burst _ hq1 ?_, localStoch_burst _ hp1 (by simp), ?_, ?_, ?_⟩
  · rw [show ({0, 1, 2, 3} : Finset (Fin 5)).card = 4 by decide, ← ENNReal.coe_pow,
      ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    norm_num
  · intro ω i hi
    cases ω
    · simp [burstFlags] at hi
    · have hi' : i ∈ ({0, 1, 2, 3} : Finset (Fin 5)) := by simpa [burstFlags] using hi
      simp only [ite_eq_left hi', Set.mem_singleton_iff]
  · intro ω i hi hne
    cases ω
    · simp [burstError] at hne
    · have hi' : i ∈ ({4} : Finset (Fin 5)) := by
        have h : i ∉ ({0, 1, 2, 3} : Finset (Fin 5)) := by simpa [burstFlags] using hi
        revert h; revert i; decide
      simp only [ite_eq_left hi', Set.mem_singleton_iff]
  · have hfail : {true} ⊆ {ω | burstError ω + D (burstFlags ω) (chainChecks *ᵥ burstError ω) ∉
        (⊥ : Submodule (ZMod 2) (Fin 5 → ZMod 2))} := by
      rintro _ rfl
      have hs : chainChecks *ᵥ burstError true = chainChecks *ᵥ (0 : Fin 5 → ZMod 2) := by decide
      have h0 := (hD (burstFlags true) 0).2
      have h1 : binSupp (0 : Fin 5 → ZMod 2) \ burstFlags true = ∅ := by decide
      rw [h1, card_empty, Nat.le_zero, card_eq_zero] at h0
      have h4 : D (burstFlags true) (chainChecks *ᵥ (0 : Fin 5 → ZMod 2)) 4 = 0 := by
        by_contra hne
        exact notMem_empty (4 : Fin 5) (h0 ▸ mem_sdiff.2 ⟨mem_binSupp.2 hne, by decide⟩)
      rw [Set.mem_ofPred_eq, Submodule.mem_bot, hs]
      intro h
      have h5 := congrFun h 4
      rw [Pi.add_apply, h4] at h5
      exact absurd h5 (by decide)
    refine lt_of_lt_of_le ?_ (measure_mono hfail)
    have hsq : √(((1 / 10000 : ℝ≥0) : ℝ)) = 1 / 100 := by
      rw [show (((1 / 10000 : ℝ≥0) : ℝ)) = (1 / 100) ^ 2 by push_cast; norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [allOrNothing_true, hsq, ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    push_cast
    norm_num

end Separate

/-! ### The `3 × 3` torus with losses -/

namespace ToricCode

/-- **The `3 × 3` torus with independent losses and hidden errors.** Each of the 18 edges is
flagged with probability `1/30`; if it is not flagged it has a hidden error with probability
`1/3600`. The errors `eX`, `eZ` vanish on edges without a fault and `eZ` is one on hidden errors;
`eX` is arbitrary on hidden errors as well, and on flagged edges both are arbitrary. For all
decoders that use the flags, the failure
probability is positive and at most `1/25`. This is the bound of
`toric_measure_flaggedFailure_le_div` at `y = 3 (1/30 + 2/60) = 1/5`. -/
theorem flagged_example {DX DZ : Finset (Edge 3) → (Site 3 → ZMod 2) → Edge 3 → ZMod 2}
    (hDX : IsFlagDecoder (code 3).HZ DX) (hDZ : IsFlagDecoder (code 3).HX DZ)
    {eX eZ : (Edge 3 → ColumnState) → Edge 3 → ZMod 2}
    (hX : ∀ σ i, σ i = .ok → eX σ i = 0) (hZ : ∀ σ i, σ i = .ok → eZ σ i = 0)
    (hZ1 : ∀ σ i, σ i = .hidden → eZ σ i = 1) :
    0 < independentLaw (Edge 3) (1 / 30 : ℝ≥0) (1 / 3600 : ℝ≥0)
        {σ | (code 3).LogicalFailure (DX {i | σ i = .flagged}) (DZ {i | σ i = .flagged})
          (eX σ) (eZ σ)} ∧
      independentLaw (Edge 3) (1 / 30 : ℝ≥0) (1 / 3600 : ℝ≥0)
        {σ | (code 3).LogicalFailure (DX {i | σ i = .flagged}) (DZ {i | σ i = .flagged})
          (eX σ) (eZ σ)} ≤ ENNReal.ofReal (1 / 25) := by
  classical
  have hq : ((1 / 30 : ℝ≥0) : ℝ≥0∞) < 1 := by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; norm_num
  have hp : ((1 / 3600 : ℝ≥0) : ℝ≥0∞) < 1 := by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; norm_num
  constructor
  · obtain ⟨c, hc, hW, -⟩ := exists_logical_card_eq 3
    let σ₀ : Edge 3 → ColumnState := fun i => if c i = 0 then .ok else .hidden
    have hσ₀ : ∀ i, σ₀ i ≠ .flagged := fun i => by
      by_cases h : c i = 0 <;> simp [σ₀, h]
    have hsub : {σ₀} ⊆ {σ | (code 3).LogicalFailure (DX {i | σ i = .flagged})
        (DZ {i | σ i = .flagged}) (eX σ) (eZ σ)} := by
      rintro _ rfl
      have hA : (univ.filter fun i => σ₀ i = .flagged) = ∅ :=
        filter_eq_empty_iff.2 fun i _ => hσ₀ i
      have he : eZ σ₀ = c := by
        funext i
        by_cases h : c i = 0
        · rw [h]; exact hZ _ i (by simp [σ₀, h])
        · rw [hZ1 _ i (by simp [σ₀, h])]
          revert h
          generalize c i = x
          revert x; decide
      change (code 3).LogicalFailure (DX (univ.filter fun i => σ₀ i = .flagged))
        (DZ (univ.filter fun i => σ₀ i = .flagged)) (eX σ₀) (eZ σ₀)
      rw [hA, he]
      exact RowWeightExample.logicalFailure_of_logical hDZ.isMinWeightDecoder _ hc hW
    have := isProbabilityMeasure_columnLaw hq.le hp.le
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [independentLaw, Measure.pi_singleton]
    refine pos_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => ?_)
    by_cases h : c i = 0
    · rw [show σ₀ i = .ok by simp [σ₀, h], columnLaw_ok]
      exact mul_ne_zero (tsub_pos_of_lt hq).ne' (tsub_pos_of_lt hp).ne'
    · rw [show σ₀ i = .hidden by simp [σ₀, h], columnLaw_hidden]
      exact mul_ne_zero (tsub_pos_of_lt hq).ne' (by simp)
  · have hsq : √(((1 / 3600 : ℝ≥0) : ℝ)) = 1 / 60 := by
      rw [show (((1 / 3600 : ℝ≥0) : ℝ)) = (1 / 60) ^ 2 by push_cast; norm_num,
        Real.sqrt_sq (by norm_num)]
    have hmem : ∀ (e : (Edge 3 → ColumnState) → Edge 3 → ZMod 2), (∀ σ i, σ i = .ok → e σ i = 0) →
        ∀ σ, ∀ i ∉ (univ.filter fun i => σ i = .flagged), e σ i ≠ 0 → σ i = .hidden :=
      fun e he σ i hi hne => by
        have h1 : σ i ≠ .flagged := by simpa using hi
        have h2 : σ i ≠ .ok := fun h => hne (he σ i h)
        revert h1 h2
        generalize σ i = s
        cases s <;> simp
    have h := toric_measure_flaggedFailure_le_div 3 hDX hDZ
      (flaggedStoch_independentLaw (Edge 3) hq.le hp.le) (by rw [hsq]; push_cast; norm_num)
      (A := fun σ => univ.filter fun i => σ i = .flagged) (fun σ i hi => (mem_filter.1 hi).2)
      (hmem eX hX) (hmem eZ hZ)
    refine h.trans_eq ?_
    rw [hsq]
    congr 1
    push_cast
    norm_num

/-- Decoders and errors as in `flagged_example` exist. Here flagged edges and hidden errors
carry an `X` and a `Z` flip. -/
theorem exists_flagged_example :
    ∃ (DX DZ : Finset (Edge 3) → (Site 3 → ZMod 2) → Edge 3 → ZMod 2)
      (e : (Edge 3 → ColumnState) → Edge 3 → ZMod 2),
      IsFlagDecoder (code 3).HZ DX ∧ IsFlagDecoder (code 3).HX DZ ∧
      0 < independentLaw (Edge 3) (1 / 30 : ℝ≥0) (1 / 3600 : ℝ≥0)
        {σ | (code 3).LogicalFailure (DX {i | σ i = .flagged}) (DZ {i | σ i = .flagged})
          (e σ) (e σ)} ∧
      independentLaw (Edge 3) (1 / 30 : ℝ≥0) (1 / 3600 : ℝ≥0)
        {σ | (code 3).LogicalFailure (DX {i | σ i = .flagged}) (DZ {i | σ i = .flagged})
          (e σ) (e σ)} ≤ ENNReal.ofReal (1 / 25) := by
  obtain ⟨DX, hDX⟩ := exists_isFlagDecoder (code 3).HZ
  obtain ⟨DZ, hDZ⟩ := exists_isFlagDecoder (code 3).HX
  exact ⟨DX, DZ, fun σ i => if σ i = .ok then 0 else 1, hDX, hDZ,
    flagged_example hDX hDZ (fun σ i h => by simp [h]) (fun σ i h => by simp [h])
      fun σ i h => by simp [h]⟩

end ToricCode

end SKEFTHawking.FaultTolerance
