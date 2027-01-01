/-
Recovery from known losses: which losses a CSS code corrects, and a sharp bound for the toric code.

Setting. A set `R` of qubits of a CSS code is lost, and `R` is known. The lost qubits are
replaced by fresh ones, so that afterwards the error is an operator on `R` only. All checks are
measured once and perfectly.

Results.

* `CSSCode.not_logicalFailure_of_loss`: if the distance is at least `d` and `|R| < d`, a decoder
  that returns any correction on `R` with the measured syndrome is always right, for both error
  types at once. `isLossDecoder_lossDecoder`: such a decoder exists.
* `CSSCode.exists_decoder_iff`: for any CSS code and any set `R`, some pair of decoders of the two
  syndromes corrects all errors on `R` if and only if `R` carries no nontrivial logical operator of
  either type.
* `CSSCode.recovery_of_logicalOn_eq_zero`: the statement for quantum states. If `R` carries no
  nontrivial logical operator, then, whatever channel acts on the qubits of `R`, measuring the
  checks and applying the correction returns every encoded state exactly, also when it is entangled
  with a reference system. `CSSCode.recovery_of_loss` is the case `|R| < d`. `lossResetKraus` is the
  channel that discards the qubits of `R` and replaces them by qubits in the state `0`.
* `CSSCode.exists_indistinguishable_states`: if `R` carries a nontrivial logical operator, there are
  two orthogonal encoded states that become equal when `R` is discarded. Every channel applied
  afterwards returns them with fidelities that add up to at most one.
* `CSSCode.exists_recovery_channel_iff`: so some channel undoes the loss of `R` for all encoded
  states if and only if `R` carries no nontrivial logical operator of either type.
* `ToricCode.toric_recovery_of_loss`, `ToricCode.exists_indistinguishable_states_of_loop`: on the
  `L × L` torus every loss of fewer than `L` qubits is corrected, and the loss of the `L` qubits of
  a straight closed loop is not corrected by any channel. `ToricCode.recovery_two_edges`: a loss of
  `L` qubits that is corrected, for `L = 2`.

Limits. No efficient decoder is given. Errors outside `R` and faulty measurements are not
covered; `FlaggedLossThreshold` treats random losses together with hidden errors. That the code
corrects errors at `t` unknown places for `2 t < d` is not stated here.

These are textbook facts: M. Grassl, T. Beth and T. Pellizzari, Phys. Rev. A 56, 33 (1997), for
the correction of erasures (cited from memory); A. Kitaev, Ann. Phys. 303, 2 (2003); E. Dennis,
A. Kitaev, A. Landahl and J. Preskill, J. Math. Phys. 43, 4452 (2002). Nothing here is claimed as
new.
-/

import SKEFTHawking.FaultTolerance.SyndromeRecovery
import SKEFTHawking.FaultTolerance.CleaningIdentity
import SKEFTHawking.FaultTolerance.FlaggedLossThreshold
import SKEFTHawking.FaultTolerance.ToricLogicalQubits

namespace SKEFTHawking.FaultTolerance

open Finset Matrix Module

/-! ### Decoders that know the lost set -/

section Decoder

variable {ι ρ : Type*} [Fintype ι]

/-- Two errors on a set of fewer than `d` qubits with the same syndrome differ by a trivial
operator. Here `W` is the set of trivial operators and `d` a lower bound on the weight of every
vector with zero syndrome outside `W`. -/
theorem add_mem_of_loss {H : Matrix ρ ι (ZMod 2)} {W : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card) {R : Finset ι}
    (hR : R.card < d) {e e' : ι → ZMod 2} (he : e ∈ supportedOn (ZMod 2) R)
    (he' : e' ∈ supportedOn (ZMod 2) R) (hs : H *ᵥ e' = H *ᵥ e) : e + e' ∈ W := by
  by_contra hW
  have h0 : H *ᵥ (e + e') = 0 := by
    rw [mulVec_add, hs]; exact funext fun _ => CharTwo.add_self_eq_zero _
  have hsub : binSupp (e + e') ⊆ R := fun i hi => by
    by_contra hiR
    exact mem_binSupp.1 hi (Submodule.add_mem _ he he' i hiR)
  have := (hd _ h0 hW).trans (card_le_card hsub)
  omega

/-- `D` maps the syndrome of every error on the lost set `R` to a correction on `R` with the same
syndrome. Nothing is required for other syndromes. -/
def IsLossDecoder (H : Matrix ρ ι (ZMod 2)) (R : Finset ι) (D : (ρ → ZMod 2) → ι → ZMod 2) : Prop :=
  ∀ e ∈ supportedOn (ZMod 2) R,
    H *ᵥ D (H *ᵥ e) = H *ᵥ e ∧ D (H *ᵥ e) ∈ supportedOn (ZMod 2) R

open Classical in
/-- The decoder that returns some error on `R` with the given syndrome if there is one, and no
correction otherwise. -/
noncomputable def lossDecoder (H : Matrix ρ ι (ZMod 2)) (R : Finset ι) (s : ρ → ZMod 2) :
    ι → ZMod 2 :=
  if h : ∃ e ∈ supportedOn (ZMod 2) R, H *ᵥ e = s then h.choose else 0

/-- `lossDecoder` returns corrections on the lost set with the right syndrome. -/
theorem isLossDecoder_lossDecoder (H : Matrix ρ ι (ZMod 2)) (R : Finset ι) :
    IsLossDecoder H R (lossDecoder H R) := fun e he => by
  have h : ∃ e' ∈ supportedOn (ZMod 2) R, H *ᵥ e' = H *ᵥ e := ⟨e, he, rfl⟩
  rw [lossDecoder, dite_eq_left h]
  exact ⟨h.choose_spec.2, h.choose_spec.1⟩

/-- The decoders of `FlaggedLossThreshold` correct losses in this sense when all errors are on
flagged qubits. -/
theorem IsFlagDecoder.isLossDecoder [DecidableEq ι] {H : Matrix ρ ι (ZMod 2)}
    {D : Finset ι → (ρ → ZMod 2) → ι → ZMod 2} (hD : IsFlagDecoder H D) (R : Finset ι) :
    IsLossDecoder H R (D R) := fun e he => by
  refine ⟨(hD R e).1, fun i hi => ?_⟩
  have h0 : binSupp e \ R = ∅ := sdiff_eq_empty_iff_subset.2 fun j hj => by
    by_contra hjR
    exact mem_binSupp.1 hj (he j hjR)
  have h1 := (hD R e).2
  rw [h0, card_empty, Nat.le_zero, card_eq_zero] at h1
  by_contra hne
  exact notMem_empty i (h1 ▸ mem_sdiff.2 ⟨mem_binSupp.2 hne, hi⟩)

end Decoder

namespace CSSCode

variable {ι ρ ρ' : Type*} [Fintype ι]

/-- **Certain recovery of known losses.** Let the code have distance at least `d`, and let fewer
than `d` qubits be lost, at the known places `R`. If the `X` part and the `Z` part of the error are
supported on `R` and both decoders return corrections on `R` with the measured syndromes,
there is no logical failure. -/
theorem not_logicalFailure_of_loss (Q : CSSCode ρ ρ' ι) {d : ℕ} (hd : Q.DistanceAtLeast d)
    {R : Finset ι} (hR : R.card < d) {DX : (ρ' → ZMod 2) → ι → ZMod 2}
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDX : IsLossDecoder Q.HZ R DX)
    (hDZ : IsLossDecoder Q.HX R DZ) {eX eZ : ι → ZMod 2} (heX : eX ∈ supportedOn (ZMod 2) R)
    (heZ : eZ ∈ supportedOn (ZMod 2) R) : ¬Q.LogicalFailure DX DZ eX eZ :=
  not_or.2 ⟨not_not.2 (add_mem_of_loss hd.1 hR heX (hDX eX heX).2 (hDX eX heX).1),
    not_not.2 (add_mem_of_loss hd.2 hR heZ (hDZ eZ heZ).2 (hDZ eZ heZ).1)⟩

/-- There is no logical operator of `X` type on `R` exactly when every vector on `R` with zero
syndrome is a stabilizer. -/
theorem logicalXOn_eq_zero_iff (Q : CSSCode ρ ρ' ι) (R : Finset ι) :
    Q.logicalXOn R = 0 ↔
      ∀ c ∈ supportedOn (ZMod 2) R, Q.HZ *ᵥ c = 0 → c ∈ rowSpace Q.HX := by
  have hle : rowSpace Q.HX ⊓ supportedOn (ZMod 2) R ≤ Q.cycleX ⊓ supportedOn (ZMod 2) R :=
    inf_le_inf_right _ Q.rowSpace_HX_le
  have h := Q.logicalXOn_add R
  constructor
  · intro h0 c hc hs
    rw [h0, zero_add] at h
    have heq := Submodule.eq_of_le_of_finrank_eq hle h
    have hmem : c ∈ Q.cycleX ⊓ supportedOn (ZMod 2) R := ⟨mem_cycleX.2 hs, hc⟩
    rw [← heq] at hmem
    exact hmem.1
  · intro hc
    have heq : rowSpace Q.HX ⊓ supportedOn (ZMod 2) R = Q.cycleX ⊓ supportedOn (ZMod 2) R :=
      le_antisymm hle fun c h1 => ⟨hc c h1.2 (mem_cycleX.1 h1.1), h1.2⟩
    rw [heq] at h
    omega

/-- The same for `Z` type. -/
theorem logicalZOn_eq_zero_iff (Q : CSSCode ρ ρ' ι) (R : Finset ι) :
    Q.logicalZOn R = 0 ↔
      ∀ c ∈ supportedOn (ZMod 2) R, Q.HX *ᵥ c = 0 → c ∈ rowSpace Q.HZ :=
  Q.swap.logicalXOn_eq_zero_iff R

/-- Fewer qubits than the distance carry no nontrivial logical operator. -/
theorem logicalOn_eq_zero_of_card_lt (Q : CSSCode ρ ρ' ι) {d : ℕ} (hd : Q.DistanceAtLeast d)
    {R : Finset ι} (hR : R.card < d) : Q.logicalXOn R = 0 ∧ Q.logicalZOn R = 0 := by
  rw [logicalXOn_eq_zero_iff, logicalZOn_eq_zero_iff]
  refine ⟨fun c hc hs => ?_, fun c hc hs => ?_⟩
  · simpa using add_mem_of_loss hd.1 hR hc (zero_mem _) (by rw [hs, mulVec_zero])
  · simpa using add_mem_of_loss hd.2 hR hc (zero_mem _) (by rw [hs, mulVec_zero])

/-- **Certain recovery of every loss without logical operators.** If `R` carries no nontrivial
logical operator, two decoders that return corrections on `R` with the measured syndromes never
leave a logical failure, for errors on `R`. -/
theorem not_logicalFailure_of_logicalOn_eq_zero (Q : CSSCode ρ ρ' ι) {R : Finset ι}
    (hR : Q.logicalXOn R = 0 ∧ Q.logicalZOn R = 0) {DX : (ρ' → ZMod 2) → ι → ZMod 2}
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDX : IsLossDecoder Q.HZ R DX)
    (hDZ : IsLossDecoder Q.HX R DZ) {eX eZ : ι → ZMod 2} (heX : eX ∈ supportedOn (ZMod 2) R)
    (heZ : eZ ∈ supportedOn (ZMod 2) R) : ¬Q.LogicalFailure DX DZ eX eZ := by
  rw [logicalXOn_eq_zero_iff, logicalZOn_eq_zero_iff] at hR
  obtain ⟨h1, h2⟩ := hDX eX heX
  obtain ⟨h3, h4⟩ := hDZ eZ heZ
  refine not_or.2 ⟨not_not.2 (hR.1 _ (add_mem heX h2) ?_), not_not.2 (hR.2 _ (add_mem heZ h4) ?_)⟩
  · rw [mulVec_add, h1, ← mulVec_add, bits_add_self, mulVec_zero]
  · rw [mulVec_add, h3, ← mulVec_add, bits_add_self, mulVec_zero]

/-- **Which losses can be corrected.** For a known set `R` of lost qubits there are decoders of
the two syndromes that are right for all errors on `R` if and only if `R` carries no nontrivial
logical operator of either type. -/
theorem exists_decoder_iff (Q : CSSCode ρ ρ' ι) (R : Finset ι) :
    (∃ (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2),
      ∀ eX ∈ supportedOn (ZMod 2) R, ∀ eZ ∈ supportedOn (ZMod 2) R,
        ¬Q.LogicalFailure DX DZ eX eZ) ↔ Q.logicalXOn R = 0 ∧ Q.logicalZOn R = 0 := by
  constructor
  · rw [logicalXOn_eq_zero_iff, logicalZOn_eq_zero_iff]
    rintro ⟨DX, DZ, h⟩
    have h0 := h 0 (zero_mem _) 0 (zero_mem _)
    simp only [LogicalFailure, mulVec_zero, zero_add, not_or, not_not] at h0
    refine ⟨fun c hc hs => ?_, fun c hc hs => ?_⟩
    · have h1 := h c hc 0 (zero_mem _)
      simp only [LogicalFailure, hs, not_or, not_not] at h1
      exact (Submodule.add_mem_iff_left _ h0.1).1 h1.1
    · have h1 := h 0 (zero_mem _) c hc
      simp only [LogicalFailure, hs, not_or, not_not] at h1
      exact (Submodule.add_mem_iff_left _ h0.2).1 h1.2
  · exact fun hR => ⟨lossDecoder Q.HZ R, lossDecoder Q.HX R, fun _ heX _ heZ =>
      Q.not_logicalFailure_of_logicalOn_eq_zero hR (isLossDecoder_lossDecoder _ _)
        (isLossDecoder_lossDecoder _ _) heX heZ⟩

end CSSCode

/-! ### Operators on the lost qubits -/

section Operators

variable {ι : Type*}

/-- `M` is an operator on the qubits of `R` tensored with the identity on the others: it does not
change the bits outside `R`, and its entries do not depend on them. -/
structure ActsOn (R : Finset ι) (M : Matrix (Bits ι) (Bits ι) ℂ) : Prop where
  apply_eq_zero : ∀ x y, x + y ∉ supportedOn (ZMod 2) R → M x y = 0
  apply_add : ∀ x y z, (∀ i ∈ R, z i = 0) → M (x + z) (y + z) = M x y

variable [Fintype ι] [DecidableEq ι]

/-- The coefficient of `X(a) Z(b)` in the expansion of `M` in Pauli operators. -/
noncomputable def pauliCoeff (M : Matrix (Bits ι) (Bits ι) ℂ) (e : PauliLabel ι) : ℂ :=
  ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ y, bitSign (e.2 ⬝ᵥ y) * M (y + e.1) y

/-- Every operator is a combination of Pauli operators. -/
theorem sum_pauliCoeff_smul (M : Matrix (Bits ι) (Bits ι) ℂ) :
    ∑ e, pauliCoeff M e • pauliXZ e = M := by
  have hsum : ∀ v : Bits ι, ∑ b : Bits ι, bitSign (b ⬝ᵥ v) =
      if v = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := fun v => by
    split
    · next h => simp [h, ZMod.card]
    · next h => simpa only [dotProduct_comm v] using sum_bitSign h
  have h2 : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
  ext x y
  have hxy : ∀ a : Bits ι, x = y + a ↔ a = y + x := fun a => by
    constructor <;> rintro rfl <;> rw [← add_assoc, bits_add_self, zero_add]
  simp only [Matrix.sum_apply, Matrix.smul_apply, pauliXZ, Matrix.of_apply, smul_eq_mul, mul_ite,
    mul_zero, hxy]
  rw [Fintype.sum_prod_type_right]
  simp only [sum_ite_eq', mem_univ, ite_true, pauliCoeff]
  calc ∑ b : Bits ι, ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
        (∑ z, bitSign (b ⬝ᵥ z) * M (z + (y + x)) z) * bitSign (b ⬝ᵥ y)
      = ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
          ∑ z, M (z + (y + x)) z * ∑ b : Bits ι, bitSign (b ⬝ᵥ (z + y)) := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => sum_congr rfl fun b _ => ?_
        rw [dotProduct_add, bitSign_add]; ring
    _ = M x y := by
        have hz : ∀ z : Bits ι, z + y = 0 ↔ z = y := fun z =>
          ⟨fun h => funext fun i => CharTwo.add_eq_zero.1 (congrFun h i),
            fun h => h ▸ bits_add_self z⟩
        simp only [hsum, hz, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        rw [← add_assoc, bits_add_self, zero_add, mul_comm (M x y), inv_mul_cancel_left₀ h2]

/-- An operator on the qubits of `R` contains only Pauli operators on `R`. -/
theorem ActsOn.pauliCoeff_eq_zero {R : Finset ι} {M : Matrix (Bits ι) (Bits ι) ℂ}
    (hM : ActsOn R M) {e : PauliLabel ι}
    (he : ¬(e.1 ∈ supportedOn (ZMod 2) R ∧ e.2 ∈ supportedOn (ZMod 2) R)) :
    pauliCoeff M e = 0 := by
  rw [pauliCoeff]
  refine mul_eq_zero_of_right _ ?_
  by_cases h1 : e.1 ∈ supportedOn (ZMod 2) R
  · have h2 : e.2 ∉ supportedOn (ZMod 2) R := fun h => he ⟨h1, h⟩
    rw [mem_supportedOn] at h2
    push Not at h2
    obtain ⟨i, hiR, hi⟩ := h2
    have hi1 : e.2 i = 1 := by
      have : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
      exact this _ hi
    have hshift : ∀ y : Bits ι, M (y + Pi.single i 1 + e.1) (y + Pi.single i 1) = M (y + e.1) y :=
      fun y => by
        rw [add_right_comm]
        refine hM.apply_add _ _ _ fun j hj => ?_
        have hne : j ≠ i := by rintro rfl; exact hiR hj
        exact Pi.single_eq_of_ne hne _
    have h3 := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Bits ι))
      fun y => bitSign (e.2 ⬝ᵥ y) * M (y + e.1) y
    simp only [Equiv.coe_addRight, hshift, dotProduct_add, dotProduct_single, hi1, mul_one,
      bitSign_add, bitSign_one, mul_neg, neg_mul, sum_neg_distrib] at h3
    linear_combination (-1 / 2 : ℂ) * h3
  · refine sum_eq_zero fun y _ => ?_
    rw [hM.apply_eq_zero _ _ (by rwa [add_right_comm, bits_add_self, zero_add]), mul_zero]

/-- The Kraus operators of discarding the qubits of `R` and replacing them by qubits in the state
`0`, labelled by bit strings `r`: the basis vector `y` is sent to `y` with the bits in `R` set to
`0` if its bits in `R` are those of `r`, and to zero otherwise. -/
def lossResetKraus (R : Finset ι) (r : Bits ι) : Matrix (Bits ι) (Bits ι) ℂ :=
  Matrix.of fun x y => if r = restr R y ∧ x = y + r then 1 else 0

omit [Fintype ι] in
/-- The part of a vector on `R` is supported on `R`. -/
theorem restr_mem_supportedOn (R : Finset ι) (y : Bits ι) :
    restr R y ∈ supportedOn (ZMod 2) R := fun i hi => by simp [restr, hi]

/-- Discarding the qubits of `R` acts on `R` only. -/
theorem actsOn_lossResetKraus (R : Finset ι) (r : Bits ι) : ActsOn R (lossResetKraus R r) := by
  constructor
  · intro x y h
    refine ite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    refine h ?_
    rw [add_right_comm, bits_add_self, zero_add]
    exact restr_mem_supportedOn R y
  · intro x y z hz
    have h1 : restr R (y + z) = restr R y := funext fun i => by
      by_cases hi : i ∈ R <;> simp [restr, hi, hz]
    have h2 : x + z = y + z + r ↔ x = y + r := by rw [add_right_comm, add_left_inj]
    simp only [lossResetKraus, Matrix.of_apply, h1, h2]

/-- Discarding the qubits of `R` preserves the trace. -/
theorem sum_lossResetKraus_conjTranspose_mul (R : Finset ι) :
    ∑ r, (lossResetKraus R r)ᴴ * lossResetKraus R r = 1 := by
  ext y y'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, lossResetKraus,
    Matrix.of_apply, Matrix.one_apply]
  rw [sum_eq_single (restr R y), sum_eq_single (y + restr R y)]
  · by_cases h : y = y'
    · subst h; simp
    · have : ¬(restr R y = restr R y' ∧ y + restr R y = y' + restr R y) := fun h1 =>
        h (add_right_cancel h1.2)
      simp [h]
  · intro x _ hx
    simp [hx]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

/-- The state after the qubits of `R` are discarded and replaced by qubits in the state `0`. -/
noncomputable def lossReset (R : Finset ι) (ω : Matrix (Bits ι) (Bits ι) ℂ) :
    Matrix (Bits ι) (Bits ι) ℂ :=
  ∑ r, lossResetKraus R r * ω * (lossResetKraus R r)ᴴ

/-- **Discarding the qubits of `R` keeps only the reduced state of the others.** The output is the
state `0` on `R` and the partial trace over `R` of the input on the other qubits. -/
theorem lossReset_apply (R : Finset ι) (ω : Matrix (Bits ι) (Bits ι) ℂ) (x x' : Bits ι) :
    lossReset R ω x x' =
      if restr R x = 0 ∧ restr R x' = 0 then ∑ r with restr R r = r, ω (x + r) (x' + r) else 0 := by
  have hr : ∀ x y r : Bits ι, (r = restr R y ∧ x = y + r) ↔
      (restr R r = r ∧ restr R x = 0) ∧ y = x + r := by
    intro x y r
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨?_, ?_⟩, by rw [add_assoc, bits_add_self, add_zero]⟩ <;> funext i <;>
        by_cases hi : i ∈ R <;> simp [restr, hi, CharTwo.add_self_eq_zero]
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      refine ⟨?_, by rw [add_assoc, bits_add_self, add_zero]⟩
      funext i
      have h3 := congrFun h1 i
      have h4 := congrFun h2 i
      by_cases hi : i ∈ R
      · simp only [restr, hi, ite_true, Pi.zero_apply] at h4
        simp [restr, hi, h4]
      · simp only [restr, hi, ite_false] at h3
        simp [restr, hi, ← h3]
  simp only [lossReset, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    lossResetKraus, Matrix.of_apply, hr, sum_filter]
  by_cases h : restr R x = 0 ∧ restr R x' = 0
  · rw [ite_eq_left h]
    refine sum_congr rfl fun r _ => ?_
    by_cases h1 : restr R r = r <;> simp [h.1, h.2, h1]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun r _ => ?_
    rcases not_and_or.1 h with h | h <;> simp [h]

/-- A Pauli operator on `R` only permutes the Kraus operators of the loss of `R`, up to signs. -/
theorem lossResetKraus_mul_pauliXZ {R : Finset ι} {e : PauliLabel ι}
    (h1 : e.1 ∈ supportedOn (ZMod 2) R) (h2 : e.2 ∈ supportedOn (ZMod 2) R) (r : Bits ι) :
    lossResetKraus R r * pauliXZ e =
      bitSign (e.2 ⬝ᵥ (r + e.1)) • lossResetKraus R (r + e.1) := by
  have hshift : ∀ y, restr R (y + e.1) = restr R y + e.1 := fun y => funext fun i => by
    by_cases hi : i ∈ R <;> simp [restr, hi, h1 i]
  have hdot : ∀ y, e.2 ⬝ᵥ restr R y = e.2 ⬝ᵥ y := fun y => sum_congr rfl fun i _ => by
    by_cases hi : i ∈ R <;> simp [restr, hi, h2 i]
  have hadd : ∀ a b : Bits ι, a + e.1 = b ↔ a = b + e.1 := fun a b => by
    constructor <;> rintro rfl <;> rw [add_assoc, bits_add_self, add_zero]
  ext x y
  simp only [lossResetKraus, pauliXZ, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, hshift, ite_mul, one_mul,
    zero_mul]
  by_cases hr : r = restr R y + e.1
  · subst hr
    have h3 : restr R y + e.1 + e.1 = restr R y := by rw [add_assoc, bits_add_self, add_zero]
    have h4 : y + e.1 + (restr R y + e.1) = y + restr R y := by
      rw [add_add_add_comm, bits_add_self, add_zero]
    rw [h3, hdot, h4]
    simp
  · rw [ite_eq_right fun h => hr h.1, ite_eq_right fun h => hr ((hadd _ _).1 h.1)]

/-- **A Pauli operator on the lost qubits leaves no trace.** If `S` is a product of Pauli operators
on `R`, the states `ω` and `S ω S†` are the same after the loss of `R`. -/
theorem lossReset_pauliXZ {R : Finset ι} {e : PauliLabel ι} (h1 : e.1 ∈ supportedOn (ZMod 2) R)
    (h2 : e.2 ∈ supportedOn (ZMod 2) R) (ω : Matrix (Bits ι) (Bits ι) ℂ) :
    lossReset R (pauliXZ e * ω * (pauliXZ e)ᴴ) = lossReset R ω := by
  unfold lossReset
  rw [← Equiv.sum_comp (Equiv.addRight e.1) fun r =>
    lossResetKraus R r * ω * (lossResetKraus R r)ᴴ]
  refine sum_congr rfl fun r _ => ?_
  calc _ = lossResetKraus R r * pauliXZ e * ω * (lossResetKraus R r * pauliXZ e)ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [lossResetKraus_mul_pauliXZ h1 h2, Matrix.conjTranspose_smul, star_bitSign]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, bitSign_mul_self, one_smul,
          Equiv.coe_addRight]

end Operators

/-! ### Recovery of states -/

namespace CSSCode

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [Fintype ρ'] [DecidableEq ρ]
  [DecidableEq ρ'] {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ}

/-- The recovery after the outcome `σ` has the probability of the projector on `σ`. -/
theorem recoveryOperator_conjTranspose_mul (Q : CSSCode ρ ρ' ι)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) (σ : Syndrome ρ ρ') :
    (Q.recoveryOperator DX DZ σ)ᴴ * Q.recoveryOperator DX DZ σ = Q.syndromeProjector σ := by
  rw [recoveryOperator, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliXZ _)ᴴ, pauliXZ_isometry, Matrix.one_mul,
    (Q.syndromeProjector_isHermitian σ).eq, syndromeProjector_mul, ite_eq_left rfl]

/-- **The recovery preserves the trace** of all states, also outside the code. This is
`isRectKrausChannel_recoveryKraus` without a numbering of the basis. -/
theorem sum_recoveryOperator_conjTranspose_mul (Q : CSSCode ρ ρ' ι)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) :
    ∑ σ, (Q.recoveryOperator DX DZ σ)ᴴ * Q.recoveryOperator DX DZ σ = 1 := by
  simp only [recoveryOperator_conjTranspose_mul, sum_syndromeProjector]

/-- After an operator on a known set `R` without logical operators, each outcome of the check
measurement followed by its correction returns the encoded state, up to a number that does not
depend on the state. -/
theorem exists_recoveryOperator_mul_eq (Q : CSSCode ρ ρ' ι) {R : Finset ι}
    (hR : Q.logicalXOn R = 0 ∧ Q.logicalZOn R = 0) {DX : (ρ' → ZMod 2) → ι → ZMod 2}
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDX : IsLossDecoder Q.HZ R DX)
    (hDZ : IsLossDecoder Q.HX R DZ) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {M : Matrix (Bits ι) (Bits ι) ℂ} (hM : ActsOn R M) (σ : Syndrome ρ ρ') :
    ∃ c : ℂ, Q.recoveryOperator DX DZ σ * (M * V) = c • V := by
  refine ⟨∑ e, pauliCoeff M e *
    if σ = Q.syndromeOf e then bitSign (DZ (Q.HX *ᵥ e.2) ⬝ᵥ e.1) else 0, ?_⟩
  conv_lhs => rw [← sum_pauliCoeff_smul M]
  rw [Matrix.sum_mul, Matrix.mul_sum, sum_smul]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e.1 ∈ supportedOn (ZMod 2) R ∧ e.2 ∈ supportedOn (ZMod 2) R
  · have hres : Q.residual DX DZ e.1 e.2 ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ) := by
      have h := Q.not_logicalFailure_of_logicalOn_eq_zero hR hDX hDZ he.1 he.2
      rwa [logicalFailure_iff, not_not] at h
    rw [Matrix.smul_mul, Matrix.mul_smul, recoveryOperator_mul_encoded Q DX DZ hV,
      hV.pauliXZ_mul Q.rowSpace_orthogonal hres, mul_smul]
    split <;> simp
  · rw [hM.pauliCoeff_eq_zero he]; simp

/-- After a channel on a set `R` without logical operators, each Kraus operator followed by each
outcome of the recovery is a number on the code, and the squares of these numbers add up to one. -/
theorem exists_recovery_coefficients (Q : CSSCode ρ ρ' ι) {R : Finset ι}
    (hR : Q.logicalXOn R = 0 ∧ Q.logicalZOn R = 0) {DX : (ρ' → ZMod 2) → ι → ZMod 2}
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDX : IsLossDecoder Q.HZ R DX)
    (hDZ : IsLossDecoder Q.HX R DZ) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {κ : Type*} [Fintype κ] {N : κ → Matrix (Bits ι) (Bits ι) ℂ} (hN : ∀ k, ActsOn R (N k))
    (hN1 : ∑ k, (N k)ᴴ * N k = 1) :
    ∃ c : κ → Syndrome ρ ρ' → ℂ, (∀ k σ, Q.recoveryOperator DX DZ σ * (N k * V) = c k σ • V) ∧
      ∑ k, ∑ σ, c k σ * star (c k σ) = 1 := by
  choose c hc using fun k σ => Q.exists_recoveryOperator_mul_eq hR hDX hDZ hV (hN k) σ
  refine ⟨c, hc, ?_⟩
  -- the squares of the numbers add up to one because all maps preserve the trace
  have h1 : ∑ k, ∑ σ, (Q.recoveryOperator DX DZ σ * (N k * V))ᴴ *
      (Q.recoveryOperator DX DZ σ * (N k * V)) = 1 := by
    have h2 : ∀ k, ∑ σ, (Q.recoveryOperator DX DZ σ * (N k * V))ᴴ *
        (Q.recoveryOperator DX DZ σ * (N k * V)) = Vᴴ * ((N k)ᴴ * N k) * V := fun k => by
      calc _ = ∑ σ, (N k * V)ᴴ * ((Q.recoveryOperator DX DZ σ)ᴴ *
              Q.recoveryOperator DX DZ σ) * (N k * V) :=
            sum_congr rfl fun σ _ => by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by
              rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_recoveryOperator_conjTranspose_mul,
                Matrix.mul_one, Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
    rw [sum_congr rfl fun k _ => h2 k, ← Matrix.sum_mul, ← Matrix.mul_sum, hN1, Matrix.mul_one,
      hV.isometry]
  have := hV.neZero
  have h4 := congrFun (congrFun h1 0) 0
  simpa only [hc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hV.isometry,
    smul_smul, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] using h4

/-- **Exact recovery of encoded states from a known loss without logical operators.** Let the set
`R` carry no nontrivial logical operator of either type, which by `exists_decoder_iff` is the
condition for correct decoders, and let any channel with Kraus operators `N k` act on `R`.
Measuring all checks and applying corrections on `R` with the measured syndromes returns every
encoded state exactly, for every joint state `τ` of the encoded system and a reference. The left
side is the composition of encoding, noise, measurement and correction. -/
theorem recovery_of_logicalOn_eq_zero (Q : CSSCode ρ ρ' ι) {R : Finset ι}
    (hR : Q.logicalXOn R = 0 ∧ Q.logicalZOn R = 0) {DX : (ρ' → ZMod 2) → ι → ZMod 2}
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDX : IsLossDecoder Q.HZ R DX)
    (hDZ : IsLossDecoder Q.HX R DZ) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {κ : Type*} [Fintype κ] {N : κ → Matrix (Bits ι) (Bits ι) ℂ} (hN : ∀ k, ActsOn R (N k))
    (hN1 : ∑ k, (N k)ᴴ * N k = 1) {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    ∑ k, ∑ σ, applyLeft (Q.recoveryOperator DX DZ σ * (N k * V)) τ = applyLeft V τ := by
  obtain ⟨c, hc, h3⟩ := Q.exists_recovery_coefficients hR hDX hDZ hV hN hN1
  simp only [hc, applyLeft_smul]
  simp only [← sum_smul, h3, one_smul]

/-- **Exact recovery of encoded states from a loss below the distance.** The case of
`recovery_of_logicalOn_eq_zero` in which the code has distance at least `d` and the known set `R`
has fewer than `d` qubits. -/
theorem recovery_of_loss (Q : CSSCode ρ ρ' ι) {d : ℕ} (hd : Q.DistanceAtLeast d)
    {R : Finset ι} (hR : R.card < d) {DX : (ρ' → ZMod 2) → ι → ZMod 2}
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDX : IsLossDecoder Q.HZ R DX)
    (hDZ : IsLossDecoder Q.HX R DZ) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {κ : Type*} [Fintype κ] {N : κ → Matrix (Bits ι) (Bits ι) ℂ} (hN : ∀ k, ActsOn R (N k))
    (hN1 : ∑ k, (N k)ᴴ * N k = 1) {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    ∑ k, ∑ σ, applyLeft (Q.recoveryOperator DX DZ σ * (N k * V)) τ = applyLeft V τ :=
  Q.recovery_of_logicalOn_eq_zero (Q.logicalOn_eq_zero_of_card_lt hd hR) hDX hDZ hV hN hN1 τ

end CSSCode

/-! ### Losses that no channel corrects -/

section Sharpness

open QuantumNetwork
open scoped ComplexOrder

/-- A traceless unitary matrix whose square is a phase sends some unit vector to an orthogonal
one. -/
private theorem exists_unit_orthogonal {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℂ} {l : ℂ}
    (hl : star l * l = 1) (hM : Mᴴ * M = 1) (hM2 : M * M = (l * l) • 1) (ht : M.trace = 0) :
    ∃ ψ : Fin n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ star ψ ⬝ᵥ (M *ᵥ ψ) = 0 := by
  have hl0 : l ≠ 0 := fun h => by simp [h] at hl
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  -- an eigenvector for each of the two eigenvalues `± l`
  have hex : ∀ s : ℂ, s ≠ 0 → s * s = l * l → ∃ u : Fin n → ℂ, u ≠ 0 ∧ M *ᵥ u = s • u := by
    intro s hs hsl
    have h0 : M + s • (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := fun h => by
      have h1 := congrArg Matrix.trace h
      rw [Matrix.trace_add, ht, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, zero_add,
        Matrix.trace_zero, smul_eq_mul] at h1
      exact mul_ne_zero hs hn h1
    obtain ⟨x, hx⟩ : ∃ x, (M + s • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (Matrix.ext_of_mulVec_single fun i => by rw [hcon, Matrix.zero_mulVec])
    refine ⟨_, hx, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, Matrix.mul_add, hM2, smul_add, smul_smul, hsl,
      Matrix.mul_smul, Matrix.mul_one, add_comm]
  obtain ⟨u, hu, hMu⟩ := hex l hl0 rfl
  obtain ⟨v, hv, hMv⟩ := hex (-l) (neg_ne_zero.2 hl0) (by ring)
  have huv : star u ⬝ᵥ v = 0 := by
    have h1 : star (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = star u ⬝ᵥ v := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM,
        Matrix.one_mulVec]
    rw [hMu, hMv, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    linear_combination (-1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * (star u ⬝ᵥ v) * hl
  have hvu : star v ⬝ᵥ u = 0 := by rw [star_dotProduct, huv, star_zero]
  have ha := dotProduct_star_self_pos_iff.2 hu
  have hb := dotProduct_star_self_pos_iff.2 hv
  obtain ⟨a, ha0, hau⟩ : ∃ a : ℝ, 0 < a ∧ star u ⬝ᵥ u = a :=
    ⟨_, (Complex.pos_iff.1 ha).1, Complex.ext rfl (Complex.pos_iff.1 ha).2.symm⟩
  obtain ⟨b, hb0, hbv⟩ : ∃ b : ℝ, 0 < b ∧ star v ⬝ᵥ v = b :=
    ⟨_, (Complex.pos_iff.1 hb).1, Complex.ext rfl (Complex.pos_iff.1 hb).2.symm⟩
  set p : ℝ := 1 / √(2 * a) with hp
  set q : ℝ := 1 / √(2 * b) with hq
  have hpa : ((p : ℂ) * p) * a = 1 / 2 := by
    have h : p * p * a = 1 / 2 := by
      rw [hp, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; field_simp
    have h' := congrArg Complex.ofReal h
    push_cast at h'
    exact h'
  have hqb : ((q : ℂ) * q) * b = 1 / 2 := by
    have h : q * q * b = 1 / 2 := by
      rw [hq, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; field_simp
    have h' := congrArg Complex.ofReal h
    push_cast at h'
    exact h'
  have hstar : ∀ r : ℝ, star (r : ℂ) = r := Complex.conj_ofReal
  refine ⟨(p : ℂ) • u + (q : ℂ) • v, ?_, ?_⟩
  · simp only [star_add, star_smul, hstar, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, huv, hvu, hau, hbv]
    linear_combination hpa + hqb
  · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hMu, hMv, star_add, star_smul, hstar,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, huv, hvu, hau,
      hbv]
    linear_combination l * hpa - l * hqb

/-- A channel given by Kraus operators preserves the trace. -/
private theorem trace_kraus {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    {A : κ → Matrix μ μ ℂ} (hA : ∑ k, (A k)ᴴ * A k = 1) (ω : Matrix μ μ ℂ) :
    (∑ k, A k * ω * (A k)ᴴ).trace = ω.trace := by
  have h : ∀ k, (A k * ω * (A k)ᴴ).trace = ((A k)ᴴ * A k * ω).trace := fun k => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [Matrix.trace_sum, sum_congr rfl fun k _ => h k, ← Matrix.trace_sum, ← Matrix.sum_mul, hA,
    Matrix.one_mul]

/-- Two orthonormal states have expectation values in a state `σ` that add up to at most its
trace. -/
private theorem add_expectation_le {κ : Type*} [Fintype κ] [DecidableEq κ] {σ : Matrix κ κ ℂ}
    (hσ : σ.PosSemidef) {f g : κ → ℂ} (hf : star f ⬝ᵥ f = 1) (hg : star g ⬝ᵥ g = 1)
    (hfg : star f ⬝ᵥ g = 0) :
    (star f ⬝ᵥ (σ *ᵥ f)).re + (star g ⬝ᵥ (σ *ᵥ g)).re ≤ σ.trace.re := by
  have hgf : star g ⬝ᵥ f = 0 := by rw [star_dotProduct, hfg, star_zero]
  set P : Matrix κ κ ℂ := vecMulVec f (star f) + vecMulVec g (star g) with hP
  have hPH : Pᴴ = P := by
    rw [hP, conjTranspose_add, conjTranspose_vecMulVec, conjTranspose_vecMulVec, star_star,
      star_star]
  have hPP : P * P = P := by
    rw [hP]
    simp only [Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec, hf, hg, hfg, hgf, one_smul,
      zero_smul, add_zero, zero_add, vecMulVec_zero]
  have h0 : (0 : ℂ) ≤ (σ * (1 - P)).trace :=
    trace_mul_nonneg hσ (one_sub_posSemidef_of_projection hPH hPP)
  have htr : ∀ f : κ → ℂ, (σ * vecMulVec f (star f)).trace = star f ⬝ᵥ (σ *ᵥ f) := fun f => by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [Matrix.mul_sub, Matrix.mul_one, hP, Matrix.mul_add, trace_sub, trace_add, htr, htr] at h0
  have h1 := (Complex.le_def.1 h0).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.add_re] at h1
  linarith

namespace CSSCode

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [Fintype ρ'] [DecidableEq ρ]
  [DecidableEq ρ'] {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ}

/-- **The loss of a logical operator makes two orthogonal states equal.** Let `S` be a Pauli
operator on the set `R` that commutes with all checks and is not a stabilizer. Then there is an
encoded state `φ` of norm one such that `S φ` is an encoded state orthogonal to `φ` and the loss of
`R` sends both to the same state. Encoded states are written as `V ψ`. -/
theorem exists_indistinguishable_states (Q : CSSCode ρ ρ' ι)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) {R : Finset ι} {e : PauliLabel ι}
    (h1 : e.1 ∈ supportedOn (ZMod 2) R) (h2 : e.2 ∈ supportedOn (ZMod 2) R)
    (hs : Q.syndromeOf e = 0) (he : e ∉ (rowSpace Q.HX).prod (rowSpace Q.HZ)) :
    ∃ ψ ψ' : Fin n → ℂ, V *ᵥ ψ' = pauliXZ e *ᵥ (V *ᵥ ψ) ∧ star ψ ⬝ᵥ ψ = 1 ∧ star ψ' ⬝ᵥ ψ' = 1 ∧
      star ψ ⬝ᵥ ψ' = 0 ∧
      lossReset R (vecMulVec (V *ᵥ ψ) (star (V *ᵥ ψ))) =
        lossReset R (vecMulVec (V *ᵥ ψ') (star (V *ᵥ ψ'))) := by
  have := hV.neZero
  set S := pauliXZ e with hS
  set M := Vᴴ * (S * V) with hM
  -- the operator maps the code space to itself
  have hSV : V * M = S * V := by
    have h := Q.syndromeProjector_mul_encoded hV 0 e
    rwa [hs, ite_eq_left rfl, syndromeProjector_zero, ← hV.range, Matrix.mul_assoc] at h
  have hMM : Mᴴ * M = 1 := by
    have h : Mᴴ * M = (V * M)ᴴ * (V * M) := by
      rw [Matrix.conjTranspose_mul V M, Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc Vᴴ, hV.isometry,
        Matrix.one_mul]
    rw [h, hSV, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ,
      pauliXZ_isometry, Matrix.one_mul, hV.isometry]
  have hM2 : M * M = bitSign (e.2 ⬝ᵥ e.1) • 1 := by
    have h : e + e = 0 := Prod.ext (bits_add_self _) (bits_add_self _)
    calc M * M = Vᴴ * (S * (V * M)) := by rw [hM]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * (S * S * V) := by rw [hSV]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hS, FaultTolerance.pauliXZ_mul, h, pauliXZ_zero, Matrix.smul_mul, Matrix.one_mul,
            Matrix.mul_smul, hV.isometry]
  have ht : M.trace = 0 := by
    have h := hV.trace_compression he
    have h' := congrArg star h
    rwa [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      star_zero] at h'
  obtain ⟨l, hl, hl2⟩ : ∃ l : ℂ, star l * l = 1 ∧ bitSign (e.2 ⬝ᵥ e.1) = l * l := by
    have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h (e.2 ⬝ᵥ e.1) with h | h
    · exact ⟨1, by simp, by rw [h, bitSign_zero, mul_one]⟩
    · exact ⟨Complex.I, by simp, by rw [h, bitSign_one, Complex.I_mul_I]⟩
  rw [hl2] at hM2
  obtain ⟨ψ, hψ, hψ'⟩ := exists_unit_orthogonal hl hMM hM2 ht
  have hφ : V *ᵥ (M *ᵥ ψ) = S *ᵥ (V *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec, hSV, ← Matrix.mulVec_mulVec]
  refine ⟨ψ, M *ᵥ ψ, hφ, hψ, ?_, hψ', ?_⟩
  · rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hMM,
      Matrix.one_mulVec, hψ]
  · have h : vecMulVec (S *ᵥ (V *ᵥ ψ)) (star (S *ᵥ (V *ᵥ ψ))) =
        S * vecMulVec (V *ᵥ ψ) (star (V *ᵥ ψ)) * Sᴴ := by
      rw [mul_vecMulVec, vecMulVec_mul, Matrix.star_mulVec]
    rw [hφ, h, hS, lossReset_pauliXZ h1 h2]

omit [Fintype ρ] [Fintype ρ'] [DecidableEq ρ] [DecidableEq ρ'] in
/-- **No channel tells the two states apart.** Let two orthonormal encoded states become equal when
`R` is discarded. Then any channel `W` applied afterwards returns them with fidelities that add up
to at most one. So one of the fidelities is at most `1/2`, and no channel returns both states. -/
theorem add_fidelity_le_one (hV : Vᴴ * V = 1) {R : Finset ι} {ψ ψ' : Fin n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hψ' : star ψ' ⬝ᵥ ψ' = 1) (h0 : star ψ ⬝ᵥ ψ' = 0)
    (h : lossReset R (vecMulVec (V *ᵥ ψ) (star (V *ᵥ ψ))) =
      lossReset R (vecMulVec (V *ᵥ ψ') (star (V *ᵥ ψ')))) {κ : Type*} [Fintype κ]
    {W : κ → Matrix (Bits ι) (Bits ι) ℂ} (hW : ∑ k, (W k)ᴴ * W k = 1) :
    (star (V *ᵥ ψ) ⬝ᵥ ((∑ k, W k * lossReset R (vecMulVec (V *ᵥ ψ) (star (V *ᵥ ψ))) * (W k)ᴴ) *ᵥ
        (V *ᵥ ψ))).re +
      (star (V *ᵥ ψ') ⬝ᵥ ((∑ k, W k * lossReset R (vecMulVec (V *ᵥ ψ') (star (V *ᵥ ψ'))) *
        (W k)ᴴ) *ᵥ (V *ᵥ ψ'))).re ≤ 1 := by
  have hdot : ∀ a b : Fin n → ℂ, star (V *ᵥ a) ⬝ᵥ (V *ᵥ b) = star a ⬝ᵥ b := fun a b => by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV,
      Matrix.one_mulVec]
  rw [← h]
  set ω := vecMulVec (V *ᵥ ψ) (star (V *ᵥ ψ)) with hω
  have hω1 : ω.trace = 1 := by rw [hω, trace_vecMulVec, dotProduct_comm, hdot, hψ]
  have hpsd : (∑ k, W k * lossReset R ω * (W k)ᴴ).PosSemidef :=
    posSemidef_sum _ fun k _ => (posSemidef_sum _ fun r _ =>
      (posSemidef_vecMulVec_self_star _).mul_mul_conjTranspose_same _).mul_mul_conjTranspose_same _
  refine (add_expectation_le hpsd ((hdot _ _).trans hψ) ((hdot _ _).trans hψ')
    ((hdot _ _).trans h0)).trans_eq ?_
  rw [trace_kraus hW, lossReset, trace_kraus (sum_lossResetKraus_conjTranspose_mul R), hω1,
    Complex.one_re]

/-- **Which losses a channel can undo.** Let the qubits of a known set `R` be discarded. Some
channel `W` returns every encoded state if and only if `R` carries no nontrivial logical operator
of `X` type or of `Z` type. If it does not, `recovery_of_logicalOn_eq_zero` gives the channel, and
it also restores entanglement with a reference. -/
theorem exists_recovery_channel_iff (Q : CSSCode ρ ρ' ι)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (R : Finset ι) :
    (∃ (m : ℕ) (W : Fin m → Matrix (Bits ι) (Bits ι) ℂ), ∑ k, (W k)ᴴ * W k = 1 ∧
      ∀ τ : Matrix (Fin n) (Fin n) ℂ, IsDensityOperator τ →
        ∑ k, W k * lossReset R (V * τ * Vᴴ) * (W k)ᴴ = V * τ * Vᴴ) ↔
      Q.logicalXOn R = 0 ∧ Q.logicalZOn R = 0 := by
  constructor
  · rintro ⟨m, W, hW, hrec⟩
    have key : ∀ e : PauliLabel ι, e.1 ∈ supportedOn (ZMod 2) R → e.2 ∈ supportedOn (ZMod 2) R →
        Q.syndromeOf e = 0 → e ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ) := by
      intro e h1 h2 hs
      by_contra he
      obtain ⟨ψ, ψ', -, hψ, hψ', h0, heq⟩ := Q.exists_indistinguishable_states hV h1 h2 hs he
      have hle := add_fidelity_le_one hV.isometry hψ hψ' h0 heq hW
      have hone : ∀ ψ : Fin n → ℂ, star ψ ⬝ᵥ ψ = 1 → star (V *ᵥ ψ) ⬝ᵥ
          ((∑ k, W k * lossReset R (vecMulVec (V *ᵥ ψ) (star (V *ᵥ ψ))) * (W k)ᴴ) *ᵥ
            (V *ᵥ ψ)) = 1 := by
        intro ψ hψ
        have h3 : vecMulVec (V *ᵥ ψ) (star (V *ᵥ ψ)) = V * vecMulVec ψ (star ψ) * Vᴴ := by
          rw [mul_vecMulVec, vecMulVec_mul, Matrix.star_mulVec]
        have h4 := hrec (vecMulVec ψ (star ψ)) ⟨posSemidef_vecMulVec_self_star _, by
          rw [trace_vecMulVec, dotProduct_comm, hψ]⟩
        have h5 : star (V *ᵥ ψ) ⬝ᵥ (V *ᵥ ψ) = 1 := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV.isometry,
            Matrix.one_mulVec, hψ]
        rw [← h3] at h4
        rw [h4, vecMulVec_mulVec, h5]
        simpa using h5
      rw [hone ψ hψ, hone ψ' hψ', Complex.one_re] at hle
      norm_num at hle
    rw [logicalXOn_eq_zero_iff, logicalZOn_eq_zero_iff]
    exact ⟨fun c hc hs => (key (c, 0) hc (zero_mem _) (Prod.ext hs (mulVec_zero _))).1,
      fun c hc hs => (key (0, c) (zero_mem _) hc (Prod.ext (mulVec_zero _) hs)).2⟩
  · intro hR
    obtain ⟨c, hc, h1⟩ := Q.exists_recovery_coefficients hR (isLossDecoder_lossDecoder _ _)
      (isLossDecoder_lossDecoder _ _) hV (actsOn_lossResetKraus R)
      (sum_lossResetKraus_conjTranspose_mul R)
    set K := Q.recoveryOperator (lossDecoder Q.HZ R) (lossDecoder Q.HX R) with hK
    refine ⟨_, fun k => K ((Fintype.equivFin _).symm k), ?_, fun τ _ => ?_⟩
    · rw [(Fintype.equivFin (Syndrome ρ ρ')).symm.sum_comp fun σ => (K σ)ᴴ * K σ]
      exact Q.sum_recoveryOperator_conjTranspose_mul _ _
    · rw [(Fintype.equivFin (Syndrome ρ ρ')).symm.sum_comp fun σ =>
        K σ * lossReset R (V * τ * Vᴴ) * (K σ)ᴴ]
      have h2 : ∀ r σ, K σ * (lossResetKraus R r * (V * τ * Vᴴ) * (lossResetKraus R r)ᴴ) * (K σ)ᴴ =
          (c r σ * star (c r σ)) • (V * τ * Vᴴ) := fun r σ => by
        calc _ = K σ * (lossResetKraus R r * V) * τ * (K σ * (lossResetKraus R r * V))ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = _ := by
              rw [hc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
                smul_smul]
      simp only [lossReset, Matrix.mul_sum, Matrix.sum_mul, h2]
      rw [sum_comm]
      simp only [← sum_smul, h1, one_smul]

end CSSCode

end Sharpness

/-! ### The toric code -/

namespace ToricCode

/-- **Every loss of fewer than `L` qubits of the toric code is corrected.** The qubits of `R` are
discarded and replaced by qubits in the state `0`. Measuring all checks and applying the
corrections of `lossDecoder` returns every encoded state exactly, also when it is entangled with
a reference system. -/
theorem toric_recovery_of_loss (L : ℕ) [NeZero L] {R : Finset (Edge L)} (hR : R.card < L) {n : ℕ}
    {V : Matrix (Bits (Edge L)) (Fin n) ℂ}
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V)
    {α : Type*} [Fintype α] [DecidableEq α] (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    ∑ r, ∑ σ, applyLeft ((code L).recoveryOperator (lossDecoder (code L).HZ R)
      (lossDecoder (code L).HX R) σ * (lossResetKraus R r * V)) τ = applyLeft V τ :=
  (code L).recovery_of_loss (distanceAtLeast L) hR (isLossDecoder_lossDecoder _ _)
    (isLossDecoder_lossDecoder _ _) hV (actsOn_lossResetKraus R)
    (sum_lossResetKraus_conjTranspose_mul R) τ

/-- **The bound `L` on the size of the loss is sharp for pairs of decoders.** There are `L` qubits
such that every pair of decoders, one for each of the two syndromes, leaves a logical failure for
some error on these qubits. For all channels see `exists_indistinguishable_states_of_loop`. -/
theorem exists_uncorrectable_loss (L : ℕ) [NeZero L] :
    ∃ R : Finset (Edge L), R.card = L ∧ ∀ DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2,
      ∃ eX ∈ supportedOn (ZMod 2) R, ∃ eZ ∈ supportedOn (ZMod 2) R,
        (code L).LogicalFailure DX DZ eX eZ := by
  obtain ⟨c, hc, hW, hcard⟩ := exists_logical_card_eq L
  refine ⟨binSupp c, hcard, fun DX DZ => ?_⟩
  by_contra hcon
  push Not at hcon
  have h := ((code L).exists_decoder_iff (binSupp c)).1 ⟨DX, DZ, hcon⟩
  exact hW (((code L).logicalZOn_eq_zero_iff _).1 h.2 c
    (fun i hi => by simpa using hi) hc)

/-- A straight closed loop on the `L × L` torus has `L` edges. -/
theorem card_binSupp_primalLoop {L : ℕ} [NeZero L] (b : Bool) (t : ZMod L) :
    (binSupp (primalLoop b t)).card = L := by
  have h : binSupp (primalLoop b t) =
      univ.image fun x : ZMod L => ((if b then (t, x) else (x, t)), b) := by
    ext ⟨⟨x, y⟩, b'⟩
    cases b <;> cases b' <;> simp [primalLoop, eq_comm]
  rw [h, card_image_of_injective, card_univ, ZMod.card]
  intro x y hxy
  cases b <;> simpa using hxy

/-- **The loss of a straight closed loop of `L` edges is not corrected by any channel.** There are
two orthonormal encoded states that the loss of the loop sends to the same state: `lossReset`, which
discards the qubits of the loop and replaces them, gives the same matrix for both. Every channel `W`
applied afterwards returns them with fidelities that add up to at most one. This last part follows
from the equality of the two states after the loss (`CSSCode.add_fidelity_le_one`) and is stated for
convenience. With
`toric_recovery_of_loss` this shows that `L` is the exact size of the smallest loss that cannot be
undone. -/
theorem exists_indistinguishable_states_of_loop {L : ℕ} [NeZero L] (b : Bool) (t : ZMod L) {n : ℕ}
    {V : Matrix (Bits (Edge L)) (Fin n) ℂ}
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V) :
    (binSupp (primalLoop b t)).card = L ∧
    ∃ ψ ψ' : Fin n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ star ψ' ⬝ᵥ ψ' = 1 ∧ star ψ ⬝ᵥ ψ' = 0 ∧
      lossReset (binSupp (primalLoop b t)) (vecMulVec (V *ᵥ ψ) (star (V *ᵥ ψ))) =
        lossReset (binSupp (primalLoop b t)) (vecMulVec (V *ᵥ ψ') (star (V *ᵥ ψ'))) ∧
      ∀ (m : ℕ) (W : Fin m → Matrix (Bits (Edge L)) (Bits (Edge L)) ℂ), ∑ k, (W k)ᴴ * W k = 1 →
        (star (V *ᵥ ψ) ⬝ᵥ ((∑ k, W k * lossReset (binSupp (primalLoop b t))
          (vecMulVec (V *ᵥ ψ) (star (V *ᵥ ψ))) * (W k)ᴴ) *ᵥ (V *ᵥ ψ))).re +
        (star (V *ᵥ ψ') ⬝ᵥ ((∑ k, W k * lossReset (binSupp (primalLoop b t))
          (vecMulVec (V *ᵥ ψ') (star (V *ᵥ ψ'))) * (W k)ᴴ) *ᵥ (V *ᵥ ψ'))).re ≤ 1 := by
  refine ⟨card_binSupp_primalLoop b t, ?_⟩
  have hc := CSSCode.mem_cycleZ.1 (primalLoop_mem_cycleZ b t)
  have hW : primalLoop b t ∉ CSSCode.rowSpace (code L).HZ := fun h => by
    have h1 := (windingZ_eq_zero_iff hc).2 h
    rw [windingZ_primalLoop] at h1
    cases b <;> simp at h1
  obtain ⟨ψ, ψ', -, hψ, hψ', h0, heq⟩ := (code L).exists_indistinguishable_states hV
    (R := binSupp (primalLoop b t)) (e := (0, primalLoop b t)) (zero_mem _)
    (fun i hi => by simpa using hi) (Prod.ext (mulVec_zero _) hc) fun h => hW h.2
  exact ⟨ψ, ψ', hψ, hψ', h0, heq, fun m W hW' =>
    CSSCode.add_fidelity_le_one hV.isometry hψ hψ' h0 heq hW'⟩

/-- On the `2 × 2` torus the two horizontal edges at `(0, 0)` and `(1, 1)` carry no nontrivial
logical operator of either type. -/
theorem logicalOn_two_edges_eq_zero :
    (code 2).logicalXOn {((0, 0), false), ((1, 1), false)} = 0 ∧
      (code 2).logicalZOn {((0, 0), false), ((1, 1), false)} = 0 := by
  rw [CSSCode.logicalXOn_eq_zero_iff, CSSCode.logicalZOn_eq_zero_iff]
  have hz : ∀ c ∈ supportedOn (ZMod 2) ({((0, 0), false), ((1, 1), false)} : Finset (Edge 2)),
      ∀ e : Edge 2, e ≠ ((0, 0), false) → e ≠ ((1, 1), false) → c e = 0 :=
    fun c hc e h1 h2 => hc e (by simp [h1, h2])
  have key : ∀ c ∈ supportedOn (ZMod 2) ({((0, 0), false), ((1, 1), false)} : Finset (Edge 2)),
      c ((0, 0), false) = 0 → c ((1, 1), false) = 0 → c = 0 := fun c hc h1 h2 => funext fun e => by
    by_cases h3 : e = ((0, 0), false)
    · rw [h3, h1]; rfl
    · by_cases h4 : e = ((1, 1), false)
      · rw [h4, h2]; rfl
      · exact hz c hc e h3 h4
  -- each of the two edges has a star and a face that do not contain the other edge
  constructor <;> intro c hc hs
  · have h : ∀ s : Site 2, (starMatrix *ᵥ (c ∘ dual)) s = 0 := fun s =>
      (starMatrix_mulVec_dual c s).trans (congrFun hs _)
    have hd : ∀ e : Edge 2, dual e ≠ ((0, 0), false) → dual e ≠ ((1, 1), false) →
        (c ∘ dual) e = 0 := fun e => hz c hc (dual e)
    have h1 : (c ∘ dual) ((0, 0), false) + (c ∘ dual) ((0 - 1, 0), false) +
        ((c ∘ dual) ((0, 0), true) + (c ∘ dual) ((0, 0 - 1), true)) = 0 :=
      (starMatrix_mulVec _ _).symm.trans (h (0, 0))
    have h2 : (c ∘ dual) ((1, 1), false) + (c ∘ dual) ((1 - 1, 1), false) +
        ((c ∘ dual) ((1, 1), true) + (c ∘ dual) ((1, 1 - 1), true)) = 0 :=
      (starMatrix_mulVec _ _).symm.trans (h (1, 1))
    rw [hd ((0, 0), false) (by decide) (by decide), hd ((0 - 1, 0), false) (by decide) (by decide),
      hd ((0, 0 - 1), true) (by decide) (by decide), add_zero, add_zero, zero_add] at h1
    rw [hd ((1, 1), false) (by decide) (by decide), hd ((1 - 1, 1), false) (by decide) (by decide),
      hd ((1, 1 - 1), true) (by decide) (by decide), add_zero, add_zero, zero_add] at h2
    rw [key c hc h1 h2]
    exact zero_mem _
  · have h1 : c ((0, 0), false) + c ((0 - 1, 0), false) +
        (c ((0, 0), true) + c ((0, 0 - 1), true)) = 0 :=
      (starMatrix_mulVec _ _).symm.trans (congrFun hs (0, 0))
    have h2 : c ((1, 1), false) + c ((1 - 1, 1), false) +
        (c ((1, 1), true) + c ((1, 1 - 1), true)) = 0 :=
      (starMatrix_mulVec _ _).symm.trans (congrFun hs (1, 1))
    rw [hz c hc ((0 - 1, 0), false) (by decide) (by decide),
      hz c hc ((0, 0), true) (by decide) (by decide),
      hz c hc ((0, 0 - 1), true) (by decide) (by decide), add_zero, add_zero, add_zero] at h1
    rw [hz c hc ((1 - 1, 1), false) (by decide) (by decide),
      hz c hc ((1, 1), true) (by decide) (by decide),
      hz c hc ((1, 1 - 1), true) (by decide) (by decide), add_zero, add_zero, add_zero] at h2
    rw [key c hc h1 h2]
    exact zero_mem _

/-- **A correctable loss that is not below the distance.** On the `2 × 2` torus, whose distance is
two, let the two horizontal edges at `(0, 0)` and `(1, 1)` be discarded and replaced by qubits in
the state `0`. Measuring all checks and applying the corrections of `lossDecoder` returns every
encoded state exactly, also when it is entangled with a reference system.
`toric_recovery_of_loss` does not apply, because the number of lost qubits is not below two. -/
theorem recovery_two_edges {n : ℕ} {V : Matrix (Bits (Edge 2)) (Fin n) ℂ}
    (hV : IsCodeIsometry (CSSCode.rowSpace (code 2).HX) (CSSCode.rowSpace (code 2).HZ) V)
    {α : Type*} [Fintype α] [DecidableEq α] (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    ∑ r, ∑ σ, applyLeft ((code 2).recoveryOperator
      (lossDecoder (code 2).HZ ({((0, 0), false), ((1, 1), false)} : Finset (Edge 2)))
      (lossDecoder (code 2).HX ({((0, 0), false), ((1, 1), false)} : Finset (Edge 2))) σ *
        (lossResetKraus ({((0, 0), false), ((1, 1), false)} : Finset (Edge 2)) r * V)) τ =
      applyLeft V τ :=
  (code 2).recovery_of_logicalOn_eq_zero logicalOn_two_edges_eq_zero
    (isLossDecoder_lossDecoder _ _) (isLossDecoder_lossDecoder _ _) hV (actsOn_lossResetKraus _)
    (sum_lossResetKraus_conjTranspose_mul _) τ

end ToricCode

end SKEFTHawking.FaultTolerance
