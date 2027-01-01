/-
Certain recovery from known losses below the code distance.

Setting. A set `R` of qubits of a CSS code is lost, and `R` is known. The lost qubits are
replaced by fresh ones, so that afterwards the error is an operator on `R` only. All checks are
measured once and perfectly.

Results.

* `CSSCode.not_logicalFailure_of_loss`: if the distance is at least `d` and `|R| < d`, a decoder
  that returns any correction on `R` with the measured syndrome is always right, for both error
  types at once. `isLossDecoder_lossDecoder`: such a decoder exists.
* `CSSCode.exists_decoder_iff`: for any CSS code and any set `R`, some decoder corrects all errors
  on `R` if and only if `R` carries no nontrivial logical operator of either type.
* `CSSCode.recovery_of_loss`: the statement for quantum states. Whatever channel acts on the
  qubits of `R`, measuring the checks and applying the correction returns every encoded state
  exactly, also when it is entangled with a reference system. `discardKraus` is the
  channel that discards the qubits of `R` and replaces them by qubits in the state `0`.
* `ToricCode.toric_recovery_of_loss`, `ToricCode.exists_uncorrectable_loss`: on the `L × L` torus
  every loss of fewer than `L` qubits is corrected, and some loss of `L` qubits is not corrected by
  any decoder.

Limits. No efficient decoder is given. Errors outside `R` and faulty measurements are not
covered; `FlaggedLossThreshold` treats random losses together with hidden errors. That some
larger losses are uncorrectable is shown for decoders of the two syndromes, not for arbitrary
recovery channels.

These are textbook facts: A. Kitaev, Ann. Phys. 303, 2 (2003); E. Dennis, A. Kitaev, A. Landahl
and J. Preskill, J. Math. Phys. 43, 4452 (2002). Nothing here is claimed as new.
-/

import SKEFTHawking.FaultTolerance.SyndromeRecovery
import SKEFTHawking.FaultTolerance.CleaningIdentity
import SKEFTHawking.FaultTolerance.FlaggedLossThreshold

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

/-- **Which losses can be corrected.** For a known set `R` of lost qubits there are decoders of
the two syndromes that are right for all errors on `R` if and only if `R` carries no nontrivial
logical operator of either type. -/
theorem exists_decoder_iff (Q : CSSCode ρ ρ' ι) (R : Finset ι) :
    (∃ (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2),
      ∀ eX ∈ supportedOn (ZMod 2) R, ∀ eZ ∈ supportedOn (ZMod 2) R,
        ¬Q.LogicalFailure DX DZ eX eZ) ↔ Q.logicalXOn R = 0 ∧ Q.logicalZOn R = 0 := by
  rw [logicalXOn_eq_zero_iff, logicalZOn_eq_zero_iff]
  constructor
  · rintro ⟨DX, DZ, h⟩
    have h0 := h 0 (zero_mem _) 0 (zero_mem _)
    simp only [LogicalFailure, mulVec_zero, zero_add, not_or, not_not] at h0
    refine ⟨fun c hc hs => ?_, fun c hc hs => ?_⟩
    · have h1 := h c hc 0 (zero_mem _)
      simp only [LogicalFailure, hs, not_or, not_not] at h1
      exact (Submodule.add_mem_iff_left _ h0.1).1 h1.1
    · have h1 := h 0 (zero_mem _) c hc
      simp only [LogicalFailure, hs, not_or, not_not] at h1
      exact (Submodule.add_mem_iff_left _ h0.2).1 h1.2
  · rintro ⟨hX, hZ⟩
    refine ⟨lossDecoder Q.HZ R, lossDecoder Q.HX R, fun eX heX eZ heZ => ?_⟩
    obtain ⟨h1, h2⟩ := isLossDecoder_lossDecoder Q.HZ R eX heX
    obtain ⟨h3, h4⟩ := isLossDecoder_lossDecoder Q.HX R eZ heZ
    refine not_or.2 ⟨not_not.2 (hX _ (add_mem heX h2) ?_), not_not.2 (hZ _ (add_mem heZ h4) ?_)⟩
    · rw [mulVec_add, h1, ← mulVec_add, bits_add_self, mulVec_zero]
    · rw [mulVec_add, h3, ← mulVec_add, bits_add_self, mulVec_zero]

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
def discardKraus (R : Finset ι) (r : Bits ι) : Matrix (Bits ι) (Bits ι) ℂ :=
  Matrix.of fun x y => if r = restr R y ∧ x = y + r then 1 else 0

omit [Fintype ι] in
/-- The part of a vector on `R` is supported on `R`. -/
theorem restr_mem_supportedOn (R : Finset ι) (y : Bits ι) :
    restr R y ∈ supportedOn (ZMod 2) R := fun i hi => by simp [restr, hi]

/-- Discarding the qubits of `R` acts on `R` only. -/
theorem actsOn_discardKraus (R : Finset ι) (r : Bits ι) : ActsOn R (discardKraus R r) := by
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
    simp only [discardKraus, Matrix.of_apply, h1, h2]

/-- Discarding the qubits of `R` preserves the trace. -/
theorem sum_discardKraus_conjTranspose_mul (R : Finset ι) :
    ∑ r, (discardKraus R r)ᴴ * discardKraus R r = 1 := by
  ext y y'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, discardKraus,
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

/-- **Discarding the qubits of `R` keeps only the reduced state of the others.** The output is the
state `0` on `R` and the partial trace over `R` of the input on the other qubits. -/
theorem sum_discardKraus_mul_apply (R : Finset ι) (ω : Matrix (Bits ι) (Bits ι) ℂ)
    (x x' : Bits ι) : (∑ r, discardKraus R r * ω * (discardKraus R r)ᴴ) x x' =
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
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, discardKraus,
    Matrix.of_apply, hr, sum_filter]
  by_cases h : restr R x = 0 ∧ restr R x' = 0
  · rw [ite_eq_left h]
    refine sum_congr rfl fun r _ => ?_
    by_cases h1 : restr R r = r <;> simp [h.1, h.2, h1]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun r _ => ?_
    rcases not_and_or.1 h with h | h <;> simp [h]

end Operators

/-! ### Recovery of states -/

namespace CSSCode

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [Fintype ρ'] [DecidableEq ρ]
  [DecidableEq ρ'] {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ}

/-- After an operator on fewer than `d` known qubits, each outcome of the check measurement
followed by its correction returns the encoded state, up to a number that does not depend on the
state. -/
theorem exists_recoveryOperator_mul_eq (Q : CSSCode ρ ρ' ι) {d : ℕ} (hd : Q.DistanceAtLeast d)
    {R : Finset ι} (hR : R.card < d) {DX : (ρ' → ZMod 2) → ι → ZMod 2}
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
      have h := Q.not_logicalFailure_of_loss hd hR hDX hDZ he.1 he.2
      rwa [logicalFailure_iff, not_not] at h
    rw [Matrix.smul_mul, Matrix.mul_smul, recoveryOperator_mul_encoded Q DX DZ hV,
      hV.pauliXZ_mul Q.rowSpace_orthogonal hres, mul_smul]
    split <;> simp
  · rw [hM.pauliCoeff_eq_zero he]; simp

/-- **Exact recovery of encoded states from a known loss.** Let the code have distance at least
`d`, and let any channel with Kraus operators `N k` act on a known set `R` of fewer than `d` qubits.
Measuring all checks and applying corrections on `R` with the measured syndromes returns every
encoded state exactly, for every joint state `τ` of the encoded system and a reference. The left
side is the composition of encoding, noise, measurement and correction. -/
theorem recovery_of_loss (Q : CSSCode ρ ρ' ι) {d : ℕ} (hd : Q.DistanceAtLeast d)
    {R : Finset ι} (hR : R.card < d) {DX : (ρ' → ZMod 2) → ι → ZMod 2}
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDX : IsLossDecoder Q.HZ R DX)
    (hDZ : IsLossDecoder Q.HX R DZ) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {κ : Type*} [Fintype κ] {N : κ → Matrix (Bits ι) (Bits ι) ℂ} (hN : ∀ k, ActsOn R (N k))
    (hN1 : ∑ k, (N k)ᴴ * N k = 1) {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    ∑ k, ∑ σ, applyLeft (Q.recoveryOperator DX DZ σ * (N k * V)) τ = applyLeft V τ := by
  choose c hc using fun k σ =>
    Q.exists_recoveryOperator_mul_eq hd hR hDX hDZ hV (hN k) σ
  have hK : ∀ σ, (Q.recoveryOperator DX DZ σ)ᴴ * Q.recoveryOperator DX DZ σ =
      Q.syndromeProjector σ := fun σ => by
    rw [recoveryOperator, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauliXZ _)ᴴ, pauliXZ_isometry, Matrix.one_mul,
      (Q.syndromeProjector_isHermitian σ).eq, syndromeProjector_mul, ite_eq_left rfl]
  -- the squares of the numbers add up to one because all maps preserve the trace
  have h1 : ∑ k, ∑ σ, (Q.recoveryOperator DX DZ σ * (N k * V))ᴴ *
      (Q.recoveryOperator DX DZ σ * (N k * V)) = 1 := by
    have h2 : ∀ k, ∑ σ, (Q.recoveryOperator DX DZ σ * (N k * V))ᴴ *
        (Q.recoveryOperator DX DZ σ * (N k * V)) = Vᴴ * ((N k)ᴴ * N k) * V := fun k => by
      calc _ = ∑ σ, (N k * V)ᴴ * Q.syndromeProjector σ * (N k * V) :=
            sum_congr rfl fun σ _ => by
              rw [← hK, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by
              rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_syndromeProjector, Matrix.mul_one,
                Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
    rw [sum_congr rfl fun k _ => h2 k, ← Matrix.sum_mul, ← Matrix.mul_sum, hN1, Matrix.mul_one,
      hV.isometry]
  have h3 : ∑ k, ∑ σ, c k σ * star (c k σ) = 1 := by
    have := hV.neZero
    have h4 := congrFun (congrFun h1 0) 0
    simpa only [hc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hV.isometry,
      smul_smul, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] using h4
  simp only [hc, applyLeft_smul]
  simp only [← sum_smul, h3, one_smul]

end CSSCode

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
      (lossDecoder (code L).HX R) σ * (discardKraus R r * V)) τ = applyLeft V τ :=
  (code L).recovery_of_loss (distanceAtLeast L) hR (isLossDecoder_lossDecoder _ _)
    (isLossDecoder_lossDecoder _ _) hV (actsOn_discardKraus R)
    (sum_discardKraus_conjTranspose_mul R) τ

/-- **The bound `L` on the size of the loss is sharp.** There are `L` qubits whose loss no decoder
can correct: for every pair of decoders of the two syndromes some error on these qubits
leads to a logical failure. -/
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

end ToricCode

end SKEFTHawking.FaultTolerance
