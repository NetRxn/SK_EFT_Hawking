/-
One perfect syndrome measurement with Pauli corrections, as a quantum channel.

`EncodedPauliDistance` assumes (`hK`) that noise and recovery together act on an encoded state
as the Pauli mixture of the residual labels. Here this is proved for one round of perfect
measurement and correction, for every CSS code and every pair of decoders.

* `CSSCode.syndromeProjector`: the projector of the outcome `σ = (s, u)`, the normalized sum of
  the products of the checks with the signs of `σ`. Here `s` is the outcome of the `Z`-type
  checks `HZ`, which see the `X` part of an error, and `u` that of the `X`-type checks `HX`.
  The projectors are Hermitian, orthogonal and complete.
* `CSSCode.syndromeProjector_mul_encoded`: the encoded state with the error `X(a) Z(b)` has the
  outcome `(HZ a, HX b)` with certainty and is not changed by the measurement.
* `CSSCode.recoveryKraus`: measure, then apply the corrections `X(DX s) Z(DZ u)`. It is a
  channel (`CSSCode.isRectKrausChannel_recoveryKraus`).
* `CSSCode.stabOut_recovery_noise_encode`: recovery after Pauli noise after encoding is the
  mixture of the residuals, on every input with a reference.
* `CSSCode.rectDiamondDist_recoveredStorage`: so half the diamond distance to ideal storage is
  the probability of a logical failure, with no assumption on the recovery.
* `CSSCode.recoveredStorage_error_le_rowWeight`, `FourDToric.rectDiamondDist_recovered_le`,
  `FourDToric.exists_exponential_recovered_storage`: the bounds for bounded check weight and for
  the four-dimensional toric code, with the recovery channel in place of the assumption.
* `CSSCode.rectDiamondDist_decoded_le`: the same bound for the logical channel, if the state is
  also decoded to the unencoded system. `FourDToric.rectDiamondDist_decoded_le`: the case of the
  four-dimensional toric code, as a distance to the identity on `64` dimensions.

Scope. The measurement and the corrections are perfect; there are no faults in the recovery.
The noise is a mixture of Pauli operators.

This is standard stabilizer theory: Gottesman, quant-ph/9705052 (1997); Knill and Laflamme,
Phys. Rev. A 55, 900 (1997). No novelty is claimed.
-/

import SKEFTHawking.FaultTolerance.FourDToricStoredState

namespace SKEFTHawking.FaultTolerance

open Matrix MeasureTheory SKEFTHawking.QuantumNetwork
open scoped ComplexOrder Kronecker ENNReal NNReal

/-! ### Composition of channels between different spaces -/

section Compose

variable {κ κ' α : Type*} [Fintype κ] [Fintype κ'] [Fintype α] [DecidableEq α] {a b n : ℕ}

/-- The Kraus operators `Lⱼ Kᵢ` of the channel `K` followed by the channel `L`. This is
`composeKraus` for channels between different spaces. -/
noncomputable def rectComposeKraus (L : Fin b → Matrix κ' κ ℂ) (K : Fin a → Matrix κ (Fin n) ℂ) :
    Fin (b * a) → Matrix κ' (Fin n) ℂ :=
  fun j => L (finProdFinEquiv.symm j).1 * K (finProdFinEquiv.symm j).2

omit [Fintype κ'] in
/-- `rectComposeKraus` is composition of the channels, on inputs with a reference. -/
theorem stabOut_rectComposeKraus (L : Fin b → Matrix κ' κ ℂ) (K : Fin a → Matrix κ (Fin n) ℂ)
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    stabOut (rectComposeKraus L K) τ = stabOut L (stabOut K τ) := by
  unfold stabOut rectComposeKraus
  rw [finProdFinEquiv.symm.sum_comp (fun p : Fin b × Fin a =>
    ((L p.1 * K p.2) ⊗ₖ (1 : Matrix α α ℂ)) * τ * ((L p.1 * K p.2) ⊗ₖ (1 : Matrix α α ℂ))ᴴ),
    Fintype.sum_prod_type]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h : (L j * K i) ⊗ₖ (1 : Matrix α α ℂ)
      = (L j ⊗ₖ (1 : Matrix α α ℂ)) * (K i ⊗ₖ (1 : Matrix α α ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [h, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The composition of two channels is a channel. This is `isKrausChannel_composeKraus` for
channels between different spaces. -/
theorem isRectKrausChannel_rectComposeKraus {k k' : ℕ} {L : Fin b → Matrix (Fin k') (Fin k) ℂ}
    {K : Fin a → Matrix (Fin k) (Fin n) ℂ} (hL : IsRectKrausChannel L)
    (hK : IsRectKrausChannel K) : IsRectKrausChannel (rectComposeKraus L K) := by
  unfold IsRectKrausChannel at *
  unfold rectComposeKraus
  rw [finProdFinEquiv.symm.sum_comp (fun p : Fin b × Fin a =>
    (L p.1 * K p.2)ᴴ * (L p.1 * K p.2)), Fintype.sum_prod_type, Finset.sum_comm, ← hK]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ j, (L j * K i)ᴴ * (L j * K i) = (K i)ᴴ * ((L j)ᴴ * L j) * K i := fun j => by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  simp only [h]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hL, Matrix.mul_one]

omit [Fintype κ'] in
/-- Two operations on the system one after the other. -/
theorem conj_applyLeft (A : Matrix κ' κ ℂ) (W : Matrix κ (Fin n) ℂ)
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    (A ⊗ₖ (1 : Matrix α α ℂ)) * applyLeft W τ * (A ⊗ₖ (1 : Matrix α α ℂ))ᴴ
      = applyLeft (A * W) τ := by
  have h : (A * W) ⊗ₖ (1 : Matrix α α ℂ)
      = (A ⊗ₖ (1 : Matrix α α ℂ)) * (W ⊗ₖ (1 : Matrix α α ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  unfold applyLeft
  rw [h, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype κ] in
/-- A number in front of the operator enters with its squared modulus. -/
theorem applyLeft_smul (c : ℂ) (W : Matrix κ (Fin n) ℂ) (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    applyLeft (c • W) τ = (c * star c) • applyLeft W τ := by
  unfold applyLeft
  rw [Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]

omit [Fintype κ] in
/-- The zero operator gives zero. -/
theorem applyLeft_zero (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    applyLeft (0 : Matrix κ (Fin n) ℂ) τ = 0 := by
  unfold applyLeft
  rw [Matrix.zero_kronecker, Matrix.zero_mul, Matrix.zero_mul]

end Compose

/-! ### The syndrome projectors -/

namespace CSSCode

/-- The outcomes of all checks: first those of `HZ`, then those of `HX`. -/
abbrev Syndrome (ρ ρ' : Type*) := (ρ' → ZMod 2) × (ρ → ZMod 2)

/-- A product of checks: which rows of `HX` and which rows of `HZ` enter. -/
abbrev CheckProduct (ρ ρ' : Type*) := (ρ → ZMod 2) × (ρ' → ZMod 2)

/-- The sign exponent of a product of checks for the outcome `σ`. -/
def outcomeParity {ρ ρ' : Type*} [Fintype ρ] [Fintype ρ'] (σ : Syndrome ρ ρ')
    (m : CheckProduct ρ ρ') : ZMod 2 := m.1 ⬝ᵥ σ.2 + m.2 ⬝ᵥ σ.1

/-- Two outcomes add up to zero only if they are equal. -/
theorem syndrome_add_eq_zero {ρ ρ' : Type*} {σ τ : Syndrome ρ ρ'} : σ + τ = 0 ↔ σ = τ := by
  have h : ∀ x : Syndrome ρ ρ', x + x = 0 := fun x =>
    Prod.ext (bits_add_self _) (bits_add_self _)
  constructor
  · intro h1
    calc σ = σ + (τ + τ) := by rw [h, add_zero]
      _ = τ := by rw [← add_assoc, h1, zero_add]
  · rintro rfl
    exact h σ

section Parity

variable {ρ ρ' : Type*} [Fintype ρ] [Fintype ρ']

/-- The sign exponent is additive in the outcome. -/
theorem outcomeParity_add_left (σ τ : Syndrome ρ ρ') (m : CheckProduct ρ ρ') :
    outcomeParity (σ + τ) m = outcomeParity σ m + outcomeParity τ m := by
  simp only [outcomeParity, Prod.fst_add, Prod.snd_add, dotProduct_add]
  ring

/-- The sign exponent is additive in the product of checks. -/
theorem outcomeParity_add_right (σ : Syndrome ρ ρ') (m m' : CheckProduct ρ ρ') :
    outcomeParity σ (m + m') = outcomeParity σ m + outcomeParity σ m' := by
  simp only [outcomeParity, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

private theorem sum_bitSign_all [DecidableEq ρ] (v : Bits ρ) :
    ∑ x : Bits ρ, bitSign (v ⬝ᵥ x) = if v = 0 then (Fintype.card (Bits ρ) : ℂ) else 0 := by
  split
  · next h => simp [h]
  · next h => exact sum_bitSign h

variable [DecidableEq ρ] [DecidableEq ρ']

/-- The signs of a nonzero outcome add up to zero over the products of checks. -/
theorem sum_outcomeParity_right (σ : Syndrome ρ ρ') :
    ∑ m : CheckProduct ρ ρ', bitSign (outcomeParity σ m)
      = if σ = 0 then (Fintype.card (CheckProduct ρ ρ') : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [outcomeParity, bitSign_add, dotProduct_comm _ σ.1, dotProduct_comm _ σ.2]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_bitSign_all, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero]
  by_cases h1 : σ.1 = 0 <;> by_cases h2 : σ.2 = 0 <;> simp [h1, h2]

/-- The signs of a nonempty product of checks add up to zero over the outcomes. -/
theorem sum_outcomeParity_left (m : CheckProduct ρ ρ') :
    ∑ σ : Syndrome ρ ρ', bitSign (outcomeParity σ m)
      = if m = 0 then (Fintype.card (CheckProduct ρ ρ') : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [outcomeParity, bitSign_add]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_bitSign_all, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero]
  by_cases h1 : m.1 = 0 <;> by_cases h2 : m.2 = 0 <;> simp [h1, h2]

private theorem card_ne_zero : (Fintype.card (CheckProduct ρ ρ') : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

end Parity

variable {ι ρ ρ' : Type*} [Fintype ι]

/-- The syndrome of the Pauli error `X(e.1) Z(e.2)`: the `Z`-type checks see the `X` part, the
`X`-type checks see the `Z` part. -/
def syndromeOf (Q : CSSCode ρ ρ' ι) (e : PauliLabel ι) : Syndrome ρ ρ' :=
  (Q.HZ *ᵥ e.1, Q.HX *ᵥ e.2)

omit [Fintype ι] in
/-- The row space consists of the combinations of the rows. -/
theorem mem_rowSpace_iff {σ : Type*} [Fintype σ] {H : Matrix σ ι (ZMod 2)} {v : ι → ZMod 2} :
    v ∈ rowSpace H ↔ ∃ g, g ᵥ* H = v := by
  have h : rowSpace H = LinearMap.range H.vecMulLinear := (range_vecMulLinear H).symm
  rw [h]
  rfl

variable [Fintype ρ] [Fintype ρ']

/-- The Pauli label of a product of checks. -/
def checkLabel (Q : CSSCode ρ ρ' ι) (m : CheckProduct ρ ρ') : PauliLabel ι :=
  (m.1 ᵥ* Q.HX, m.2 ᵥ* Q.HZ)

/-- The products of checks are exactly the stabilizer labels. -/
theorem mem_stabilizer_iff (Q : CSSCode ρ ρ' ι) {e : PauliLabel ι} :
    e ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ) ↔ ∃ m, Q.checkLabel m = e := by
  rw [Submodule.mem_prod, mem_rowSpace_iff, mem_rowSpace_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
    exact ⟨(g, h), Prod.ext hg hh⟩
  · rintro ⟨m, rfl⟩
    exact ⟨⟨m.1, rfl⟩, ⟨m.2, rfl⟩⟩

/-- The labels of products of checks add up. -/
theorem checkLabel_add (Q : CSSCode ρ ρ' ι) (m m' : CheckProduct ρ ρ') :
    Q.checkLabel (m + m') = Q.checkLabel m + Q.checkLabel m' :=
  Prod.ext (Matrix.add_vecMul _ _ _) (Matrix.add_vecMul _ _ _)

/-- The empty product of checks is the identity. -/
theorem checkLabel_zero (Q : CSSCode ρ ρ' ι) : Q.checkLabel 0 = 0 :=
  Prod.ext (Matrix.zero_vecMul _) (Matrix.zero_vecMul _)

/-- The checks of the two kinds are orthogonal, so products of checks multiply without signs. -/
theorem checkLabel_orthogonal (Q : CSSCode ρ ρ' ι) (m m' : CheckProduct ρ ρ') :
    (Q.checkLabel m).2 ⬝ᵥ (Q.checkLabel m').1 = 0 :=
  Q.rowSpace_orthogonal _ (mem_rowSpace_iff.2 ⟨_, rfl⟩) _ (mem_rowSpace_iff.2 ⟨_, rfl⟩)

variable [DecidableEq ι]

/-- A product of checks and an error commute up to the sign given by the syndrome. -/
theorem pauliXZ_checkLabel_mul (Q : CSSCode ρ ρ' ι) (m : CheckProduct ρ ρ') (e : PauliLabel ι) :
    pauliXZ (Q.checkLabel m) * pauliXZ e
      = bitSign (outcomeParity (Q.syndromeOf e) m) •
        (pauliXZ e * pauliXZ (Q.checkLabel m)) := by
  rw [pauliXZ_mul, pauliXZ_mul, smul_smul, add_comm e]
  congr 1
  have h1 : (Q.checkLabel m).2 ⬝ᵥ e.1 = m.2 ⬝ᵥ (Q.HZ *ᵥ e.1) := (dotProduct_mulVec _ _ _).symm
  have h2 : e.2 ⬝ᵥ (Q.checkLabel m).1 = m.1 ⬝ᵥ (Q.HX *ᵥ e.2) := by
    rw [dotProduct_comm]; exact (dotProduct_mulVec _ _ _).symm
  rw [h1, h2, outcomeParity, syndromeOf, bitSign_add, mul_right_comm, bitSign_mul_self, one_mul]

variable [DecidableEq ρ] [DecidableEq ρ']

/-- **The projector of the outcome `σ`**: the average over all products of checks, each with the
sign that it has for the outcome `σ`. -/
noncomputable def syndromeProjector (Q : CSSCode ρ ρ' ι) (σ : Syndrome ρ ρ') :
    Matrix (Bits ι) (Bits ι) ℂ :=
  (Fintype.card (CheckProduct ρ ρ') : ℂ)⁻¹ •
    ∑ m, bitSign (outcomeParity σ m) • pauliXZ (Q.checkLabel m)

/-- The check operators have definite signs on the outcome `σ`. -/
theorem pauliXZ_checkLabel_mul_syndromeProjector (Q : CSSCode ρ ρ' ι) (m : CheckProduct ρ ρ')
    (σ : Syndrome ρ ρ') :
    pauliXZ (Q.checkLabel m) * Q.syndromeProjector σ
      = bitSign (outcomeParity σ m) • Q.syndromeProjector σ := by
  unfold syndromeProjector
  rw [Matrix.mul_smul, Matrix.mul_sum]
  refine (congrArg (_ • ·) ?_).trans (smul_comm _ _ _)
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft m) _ _ fun m' => ?_
  rw [Equiv.coe_addLeft, Matrix.mul_smul, pauliXZ_mul, checkLabel_orthogonal, bitSign_zero,
    one_smul, checkLabel_add, outcomeParity_add_right, bitSign_add, smul_smul, ← mul_assoc,
    bitSign_mul_self, one_mul]

omit [DecidableEq ι] in
/-- The projectors are Hermitian. -/
theorem syndromeProjector_isHermitian (Q : CSSCode ρ ρ' ι) (σ : Syndrome ρ ρ') :
    (Q.syndromeProjector σ).IsHermitian := by
  unfold Matrix.IsHermitian syndromeProjector
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.conjTranspose_smul, star_bitSign, pauliXZ_conjTranspose, checkLabel_orthogonal,
      bitSign_zero, one_smul]

/-- **Different outcomes exclude each other, and a repeated measurement gives the same
outcome.** -/
theorem syndromeProjector_mul (Q : CSSCode ρ ρ' ι) (σ τ : Syndrome ρ ρ') :
    Q.syndromeProjector σ * Q.syndromeProjector τ
      = if σ = τ then Q.syndromeProjector σ else 0 := by
  conv_lhs => enter [1]; unfold syndromeProjector
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp only [Matrix.smul_mul, pauliXZ_checkLabel_mul_syndromeProjector, smul_smul, ← bitSign_add,
    ← outcomeParity_add_left]
  rw [← Finset.sum_smul, sum_outcomeParity_right, smul_smul, if_congr syndrome_add_eq_zero rfl rfl]
  split
  · next h => rw [inv_mul_cancel₀ card_ne_zero, one_smul, h]
  · rw [mul_zero, zero_smul]

omit [DecidableEq ι] in
/-- **Some outcome always occurs.** -/
theorem sum_syndromeProjector (Q : CSSCode ρ ρ' ι) : ∑ σ, Q.syndromeProjector σ = 1 := by
  unfold syndromeProjector
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_outcomeParity_left, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ 0, ite_eq_left (Finset.mem_univ _), smul_smul,
    inv_mul_cancel₀ card_ne_zero, one_smul, checkLabel_zero, pauliXZ_zero]

/-- An error shifts the outcome by its syndrome. -/
theorem syndromeProjector_mul_pauliXZ (Q : CSSCode ρ ρ' ι) (σ : Syndrome ρ ρ')
    (e : PauliLabel ι) :
    Q.syndromeProjector σ * pauliXZ e
      = pauliXZ e * Q.syndromeProjector (σ + Q.syndromeOf e) := by
  unfold syndromeProjector
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun m _ => ?_)
  rw [Matrix.smul_mul, pauliXZ_checkLabel_mul, smul_smul, outcomeParity_add_left, bitSign_add,
    Matrix.mul_smul]

/-- The outcome without violated checks belongs to the code space. -/
theorem syndromeProjector_zero (Q : CSSCode ρ ρ' ι) :
    Q.syndromeProjector 0 = codeProjector (rowSpace Q.HX) (rowSpace Q.HZ) := by
  set C := codeProjector (rowSpace Q.HX) (rowSpace Q.HZ) with hC
  have hs : ∀ m : CheckProduct ρ ρ', outcomeParity (0 : Syndrome ρ ρ') m = 0 := fun m => by
    simp [outcomeParity]
  have h1 : Q.syndromeProjector 0 * C = C := by
    unfold syndromeProjector
    rw [Matrix.smul_mul, Matrix.sum_mul]
    have h : ∀ m : CheckProduct ρ ρ', bitSign (outcomeParity (0 : Syndrome ρ ρ') m) •
        pauliXZ (Q.checkLabel m) * C = C := fun m => by
      rw [hs, bitSign_zero, one_smul]
      exact pauliXZ_mul_codeProjector Q.rowSpace_orthogonal (Q.mem_stabilizer_iff.2 ⟨m, rfl⟩)
    simp only [h]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ card_ne_zero, one_smul]
  have h2 : C * Q.syndromeProjector 0 = Q.syndromeProjector 0 := by
    classical
    rw [hC]
    unfold codeProjector
    rw [Matrix.smul_mul, Matrix.sum_mul]
    have h : ∀ e : PauliLabel ι, (if e ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ) then pauliXZ e
        else 0) * Q.syndromeProjector 0 = if e ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ) then
          Q.syndromeProjector 0 else 0 := fun e => by
      split
      · next he =>
        obtain ⟨m, rfl⟩ := Q.mem_stabilizer_iff.1 he
        rw [pauliXZ_checkLabel_mul_syndromeProjector, hs, bitSign_zero, one_smul]
      · exact Matrix.zero_mul _
    simp only [h]
    rw [← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    exact (congrArg (· • _) (inv_mul_cancel₀ card_labels_ne_zero)).trans (one_smul _ _)
  have h3 := congrArg Matrix.conjTranspose h2
  rw [Matrix.conjTranspose_mul, (Q.syndromeProjector_isHermitian 0).eq,
    (codeProjector_isHermitian Q.rowSpace_orthogonal).eq] at h3
  exact h3.symm.trans h1

variable {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ}

/-- **The measurement of an encoded state with a Pauli error.** The outcome is the syndrome of
the error, with certainty, and the state does not change. -/
theorem syndromeProjector_mul_encoded (Q : CSSCode ρ ρ' ι)
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) (σ : Syndrome ρ ρ')
    (e : PauliLabel ι) :
    Q.syndromeProjector σ * (pauliXZ e * V) = if σ = Q.syndromeOf e then pauliXZ e * V else 0 := by
  have h0 : Q.syndromeProjector 0 * V = V := by
    rw [syndromeProjector_zero, ← hV.range, Matrix.mul_assoc, hV.isometry, Matrix.mul_one]
  have h1 : Q.syndromeProjector (σ + Q.syndromeOf e) * V
      = if σ = Q.syndromeOf e then V else 0 := by
    rw [← h0, ← Matrix.mul_assoc, syndromeProjector_mul, if_congr syndrome_add_eq_zero rfl rfl]
    split
    · next h => rw [syndrome_add_eq_zero.2 h]
    · exact Matrix.zero_mul _
  rw [← Matrix.mul_assoc, syndromeProjector_mul_pauliXZ, Matrix.mul_assoc, h1]
  split
  · rfl
  · exact Matrix.mul_zero _

/-! ### The recovery channel -/

/-- One outcome of the recovery: project on the outcome `σ`, then correct with the operator
`X(DX σ.1) Z(DZ σ.2)` that the decoders choose. -/
noncomputable def recoveryOperator (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (σ : Syndrome ρ ρ') : Matrix (Bits ι) (Bits ι) ℂ :=
  pauliXZ (DX σ.1, DZ σ.2) * Q.syndromeProjector σ

/-- **Recovery of an encoded state with a Pauli error.** Only the outcome of the true syndrome
contributes, and the residual operator is left, up to a sign. -/
theorem recoveryOperator_mul_encoded (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    (σ : Syndrome ρ ρ') (e : PauliLabel ι) :
    Q.recoveryOperator DX DZ σ * (pauliXZ e * V) = if σ = Q.syndromeOf e then
      bitSign (DZ (Q.HX *ᵥ e.2) ⬝ᵥ e.1) • (pauliXZ (Q.residual DX DZ e.1 e.2) * V) else 0 := by
  rw [recoveryOperator, Matrix.mul_assoc, syndromeProjector_mul_encoded Q hV]
  split
  · next h =>
    subst h
    rw [← Matrix.mul_assoc, pauliXZ_mul, Matrix.smul_mul, add_comm]
    rfl
  · exact Matrix.mul_zero _

variable (num : Fin (2 ^ Fintype.card ι) ≃ Bits ι)

/-- **The recovery channel**: perfect measurement of all checks, then the Pauli correction chosen
by the decoders. The outcome is discarded. The basis of the qubits is numbered by `num`. -/
noncomputable def recoveryKraus (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) : Fin (Fintype.card (Syndrome ρ ρ')) →
      Matrix (Fin (2 ^ Fintype.card ι)) (Fin (2 ^ Fintype.card ι)) ℂ :=
  fun j => (Q.recoveryOperator DX DZ ((Fintype.equivFin _).symm j)).submatrix num num

/-- The recovery preserves the trace on all states, also outside the code. -/
theorem isRectKrausChannel_recoveryKraus (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) : IsRectKrausChannel (Q.recoveryKraus num DX DZ) := by
  have h : ∀ σ, ((Q.recoveryOperator DX DZ σ).submatrix num num)ᴴ *
      (Q.recoveryOperator DX DZ σ).submatrix num num
        = (Q.syndromeProjector σ).submatrix num num := fun σ => by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, recoveryOperator,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliXZ _)ᴴ,
      pauliXZ_isometry, Matrix.one_mul, (Q.syndromeProjector_isHermitian σ).eq,
      syndromeProjector_mul, ite_eq_left rfl]
  unfold IsRectKrausChannel recoveryKraus
  simp only [h]
  rw [(Fintype.equivFin (Syndrome ρ ρ')).symm.sum_comp fun σ =>
    (Q.syndromeProjector σ).submatrix num num]
  have h2 : ∑ σ, (Q.syndromeProjector σ).submatrix num num
      = (∑ σ, Q.syndromeProjector σ).submatrix num num := by
    ext x y; simp [Matrix.sum_apply]
  rw [h2, sum_syndromeProjector, Matrix.submatrix_one_equiv]

end CSSCode

/-! ### Pauli noise on the qubits -/

section Noise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (num : Fin (2 ^ Fintype.card ι) ≃ Bits ι)
  {w : PauliLabel ι → ℝ}

/-- The Pauli channel on the qubits: the error `X(e.1) Z(e.2)` has the probability `w e`. -/
noncomputable def pauliNoiseKraus (w : PauliLabel ι → ℝ) : Fin (Fintype.card (PauliLabel ι)) →
    Matrix (Fin (2 ^ Fintype.card ι)) (Fin (2 ^ Fintype.card ι)) ℂ :=
  fun j => ((√(w ((Fintype.equivFin _).symm j)) : ℝ) : ℂ) •
    (pauliXZ ((Fintype.equivFin _).symm j)).submatrix num num

/-- Pauli noise is a channel. -/
theorem isRectKrausChannel_pauliNoiseKraus (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) :
    IsRectKrausChannel (pauliNoiseKraus num w) := by
  have h : ∀ e, (((√(w e) : ℝ) : ℂ) • (pauliXZ e).submatrix num num)ᴴ *
      (((√(w e) : ℝ) : ℂ) • (pauliXZ e).submatrix num num) = (w e : ℂ) • 1 := fun e => by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, pauliXZ_isometry,
      Matrix.submatrix_one_equiv, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw e)]
  unfold IsRectKrausChannel pauliNoiseKraus
  simp only [h]
  rw [(Fintype.equivFin (PauliLabel ι)).symm.sum_comp fun e =>
    (w e : ℂ) • (1 : Matrix (Fin (2 ^ Fintype.card ι)) (Fin (2 ^ Fintype.card ι)) ℂ),
    ← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ}

/-- An operation on the qubits with a reference, in the numbering `num`. -/
theorem conj_submatrix (A : Matrix (Bits ι) (Bits ι) ℂ)
    (M : Matrix (Bits ι × α) (Bits ι × α) ℂ) :
    (A.submatrix num num ⊗ₖ (1 : Matrix α α ℂ)) *
        M.submatrix (bitsProdEquiv num α) (bitsProdEquiv num α) *
        (A.submatrix num num ⊗ₖ (1 : Matrix α α ℂ))ᴴ
      = ((A ⊗ₖ (1 : Matrix α α ℂ)) * M * (A ⊗ₖ (1 : Matrix α α ℂ))ᴴ).submatrix
        (bitsProdEquiv num α) (bitsProdEquiv num α) := by
  have h : A.submatrix num num ⊗ₖ (1 : Matrix α α ℂ)
      = (A ⊗ₖ (1 : Matrix α α ℂ)).submatrix (bitsProdEquiv num α) (bitsProdEquiv num α) := rfl
  rw [h, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- Pauli noise on an encoded state is the mixture `recoveredState` of the errors. -/
theorem stabOut_noise_encode (hw : ∀ e, 0 ≤ w e) (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    stabOut (pauliNoiseKraus num w) (stabOut (idealKraus num V) τ)
      = (recoveredState w V τ).submatrix (bitsProdEquiv num α) (bitsProdEquiv num α) := by
  rw [stabOut_idealKraus]
  have h : ∀ e, ((((√(w e) : ℝ) : ℂ) • (pauliXZ e).submatrix num num) ⊗ₖ (1 : Matrix α α ℂ)) *
      (applyLeft V τ).submatrix (bitsProdEquiv num α) (bitsProdEquiv num α) *
      ((((√(w e) : ℝ) : ℂ) • (pauliXZ e).submatrix num num) ⊗ₖ (1 : Matrix α α ℂ))ᴴ
        = ((w e : ℂ) • applyLeft (pauliXZ e * V) τ).submatrix (bitsProdEquiv num α)
          (bitsProdEquiv num α) := fun e => by
    have h1 : ((√(w e) : ℝ) : ℂ) • (pauliXZ e).submatrix num num
        = (((√(w e) : ℝ) : ℂ) • pauliXZ e).submatrix num num := rfl
    rw [h1, conj_submatrix, conj_applyLeft, Matrix.smul_mul, applyLeft_smul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw e)]
  unfold stabOut pauliNoiseKraus
  simp only [h]
  rw [(Fintype.equivFin (PauliLabel ι)).symm.sum_comp fun e =>
    ((w e : ℂ) • applyLeft (pauliXZ e * V) τ).submatrix (bitsProdEquiv num α)
      (bitsProdEquiv num α)]
  ext x y
  simp [recoveredState, Matrix.sum_apply]

end Noise

/-! ### Recovery after noise after encoding -/

namespace CSSCode

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρ']
  [DecidableEq ρ'] (num : Fin (2 ^ Fintype.card ι) ≃ Bits ι) {n : ℕ}
  {V : Matrix (Bits ι) (Fin n) ℂ} {w : PauliLabel ι → ℝ}

/-- **Recovery turns Pauli noise into the mixture of the residuals.** Encode, let the Pauli error
`e` occur with probability `w e`, measure all checks and correct. On every input with a finite
reference the output is that of the Pauli mixture with the law `recoveredLaw` of the residual
operators. -/
theorem stabOut_recovery_noise_encode (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    (hw : ∀ e, 0 ≤ w e) {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    stabOut (Q.recoveryKraus num DX DZ)
        (stabOut (pauliNoiseKraus num w) (stabOut (idealKraus num V) τ))
      = stabOut (storedKraus num (Q.recoveredLaw DX DZ w) V) τ := by
  rw [stabOut_noise_encode num hw, stabOut_storedKraus num (Q.recoveredLaw_nonneg DX DZ hw)]
  have hsum : ∑ σ : Syndrome ρ ρ', (Q.recoveryOperator DX DZ σ ⊗ₖ (1 : Matrix α α ℂ)) *
      recoveredState w V τ * (Q.recoveryOperator DX DZ σ ⊗ₖ (1 : Matrix α α ℂ))ᴴ
        = recoveredState (Q.recoveredLaw DX DZ w) V τ := by
    have h1 : ∀ σ : Syndrome ρ ρ', (Q.recoveryOperator DX DZ σ ⊗ₖ (1 : Matrix α α ℂ)) *
        recoveredState w V τ * (Q.recoveryOperator DX DZ σ ⊗ₖ (1 : Matrix α α ℂ))ᴴ
          = ∑ e, if σ = Q.syndromeOf e then
            (w e : ℂ) • applyLeft (pauliXZ (Q.residual DX DZ e.1 e.2) * V) τ else 0 := fun σ => by
      unfold recoveredState
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, conj_applyLeft, recoveryOperator_mul_encoded Q DX DZ hV]
      split
      · rw [applyLeft_smul, star_bitSign, bitSign_mul_self, one_smul]
      · rw [applyLeft_zero, smul_zero]
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    unfold recoveredState recoveredLaw
    simp only [Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h2 : ∀ a, ((if Q.residual DX DZ e.1 e.2 = a then w e else 0 : ℝ) : ℂ) •
        applyLeft (pauliXZ a * V) τ = if Q.residual DX DZ e.1 e.2 = a then
          (w e : ℂ) • applyLeft (pauliXZ a * V) τ else 0 := fun a => by split <;> simp
    simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← hsum]
  unfold stabOut recoveryKraus
  simp only [conj_submatrix]
  rw [(Fintype.equivFin (Syndrome ρ ρ')).symm.sum_comp fun σ =>
    ((Q.recoveryOperator DX DZ σ ⊗ₖ (1 : Matrix α α ℂ)) * recoveredState w V τ *
      (Q.recoveryOperator DX DZ σ ⊗ₖ (1 : Matrix α α ℂ))ᴴ).submatrix (bitsProdEquiv num α)
        (bitsProdEquiv num α)]
  ext x y
  simp [Matrix.sum_apply]

/-- **The storage channel**: encode with `V`, Pauli noise with the law `w`, recovery with one
perfect syndrome measurement. -/
noncomputable def recoveredStorageKraus (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (w : PauliLabel ι → ℝ) (V : Matrix (Bits ι) (Fin n) ℂ) :
    Fin (Fintype.card (Syndrome ρ ρ') * (Fintype.card (PauliLabel ι) * 1)) →
      Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ :=
  rectComposeKraus (Q.recoveryKraus num DX DZ)
    (rectComposeKraus (pauliNoiseKraus num w) (idealKraus num V))

/-- The storage channel preserves the trace. -/
theorem isRectKrausChannel_recoveredStorageKraus (Q : CSSCode ρ ρ' ι)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) (hV : Vᴴ * V = 1)
    (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) :
    IsRectKrausChannel (Q.recoveredStorageKraus num DX DZ w V) := by
  refine isRectKrausChannel_rectComposeKraus (Q.isRectKrausChannel_recoveryKraus num DX DZ)
    (isRectKrausChannel_rectComposeKraus (isRectKrausChannel_pauliNoiseKraus num hw hw1) ?_)
  simp only [IsRectKrausChannel, idealKraus, Finset.univ_unique, Finset.sum_const,
    Finset.card_singleton, one_smul]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hV, Matrix.submatrix_id_id]

/-- The storage channel acts as the mixture of the residuals. -/
theorem stabOut_recoveredStorageKraus (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    (hw : ∀ e, 0 ≤ w e) {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    stabOut (Q.recoveredStorageKraus num DX DZ w V) τ
      = stabOut (storedKraus num (Q.recoveredLaw DX DZ w) V) τ := by
  rw [recoveredStorageKraus, stabOut_rectComposeKraus, stabOut_rectComposeKraus,
    Q.stabOut_recovery_noise_encode num DX DZ hV hw]

open Classical in
/-- **The half diamond distance of storage is the probability of a logical failure.** Nothing is
assumed about the recovery: it is the channel `recoveryKraus`. -/
theorem rectDiamondDist_recoveredStorage (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) :
    rectDiamondDist (Q.recoveredStorageKraus num DX DZ w V) (idealKraus num V) =
      ∑ e with Q.LogicalFailure DX DZ e.1 e.2, w e := by
  rw [rectDiamondDist_congr_left fun τ _ => Q.stabOut_recoveredStorageKraus num DX DZ hV hw τ]
  exact Q.rectDiamondDist_recoveredLaw DX DZ hw hw1 hV num

/-! ### Random errors -/

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] in
/-- The law of the residual of a random error is the law after decoding. -/
theorem recoveredLaw_residualLaw (Q : CSSCode ρ ρ' ι)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) {eX eZ : Ω → ι → ZMod 2}
    (hX : ∀ v, MeasurableSet (eX ⁻¹' {v})) (hZ : ∀ v, MeasurableSet (eZ ⁻¹' {v})) :
    Q.recoveredLaw DX DZ (residualLaw μ fun ω => (eX ω, eZ ω))
      = residualLaw μ fun ω => Q.residual DX DZ (eX ω) (eZ ω) := by
  have hm : ∀ e, MeasurableSet ((fun ω => ((eX ω, eZ ω) : PauliLabel ι)) ⁻¹' {e}) :=
    measurableSet_label hX hZ id id
  funext a
  unfold recoveredLaw residualLaw
  rw [← Finset.sum_filter, sum_measureReal_preimage_singleton _ fun e _ => hm e]
  congr 1
  ext ω
  simp

/-- **The hypothesis `hK` of `EncodedPauliDistance` holds for the recovery channel.** -/
theorem stabOut_recoveredStorageKraus_residualLaw (Q : CSSCode ρ ρ' ι)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2) {eX eZ : Ω → ι → ZMod 2}
    (hX : ∀ v, MeasurableSet (eX ⁻¹' {v})) (hZ : ∀ v, MeasurableSet (eZ ⁻¹' {v}))
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    (τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    stabOut (Q.recoveredStorageKraus num DX DZ (residualLaw μ fun ω => (eX ω, eZ ω)) V) τ
      = stabOut (storedKraus num
        (residualLaw μ fun ω => Q.residual DX DZ (eX ω) (eZ ω)) V) τ := by
  rw [Q.stabOut_recoveredStorageKraus num DX DZ hV (residualLaw_nonneg _ _),
    Q.recoveredLaw_residualLaw DX DZ hX hZ]

/-- **Stored states below the threshold, with the recovery channel.** Checks of weight at most
`w`, local stochastic Pauli noise at rate `p < p₀ = rowThreshold w = 1/(4(w-1)²)`, one perfect
measurement of all checks and separate minimum-weight decoding. The half diamond distance between
encoding, noise and recovery on the one hand and ideal storage on the other is at most
`(2n/(d(w-1))) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))` for code distance at least `d ≥ 1`. This is
`CSSCode.stored_state_error_le_rowWeight` without its hypothesis `hK`. -/
theorem recoveredStorage_error_le_rowWeight (Q : CSSCode ρ ρ' ι) {d w : ℕ}
    (hd : Q.DistanceAtLeast d) (hd1 : 1 ≤ d) (hw : 2 ≤ w)
    (hrowX : ∀ r, (Finset.univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hrowZ : ∀ r, (Finset.univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    {DX : (ρ' → ZMod 2) → ι → ZMod 2} (hDX : IsMinWeightDecoder Q.HZ DX)
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDZ : IsMinWeightDecoder Q.HX DZ)
    {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < rowThreshold w)
    {eX eZ : Ω → ι → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i)
    (hX : ∀ v, MeasurableSet (eX ⁻¹' {v})) (hZ : ∀ v, MeasurableSet (eZ ⁻¹' {v}))
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) :
    rectDiamondDist (Q.recoveredStorageKraus num DX DZ (residualLaw μ fun ω => (eX ω, eZ ω)) V)
        (idealKraus num V) ≤
      2 * Fintype.card ι / (d * ((w : ℝ) - 1)) *
        (((p : ℝ) / rowThreshold w) ^ ((d : ℝ) / 2) / (1 - √(p / rowThreshold w))) :=
  Q.stored_state_error_le_rowWeight num hd hd1 hw hrowX hrowZ hDX hDZ hloc hp heX heZ hX hZ hV
    fun τ _ => Q.stabOut_recoveredStorageKraus_residualLaw num DX DZ hX hZ hV τ

end Random

end CSSCode

/-! ### Decoding to the unencoded system -/

section Unencode

variable {k m n : ℕ}

private theorem trace_channel {α : Type*} [Fintype α] [DecidableEq α]
    {A : Fin m → Matrix (Fin k) (Fin n) ℂ} (hA : IsRectKrausChannel A)
    (M : Matrix (Fin n × α) (Fin n × α) ℂ) : (stabOut A M).trace = M.trace := by
  have h : ∀ j, ((A j ⊗ₖ (1 : Matrix α α ℂ)) * M * (A j ⊗ₖ (1 : Matrix α α ℂ))ᴴ).trace
      = ((((A j)ᴴ * A j) ⊗ₖ (1 : Matrix α α ℂ)) * M).trace := fun j => by
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h2 : ∑ j, ((A j)ᴴ * A j) ⊗ₖ (1 : Matrix α α ℂ) = 1 := by
    have h3 : ∑ j, ((A j)ᴴ * A j) ⊗ₖ (1 : Matrix α α ℂ)
        = (∑ j, (A j)ᴴ * A j) ⊗ₖ (1 : Matrix α α ℂ) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [h3, hA, Matrix.one_kronecker_one]
  unfold stabOut
  rw [Matrix.trace_sum]
  simp only [h]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, h2, Matrix.one_mul]

private theorem posSemidef_stabOut {α : Type*} [Fintype α] [DecidableEq α]
    (A : Fin m → Matrix (Fin k) (Fin n) ℂ) {M : Matrix (Fin n × α) (Fin n × α) ℂ}
    (hM : M.PosSemidef) : (stabOut A M).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => hM.mul_mul_conjTranspose_same _

/-- **Data processing.** A channel on the system does not increase the trace distance of states
with a reference. This is `traceDist_krausMap_le` for channels between different spaces. -/
theorem traceDist_stabOut_channel_le {α : Type*} [Fintype α] [DecidableEq α]
    {A : Fin m → Matrix (Fin k) (Fin n) ℂ} (hA : IsRectKrausChannel A)
    {M N : Matrix (Fin n × α) (Fin n × α) ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) :
    traceDist (stabOut A M) (stabOut A N) ≤ traceDist M N := by
  have hsub : ∀ M N : Matrix (Fin n × α) (Fin n × α) ℂ,
      stabOut A (M - N) = stabOut A M - stabOut A N := fun M N => by
    unfold stabOut
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hD := hM.sub hN
  have h1 : stabOut A M - stabOut A N
      = stabOut A (QuantumNetwork.posPart hD) - stabOut A (QuantumNetwork.negPart hD) := by
    rw [← hsub, ← hsub, ← self_eq_posPart_sub_negPart hD]
  have h2 := traceNorm_triangle (stabOut A (QuantumNetwork.posPart hD))
    (-stabOut A (QuantumNetwork.negPart hD))
  rw [← sub_eq_add_neg, traceNorm_neg,
    traceNorm_posSemidef (posSemidef_stabOut A (posPart_posSemidef hD)),
    traceNorm_posSemidef (posSemidef_stabOut A (negPart_posSemidef hD)), trace_channel hA,
    trace_channel hA, ← traceNorm_hermitian_eq_pos_add_neg hD, ← h1] at h2
  unfold traceDist
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (num : Fin (2 ^ Fintype.card ι) ≃ Bits ι)

/-- **Decoding to the unencoded system**: `Vᴴ` on the code space. States orthogonal to the code
space are sent to a fixed basis state, so that the map is a channel. -/
noncomputable def unencodeKraus [NeZero n] (V : Matrix (Bits ι) (Fin n) ℂ) :
    Fin (2 ^ Fintype.card ι + 1) → Matrix (Fin n) (Fin (2 ^ Fintype.card ι)) ℂ :=
  Fin.cons (Vᴴ.submatrix id num) fun b =>
    (Matrix.single (0 : Fin n) (num b) (1 : ℂ) * (1 - V * Vᴴ)).submatrix id num

/-- `unencodeKraus` is a channel. -/
theorem isRectKrausChannel_unencodeKraus [NeZero n] {V : Matrix (Bits ι) (Fin n) ℂ}
    (hV : Vᴴ * V = 1) : IsRectKrausChannel (unencodeKraus num V) := by
  have hP : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have hPh : (1 - V * Vᴴ)ᴴ = 1 - V * Vᴴ := by simp
  have hsub : ∀ A : Matrix (Fin n) (Bits ι) ℂ,
      (A.submatrix id num)ᴴ * A.submatrix id num = (Aᴴ * A).submatrix num num := fun _ => rfl
  have h1 : ∀ x : Bits ι, (Matrix.single (0 : Fin n) x (1 : ℂ) * (1 - V * Vᴴ))ᴴ *
      (Matrix.single (0 : Fin n) x (1 : ℂ) * (1 - V * Vᴴ))
        = (1 - V * Vᴴ) * Matrix.single x x 1 * (1 - V * Vᴴ) := fun x => by
    rw [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (1 - V * Vᴴ),
      Matrix.conjTranspose_single, Matrix.single_mul_single_same, star_one, one_mul,
      ← Matrix.mul_assoc]
  have h2 : ∑ x : Bits ι, Matrix.single x x (1 : ℂ) = 1 := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
  unfold IsRectKrausChannel unencodeKraus
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hsub, h1, Matrix.conjTranspose_conjTranspose]
  have h3 : ∑ b, ((1 - V * Vᴴ) * Matrix.single (num b) (num b) 1 * (1 - V * Vᴴ)).submatrix num num
      = (1 - V * Vᴴ).submatrix num num := by
    refine (num.sum_comp fun x : Bits ι =>
      ((1 - V * Vᴴ) * Matrix.single x x (1 : ℂ) * (1 - V * Vᴴ)).submatrix num num).trans ?_
    have h4 : ∑ x, (1 - V * Vᴴ) * Matrix.single x x (1 : ℂ) * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, h2, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero]
    conv_rhs => rw [← h4]
    ext a b
    simp [Matrix.sum_apply]
  rw [h3]
  ext a b
  simp [Matrix.one_apply]

/-- Decoding after encoding does nothing. -/
theorem stabOut_unencode_encode [NeZero n] {V : Matrix (Bits ι) (Fin n) ℂ} (hV : Vᴴ * V = 1)
    {α : Type*} [Fintype α] [DecidableEq α] (τ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    stabOut (unencodeKraus num V) (stabOut (idealKraus num V) τ) = τ := by
  have h0 : stabOut (idealKraus num V) τ = applyLeft (V.submatrix num id) τ := by
    simp [stabOut, idealKraus, applyLeft]
  have h1 : Vᴴ.submatrix id num * V.submatrix num id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hV, Matrix.submatrix_id_id]
  have h2 : ∀ b, (Matrix.single (0 : Fin n) (num b) (1 : ℂ) * (1 - V * Vᴴ)).submatrix id num *
      V.submatrix num id = (0 : Matrix (Fin n) (Fin n) ℂ) := fun b => by
    rw [Matrix.submatrix_mul_equiv _ V id num id, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc V, hV, Matrix.mul_one, sub_self, Matrix.mul_zero]
    rfl
  rw [h0]
  unfold stabOut
  simp only [conj_applyLeft]
  rw [Fin.sum_univ_succ]
  simp only [unencodeKraus, Fin.cons_zero, Fin.cons_succ, h1, h2, applyLeft_zero,
    Finset.sum_const_zero, add_zero]
  simp [applyLeft]

end Unencode

namespace CSSCode

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype ρ']
  [DecidableEq ρ'] (num : Fin (2 ^ Fintype.card ι) ≃ Bits ι) {n : ℕ} [NeZero n]
  {V : Matrix (Bits ι) (Fin n) ℂ} {w : PauliLabel ι → ℝ}

open Classical in
/-- **The logical channel.** Encode, let Pauli noise act, recover and decode to the unencoded
system. The half diamond distance to the identity channel is at most the probability of a logical
failure. -/
theorem rectDiamondDist_decoded_le (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) :
    rectDiamondDist (rectComposeKraus (unencodeKraus num V) (Q.recoveredStorageKraus num DX DZ w V))
        (fun _ : Fin 1 => (1 : Matrix (Fin n) (Fin n) ℂ)) ≤
      ∑ e with Q.LogicalFailure DX DZ e.1 e.2, w e := by
  rw [← Q.rectDiamondDist_recoveredStorage num DX DZ hV hw hw1]
  refine Real.sSup_le ?_ (ancillaDiamondDist_nonneg (α := Fin n) _ _)
  rintro d ⟨τ, hτ, rfl⟩
  have h1 : stabOut (fun _ : Fin 1 => (1 : Matrix (Fin n) (Fin n) ℂ)) τ = τ := by simp [stabOut]
  rw [stabOut_rectComposeKraus, h1]
  conv_lhs => enter [2]; rw [← stabOut_unencode_encode num hV.isometry τ]
  exact (traceDist_stabOut_channel_le (isRectKrausChannel_unencodeKraus num hV.isometry)
    (posSemidef_stabOut _ hτ.1).isHermitian (posSemidef_stabOut _ hτ.1).isHermitian).trans
      (le_ancillaDiamondDist _ _ hτ)

end CSSCode

/-! ### The four-dimensional toric code -/

namespace FourDToric

open TorusCells ThermalChecks ReversibleExit

variable {L : ℕ} [NeZero L]

/-- **Passive storage of six qubits with the recovery channel.** The bound of
`rectDiamondDist_passiveKraus_le` holds for the channel that encodes, applies the Pauli errors of
the two baths at time `t`, measures all checks once and corrects. -/
theorem rectDiamondDist_recovered_le {β J : ℝ} (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ} (hQX : IsGenerator QX)
    (hQZ : IsGenerator QZ)
    (hbalX : ∀ e e', thermal (code L).HZ β J e * QX e e' = thermal (code L).HZ β J e' * QX e' e)
    (hbalZ : ∀ e e', thermal (code L).HX β J e * QZ e e' = thermal (code L).HX β J e' * QZ e' e)
    {r : ℝ} (hflipX : IsSingleFlip QX r) (hflipZ : IsSingleFlip QZ r) {t : ℝ} (ht : 0 ≤ t)
    {n : ℕ} {V : Matrix (Bits (Face L)) (Fin n) ℂ}
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L)) :
    rectDiamondDist ((code L).recoveredStorageKraus num decode decodeZ
        (bathLaw L QX QZ β J ℓ t) V) (idealKraus num V) ≤
      768 * r * t * (L : ℝ) ^ 4 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
        (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) := by
  rw [rectDiamondDist_congr_left fun τ _ => (code L).stabOut_recoveredStorageKraus num decode
    decodeZ hV (bathLaw_spec hQX hQZ β J hℓ ht).1 τ]
  exact rectDiamondDist_passiveKraus_le hx hℓ hℓL hε hQX hQZ hbalX hbalZ hflipX hflipZ ht hV num

/-- **Six qubits in, six qubits out.** Encode six qubits with `V`, let the two baths act for the
time `t`, measure all checks once, correct, and decode to the unencoded system. The half diamond
distance of this channel to the identity on `64` dimensions has the bound of
`rectDiamondDist_recovered_le`. By `exists_encoder` such a `V` exists, and by `dim_stored` the
dimension `64` is the only one possible. -/
theorem rectDiamondDist_decoded_le {β J : ℝ} (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ} (hQX : IsGenerator QX)
    (hQZ : IsGenerator QZ)
    (hbalX : ∀ e e', thermal (code L).HZ β J e * QX e e' = thermal (code L).HZ β J e' * QX e' e)
    (hbalZ : ∀ e e', thermal (code L).HX β J e * QZ e e' = thermal (code L).HX β J e' * QZ e' e)
    {r : ℝ} (hflipX : IsSingleFlip QX r) (hflipZ : IsSingleFlip QZ r) {t : ℝ} (ht : 0 ≤ t)
    {V : Matrix (Bits (Face L)) (Fin 64) ℂ}
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L)) :
    rectDiamondDist (rectComposeKraus (unencodeKraus num V)
        ((code L).recoveredStorageKraus num decode decodeZ (bathLaw L QX QZ β J ℓ t) V))
        (fun _ : Fin 1 => (1 : Matrix (Fin 64) (Fin 64) ℂ)) ≤
      768 * r * t * (L : ℝ) ^ 4 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
        (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) := by
  obtain ⟨h0, h1⟩ := bathLaw_spec hQX hQZ β J hℓ ht
  exact ((code L).rectDiamondDist_decoded_le num decode decodeZ hV h0 h1).trans
    (logicalFailure_le hx hℓ hℓL hε hQX hQZ hbalX hbalZ hflipX hflipZ ht)

/-- **Exponential storage time with the recovery channel**, for `ln 7 < 2βJ`. The statement is
`exists_exponential_storage` for the channel that encodes, applies the Pauli errors of the two
baths at time `t`, measures all checks once and corrects. -/
theorem exists_exponential_recovered_storage {β J : ℝ} (hT : Real.log 7 < 2 * β * J) :
    ∃ b : ℝ, 1 < b ∧ ∀ {δ : ℝ}, 0 < δ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ}, IsGenerator QX → IsGenerator QZ →
        (∀ e e', thermal (code L).HZ β J e * QX e e' = thermal (code L).HZ β J e' * QX e' e) →
        (∀ e e', thermal (code L).HX β J e * QZ e e' = thermal (code L).HX β J e' * QZ e' e) →
      ∀ {r : ℝ}, IsSingleFlip QX r → IsSingleFlip QZ r → ∀ {t : ℝ}, 0 ≤ t → r * t ≤ b ^ L →
      ∀ {n : ℕ} {V : Matrix (Bits (Face L)) (Fin n) ℂ},
        IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V →
      ∀ num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L),
        rectDiamondDist ((code L).recoveredStorageKraus num decode decodeZ
          (bathLaw L QX QZ β J (L - 1) t) V) (idealKraus num V) ≤ δ := by
  obtain ⟨b, hb, h⟩ := exists_exponential_storage hT
  refine ⟨b, hb, fun {δ} hδ => ?_⟩
  obtain ⟨L₀, hL₀⟩ := h hδ
  refine ⟨max 2 L₀, fun L _ hL QX QZ hQX hQZ hbalX hbalZ r hflipX hflipZ t ht hrt n V hV num => ?_⟩
  have h2 : 1 ≤ L - 1 := by have := (le_max_left _ _).trans hL; omega
  rw [rectDiamondDist_congr_left fun τ _ => (code L).stabOut_recoveredStorageKraus num decode
    decodeZ hV (bathLaw_spec hQX hQZ β J h2 ht).1 τ]
  exact hL₀ L ((le_max_right _ _).trans hL) hQX hQZ hbalX hbalZ hflipX hflipZ ht hrt hV num

end FourDToric

end SKEFTHawking.FaultTolerance
