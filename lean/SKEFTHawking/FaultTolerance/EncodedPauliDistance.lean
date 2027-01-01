/-
The error of a stored quantum state equals the probability of a logical failure.

Setting. A CSS code on the qubits `ι` has `X`-type stabilizers `X(a)`, `a ∈ A`, and
`Z`-type stabilizers `Z(b)`, `b ∈ B`, with `A ⊥ B`. After recovery the operator left on
the data is `X(a) Z(b)` with probability `p (a, b)`. The label is harmless if
`a ∈ A` and `b ∈ B`. Let `q` be the total probability of the other labels
(`failureMass`), and let `V` be an isometry onto the whole code space.

Result. For every input state, entangled with any finite reference, the output is
`(1 - q) · ideal + q · σ` with `σ` a density matrix that has the reference marginal of the
input (`exists_recoveredState_eq`). So its trace distance to the ideal encoded state is at
most `q`, and the maximally entangled input attains `q`. The half diamond distance between
the noisy and the ideal storage channels is exactly `q`
(`rectDiamondDist_storedKraus`). For any random residual label `r` it is the probability
that `r` is not a stabilizer (`rectDiamondDist_residualLaw`). For the residuals of a
decoder this is the failure event of the bit-string theorems, so their bounds hold for
stored states:

* one perfect syndrome measurement, `CSSCode.LogicalFailure`:
  `CSSCode.rectDiamondDist_eq_measure_failure`, `CSSCode.stored_state_error_le_rowWeight`;
* repeated faulty measurement and a perfect last round, `CSSCode.RepeatedFailure`:
  `CSSCode.rectDiamondDist_eq_measure_repeatedFailure`,
  `CSSCode.stored_state_error_repeated_le_rowWeight`;
* faults inside the measurement circuits and a perfect last round,
  `CSSCode.CircuitFailure`: `CSSCode.rectDiamondDist_eq_measure_circuitFailure`,
  `CSSCode.stored_state_error_circuit_le`.

Scope. The noise is a classical mixture of Pauli operators whose law does not depend on
the state. Not covered: coherent noise, leakage and fault histories that depend on the
input. That a real recovery schedule acts as such a mixture is an explicit hypothesis
(`hK` below) in all three cases. For one perfect round of measurement and correction it is
proved in `SyndromeRecovery.lean`. For faulty rounds it stays a hypothesis; there the label
is the final qubit error of the fault model together with the correction. The distance is taken
at the physical encoded output; it can differ from the distance after a further recovery
step.

Without a code, the distance between two Pauli channels on `N` qubits is the total
variation distance of their laws: `diamondDist_pauliStringKraus` in
`QuantumNetwork/PauliStringDiamond.lean`.

This is standard stabilizer theory (Gottesman, quant-ph/9705052). No novelty is claimed.
-/

import SKEFTHawking.QuantumNetwork.DiamondRectangular
import SKEFTHawking.FaultTolerance.RowWeightThreshold
import SKEFTHawking.FaultTolerance.CircuitNoiseThreshold

namespace SKEFTHawking.FaultTolerance

open Matrix MeasureTheory SKEFTHawking.QuantumNetwork
open scoped ComplexOrder Kronecker ENNReal NNReal

/-! ### Pauli operators labelled by bit strings -/

/-- Bit strings on the qubits `ι`. -/
abbrev Bits (ι : Type*) := ι → ZMod 2

/-- A Pauli operator up to phase: the bit flips and the phase flips. -/
abbrev PauliLabel (ι : Type*) := Bits ι × Bits ι

/-- The sign `(-1)^c`. -/
def bitSign (c : ZMod 2) : ℂ := if c = 0 then 1 else -1

@[simp] theorem bitSign_zero : bitSign 0 = 1 := by simp [bitSign]

theorem bitSign_one : bitSign 1 = -1 := by simp [bitSign]

theorem bitSign_add (c d : ZMod 2) : bitSign (c + d) = bitSign c * bitSign d := by
  have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h c with rfl | rfl <;> rcases h d with rfl | rfl <;> simp [h2, bitSign_one]

theorem bitSign_mul_self (c : ZMod 2) : bitSign c * bitSign c = 1 := by
  rw [← bitSign_add, CharTwo.add_self_eq_zero, bitSign_zero]

theorem star_bitSign (c : ZMod 2) : star (bitSign c) = bitSign c := by
  unfold bitSign; split <;> simp

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem bits_add_self (x : Bits ι) : x + x = 0 := funext fun _ => CharTwo.add_self_eq_zero _

section Labels

variable [DecidableEq ι]

/-- The operator `X(a) Z(b)` for the label `(a, b)`: it sends the basis vector `y` to
`(-1)^(b · y)` times the basis vector `y + a`. -/
def pauliXZ (e : PauliLabel ι) : Matrix (Bits ι) (Bits ι) ℂ :=
  Matrix.of fun x y => if x = y + e.1 then bitSign (e.2 ⬝ᵥ y) else 0

/-- Labels add under multiplication, with the sign `(-1)^(b · a')`. -/
theorem pauliXZ_mul (e f : PauliLabel ι) :
    pauliXZ e * pauliXZ f = bitSign (e.2 ⬝ᵥ f.1) • pauliXZ (e + f) := by
  ext x y
  simp only [pauliXZ, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h : x = y + f.1 + e.1 ↔ x = y + (e + f).1 := by
    rw [Prod.fst_add, add_assoc, add_comm f.1]
  by_cases hx : x = y + f.1 + e.1
  · rw [ite_eq_left hx, ite_eq_left (h.1 hx), Prod.snd_add, dotProduct_add, add_dotProduct,
      bitSign_add, bitSign_add]
    ring
  · rw [ite_eq_right hx, ite_eq_right (fun h' => hx (h.2 h'))]; simp

omit [DecidableEq ι] in
theorem pauliXZ_zero : pauliXZ (0 : PauliLabel ι) = 1 := by
  ext x y
  simp [pauliXZ, Matrix.one_apply]

omit [DecidableEq ι] in
theorem pauliXZ_conjTranspose (e : PauliLabel ι) :
    (pauliXZ e)ᴴ = bitSign (e.2 ⬝ᵥ e.1) • pauliXZ e := by
  ext x y
  simp only [pauliXZ, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have h : y = x + e.1 ↔ x = y + e.1 := by
    constructor <;> rintro rfl <;> rw [add_assoc, bits_add_self, add_zero]
  by_cases hx : x = y + e.1
  · rw [ite_eq_left (h.2 hx), ite_eq_left hx, star_bitSign, ← bitSign_add, hx, dotProduct_add,
      add_comm]
  · rw [ite_eq_right (fun h' => hx (h.1 h')), ite_eq_right hx]; simp

theorem pauliXZ_isometry (e : PauliLabel ι) : (pauliXZ e)ᴴ * pauliXZ e = 1 := by
  have h : e + e = 0 := Prod.ext (bits_add_self _) (bits_add_self _)
  rw [pauliXZ_conjTranspose, Matrix.smul_mul, pauliXZ_mul, smul_smul, bitSign_mul_self, one_smul,
    h, pauliXZ_zero]

theorem sum_bitSign {b : Bits ι} (hb : b ≠ 0) : ∑ x : Bits ι, bitSign (b ⬝ᵥ x) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
  have h1 : b i = 1 := by
    have : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    exact this _ hi
  have h : ∑ x : Bits ι, bitSign (b ⬝ᵥ (x + Pi.single i 1)) = ∑ x : Bits ι, bitSign (b ⬝ᵥ x) :=
    Fintype.sum_equiv (Equiv.addRight (Pi.single i 1 : Bits ι)) _ _ fun _ => rfl
  simp only [dotProduct_add, bitSign_add, dotProduct_single, h1, mul_one,
    bitSign_one, ← Finset.sum_mul] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- Only the identity label has nonzero trace. -/
theorem trace_pauliXZ (e : PauliLabel ι) :
    (pauliXZ e).trace = if e = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  split
  · next h => rw [h, pauliXZ_zero, Matrix.trace_one]; simp [ZMod.card]
  · next h =>
    by_cases ha : e.1 = 0
    · have hb : e.2 ≠ 0 := fun hb => h (Prod.ext ha hb)
      simpa [Matrix.trace, pauliXZ, ha] using sum_bitSign hb
    · simp [Matrix.trace, pauliXZ, ha]

/-! ### The code projector -/

open Classical in
/-- The average of the stabilizer operators `X(a) Z(b)`, `a ∈ A`, `b ∈ B`. For `A ⊥ B` it is
the projector onto their joint `+1` space. -/
noncomputable def codeProjector (A B : Submodule (ZMod 2) (Bits ι)) :
    Matrix (Bits ι) (Bits ι) ℂ :=
  ((Nat.card (A.prod B) : ℂ))⁻¹ • ∑ e : PauliLabel ι, if e ∈ A.prod B then pauliXZ e else 0

variable {A B : Submodule (ZMod 2) (Bits ι)}

omit [Fintype ι] [DecidableEq ι] in
theorem card_labels_ne_zero [Finite ι] : ((Nat.card (A.prod B) : ℕ) : ℂ) ≠ 0 := by
  have : Nonempty (A.prod B) := ⟨0⟩
  exact_mod_cast Nat.card_pos.ne'

/-- A stabilizer label fixes the code, with sign `+1` in the ordering `X(a) Z(b)`. -/
theorem pauliXZ_mul_codeProjector (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0) {e : PauliLabel ι}
    (he : e ∈ A.prod B) : pauliXZ e * codeProjector A B = codeProjector A B := by
  classical
  unfold codeProjector
  rw [Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft e) _ _ fun f => ?_
  rw [Equiv.coe_addLeft]
  by_cases hf : f ∈ A.prod B
  · rw [ite_eq_left hf, ite_eq_left (add_mem he hf), pauliXZ_mul, hAB _ hf.1 _ he.2, bitSign_zero,
      one_smul]
  · rw [ite_eq_right hf, ite_eq_right (fun h => hf ((Submodule.add_mem_iff_right _ he).1 h)),
      Matrix.mul_zero]

theorem codeProjector_mul_self (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0) :
    codeProjector A B * codeProjector A B = codeProjector A B := by
  classical
  conv_lhs => enter [1]; unfold codeProjector
  rw [Matrix.smul_mul, Matrix.sum_mul]
  have : ∀ e : PauliLabel ι, (if e ∈ A.prod B then pauliXZ e else 0) * codeProjector A B
      = if e ∈ A.prod B then codeProjector A B else 0 := fun e => by
    split
    · next h => exact pauliXZ_mul_codeProjector hAB h
    · exact Matrix.zero_mul _
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  exact (congrArg (· • _) (inv_mul_cancel₀ card_labels_ne_zero)).trans (one_smul _ _)

theorem codeProjector_isHermitian (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0) :
    (codeProjector A B).IsHermitian := by
  classical
  unfold Matrix.IsHermitian codeProjector
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun e _ => ?_
    split
    · next h => rw [pauliXZ_conjTranspose, hAB _ h.1 _ h.2, bitSign_zero, one_smul]
    · exact Matrix.conjTranspose_zero

/-- A label outside `A × B` has zero trace against the code. -/
theorem trace_codeProjector_mul_pauliXZ {e : PauliLabel ι} (he : e ∉ A.prod B) :
    (codeProjector A B * pauliXZ e).trace = 0 := by
  classical
  unfold codeProjector
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum, Finset.sum_eq_zero,
    smul_zero]
  intro f _
  split
  · next h =>
    have : f + e ≠ 0 := fun h0 => he (add_eq_zero_iff_neg_eq.1 h0 ▸ neg_mem h)
    rw [pauliXZ_mul, Matrix.trace_smul, trace_pauliXZ, ite_eq_right this, smul_zero]
  · simp

/-- The trace is `2^n / (|A| |B|)`; for `A ⊥ B` this is the dimension of the code space. -/
theorem trace_codeProjector :
    (codeProjector A B).trace = (2 : ℂ) ^ Fintype.card ι / (Nat.card A * Nat.card B) := by
  classical
  have hc : Nat.card (A.prod B) = Nat.card A * Nat.card B := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (Equiv.Set.prod (A : Set (Bits ι)) (B : Set (Bits ι)))
  unfold codeProjector
  rw [Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single 0]
  · rw [ite_eq_left (zero_mem _), trace_pauliXZ, ite_eq_left rfl, hc, smul_eq_mul]
    push_cast; ring
  · intro f _ hf
    split
    · rw [trace_pauliXZ, ite_eq_right hf]
    · simp
  · simp

/-- An isometry from `ℂⁿ` onto the whole code space. -/
structure IsCodeIsometry {n : ℕ} (A B : Submodule (ZMod 2) (Bits ι))
    (V : Matrix (Bits ι) (Fin n) ℂ) : Prop where
  isometry : Vᴴ * V = 1
  range : V * Vᴴ = codeProjector A B

/-- Such an isometry exists. -/
theorem exists_isCodeIsometry (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0) :
    ∃ (n : ℕ) (V : Matrix (Bits ι) (Fin n) ℂ), IsCodeIsometry A B V := by
  classical
  set P := codeProjector A B with hPdef
  have hP : P.IsHermitian := codeProjector_isHermitian hAB
  have hPP : P * P = P := codeProjector_mul_self hAB
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Bits ι) (Bits ι) ℂ, U = hP.eigenvectorUnitary := ⟨_, rfl⟩
  have hU1 : Uᴴ * U = 1 := by rw [hU]; exact Unitary.coe_star_mul_self hP.eigenvectorUnitary
  set lam := hP.eigenvalues with hlam
  have hsp : P = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have h := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [hU]; exact h
  have hD : Matrix.diagonal (fun i => (lam i : ℂ)) = Uᴴ * P * U := by
    calc _ = (Uᴴ * U) * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [hsp]; simp only [Matrix.mul_assoc]
  have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.1 hU1
  have hDD : Matrix.diagonal (fun i => (lam i : ℂ)) * Matrix.diagonal (fun i => (lam i : ℂ))
      = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    rw [hD]
    calc _ = Uᴴ * (P * (U * Uᴴ) * P) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU2, Matrix.mul_one, hPP]
  have h01 : ∀ i, lam i = 0 ∨ lam i = 1 := fun i => by
    rw [Matrix.diagonal_mul_diagonal] at hDD
    have h := congrFun (Matrix.diagonal_injective hDD) i
    have h' : lam i * lam i = lam i := by exact_mod_cast h
    rcases eq_or_ne (lam i) 0 with h0 | h0
    · exact .inl h0
    · exact .inr (mul_left_cancel₀ h0 (h'.trans (mul_one _).symm))
  let g : Fin (Fintype.card {i // lam i = 1}) ≃ {i // lam i = 1} := (Fintype.equivFin _).symm
  refine ⟨_, U.submatrix id fun j => (g j : Bits ι), ?_, ?_⟩
  · ext j l
    have h := congrFun (congrFun hU1 (g j)) (g l)
    simpa [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff.symm] using h
  · rw [← hPdef, hsp]
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, id, Matrix.mul_diagonal]
    rw [g.sum_comp fun i : {i // lam i = 1} => U x i * star (U y i),
      ← Finset.sum_subtype (Finset.univ.filter fun i => lam i = 1) (by simp)
        (fun i => U x i * star (U y i)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h01 i with h | h <;> simp [h]

namespace IsCodeIsometry

variable {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ}

/-- The dimension of the stored space. -/
theorem dim_eq (hV : IsCodeIsometry A B V) :
    (n : ℂ) = (2 : ℂ) ^ Fintype.card ι / (Nat.card A * Nat.card B) := by
  rw [← trace_codeProjector, ← hV.range, Matrix.trace_mul_comm, hV.isometry, Matrix.trace_one,
    Fintype.card_fin]

theorem neZero (hV : IsCodeIsometry A B V) : NeZero n := by
  refine ⟨fun h => ?_⟩
  have h1 := hV.dim_eq
  rw [h, Nat.cast_zero, eq_comm, div_eq_zero_iff] at h1
  rcases h1 with h1 | h1
  · exact pow_ne_zero _ two_ne_zero h1
  · rcases mul_eq_zero.1 h1 with h1 | h1
    · exact Nat.card_pos.ne' (Nat.cast_eq_zero.1 h1)
    · exact Nat.card_pos.ne' (Nat.cast_eq_zero.1 h1)

/-- A stabilizer label acts trivially on the stored states. -/
theorem pauliXZ_mul (hV : IsCodeIsometry A B V) (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0)
    {e : PauliLabel ι} (he : e ∈ A.prod B) : pauliXZ e * V = V := by
  have h : codeProjector A B * V = V := by
    rw [← hV.range, Matrix.mul_assoc, hV.isometry, Matrix.mul_one]
  rw [← h, ← Matrix.mul_assoc, pauliXZ_mul_codeProjector hAB he]

/-- Every other label has zero trace on the stored space. -/
theorem trace_compression (hV : IsCodeIsometry A B V) {e : PauliLabel ι} (he : e ∉ A.prod B) :
    ((pauliXZ e * V)ᴴ * V).trace = 0 := by
  have h : (Vᴴ * (pauliXZ e * V)).trace = 0 := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hV.range, Matrix.trace_mul_comm,
      trace_codeProjector_mul_pauliXZ he]
  have h' := congrArg star h
  rwa [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    star_zero] at h'

end IsCodeIsometry

end Labels

/-! ### States with a reference system -/

section States

variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] {n : ℕ}

/-- Apply `W` to the system and nothing to the reference: `(W ⊗ 1) ρ (W ⊗ 1)ᴴ`. -/
noncomputable def applyLeft (W : Matrix κ (Fin n) ℂ) (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    Matrix (κ × α) (κ × α) ℂ :=
  (W ⊗ₖ (1 : Matrix α α ℂ)) * ρ * (W ⊗ₖ (1 : Matrix α α ℂ))ᴴ

/-- The state of the reference: trace out the system. -/
def refMarginal (M : Matrix (κ × α) (κ × α) ℂ) : Matrix α α ℂ :=
  Matrix.of fun a b => ∑ k, M (k, a) (k, b)

omit [DecidableEq κ] in
theorem isDensityOperator_applyLeft {W : Matrix κ (Fin n) ℂ} (hW : Wᴴ * W = 1)
    {ρ : Matrix (Fin n × α) (Fin n × α) ℂ} (hρ : IsDensityOperator ρ) :
    IsDensityOperator (applyLeft W ρ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same _, ?_⟩
  unfold applyLeft
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, kronecker_one_isometry hW, Matrix.one_mul, hρ.2]

omit [Fintype κ] [DecidableEq κ] in
theorem applyLeft_apply (W : Matrix κ (Fin n) ℂ) (ρ : Matrix (Fin n × α) (Fin n × α) ℂ)
    (k l : κ) (a b : α) :
    applyLeft W ρ (k, a) (l, b) = ∑ j, ∑ i, W k i * ρ (i, a) (j, b) * star (W l j) := by
  simp [applyLeft, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul]

omit [DecidableEq κ] in
/-- An operation on the system does not change the reference. -/
theorem refMarginal_applyLeft {W : Matrix κ (Fin n) ℂ} (hW : Wᴴ * W = 1)
    (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    refMarginal (applyLeft W ρ) = refMarginal ρ := by
  ext a b
  simp only [refMarginal, Matrix.of_apply, applyLeft_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ i, ∑ k, W k i * ρ (i, a) (j, b) * star (W k j)
      = ρ (i, a) (j, b) * (1 : Matrix (Fin n) (Fin n) ℂ) j i := fun i => by
    rw [← hW, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.conjTranspose_apply]; ring
  simp only [h]
  simp [Matrix.one_apply]

/-- `⟨Ω| M ⊗ 1 |Ω⟩ = tr M` for the unnormalized maximally entangled vector. -/
theorem omegaVec_expectation (M : Matrix (Fin n) (Fin n) ℂ) :
    (omegaVec n)ᴴ * (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * omegaVec n
      = M.trace • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp [Matrix.mul_apply, omegaVec, Fintype.sum_prod_type, Matrix.one_apply, Matrix.trace]

omit [DecidableEq κ] in
/-- The product of two states obtained from the maximally entangled one is controlled by the
trace overlap `tr(Wᴴ V)`. -/
theorem applyLeft_maxEntangled_mul (W V : Matrix κ (Fin n) ℂ) :
    applyLeft W (maxEntangled n) * applyLeft V (maxEntangled n)
      = (((n : ℂ)⁻¹) ^ 2 * (Wᴴ * V).trace) •
        ((W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (omegaVec n * (omegaVec n)ᴴ)
          * (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ) := by
  have h : (W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
      = (Wᴴ * V) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  unfold applyLeft maxEntangled
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [← sq, mul_smul]
  congr 1
  calc _ = (W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (omegaVec n *
        ((omegaVec n)ᴴ * ((W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ
          * (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) * omegaVec n) * (omegaVec n)ᴴ)
        * (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h, omegaVec_expectation]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- If `T` is a pure state and `ρ T = (1 - q) T`, then `ρ` is at trace distance at least `q`
from `T`: measure `T`. -/
theorem le_traceDist_of_mul_eq {T ρ : Matrix κ κ ℂ} {q : ℝ} (hT : IsDensityOperator T)
    (hT2 : T * T = T) (hρ : IsDensityOperator ρ) (h : ρ * T = ((1 - q : ℝ) : ℂ) • T) :
    q ≤ traceDist ρ T := by
  have hH := hT.1.isHermitian
  have h1 : (1 - (T + T - 1)).PosSemidef := by
    have h2 : (1 - (T + T - 1)) = (1 - T)ᴴ * (1 - T) + (1 - T)ᴴ * (1 - T) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq]
      have : (1 - T) * (1 - T) = 1 - T := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hT2]; abel
      rw [this]; abel
    rw [h2]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).add
      (Matrix.posSemidef_conjTranspose_mul_self _)
  have h2 : (1 + (T + T - 1)).PosSemidef := by
    have : 1 + (T + T - 1) = T + T := by abel
    rw [this]; exact hT.1.add hT.1
  have h3 := re_trace_mul_le_traceNorm_hermitian (hH.sub hρ.1.isHermitian) h1 h2
  have h4 : ((T - ρ) * (T + T - 1)).trace = ((2 * q : ℝ) : ℂ) := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, hT2, h]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, hT.2, hρ.2, smul_eq_mul]
    push_cast; ring
  rw [h4, Complex.ofReal_re] at h3
  rw [traceDist_comm]
  unfold traceDist
  linarith

/-- The distance depends only on the action on states with a reference, not on the choice of
Kraus operators. The version for equal maps on the system alone is `rectDiamondDist_congr`
in `QuantumNetwork/DiamondHermitianPreserving.lean`. -/
theorem rectDiamondDist_congr_left {k m m' m₂ : ℕ} {K : Fin m → Matrix (Fin k) (Fin n) ℂ}
    {K' : Fin m' → Matrix (Fin k) (Fin n) ℂ} {L : Fin m₂ → Matrix (Fin k) (Fin n) ℂ}
    (h : ∀ τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator τ →
      stabOut K τ = stabOut K' τ) :
    rectDiamondDist K L = rectDiamondDist K' L :=
  congrArg sSup (Set.ext fun _ => exists_congr fun τ => and_congr_right fun hτ => by rw [h τ hτ])

end States

/-! ### The recovered state -/

section Recovered

variable [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
  {A B : Submodule (ZMod 2) (Bits ι)} {V : Matrix (Bits ι) (Fin n) ℂ} {p : PauliLabel ι → ℝ}

/-- The stored state after recovery, with the reference: the residual operator `X(a) Z(b)`
occurs with probability `p (a, b)`, whatever the state is. -/
noncomputable def recoveredState (p : PauliLabel ι → ℝ) (V : Matrix (Bits ι) (Fin n) ℂ)
    (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) : Matrix (Bits ι × α) (Bits ι × α) ℂ :=
  ∑ e, (p e : ℂ) • applyLeft (pauliXZ e * V) ρ

open Classical in
/-- The probability that the residual label is not a stabilizer. -/
noncomputable def failureMass (p : PauliLabel ι → ℝ) (A B : Submodule (ZMod 2) (Bits ι)) : ℝ :=
  ∑ e, if e ∈ A.prod B then 0 else p e

theorem failureMass_nonneg (hp : ∀ e, 0 ≤ p e) : 0 ≤ failureMass p A B :=
  Finset.sum_nonneg fun e _ => by split <;> simp [hp e]

theorem pauliXZ_mul_isometry (hV : Vᴴ * V = 1) (e : PauliLabel ι) :
    (pauliXZ e * V)ᴴ * (pauliXZ e * V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliXZ e)ᴴ,
    pauliXZ_isometry, Matrix.one_mul, hV]

open Classical in
/-- The harmless labels together return the ideal state. -/
theorem recoveredState_eq_add (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0) (hV : IsCodeIsometry A B V)
    (hsum : ∑ e, p e = 1) (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    recoveredState p V ρ = ((1 - failureMass p A B : ℝ) : ℂ) • applyLeft V ρ
      + ∑ e, if e ∈ A.prod B then 0 else (p e : ℂ) • applyLeft (pauliXZ e * V) ρ := by
  have h : 1 - failureMass p A B = ∑ e, if e ∈ A.prod B then p e else 0 := by
    rw [← hsum, failureMass, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by split <;> simp
  rw [h, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split
  · next he => rw [hV.pauliXZ_mul hAB he, add_zero]
  · simp

theorem isDensityOperator_recoveredState (hV : Vᴴ * V = 1) (hp : ∀ e, 0 ≤ p e)
    (hsum : ∑ e, p e = 1) {ρ : Matrix (Fin n × α) (Fin n × α) ℂ} (hρ : IsDensityOperator ρ) :
    IsDensityOperator (recoveredState p V ρ) := by
  have h := fun e => isDensityOperator_applyLeft (pauliXZ_mul_isometry hV e) hρ
  refine ⟨Matrix.posSemidef_sum _ fun e _ => (h e).1.smul (Complex.zero_le_real.2 (hp e)), ?_⟩
  unfold recoveredState
  simp only [Matrix.trace_sum, Matrix.trace_smul, (h _).2, smul_eq_mul, mul_one]
  exact_mod_cast hsum

/-- **The recovered state is a mixture of the ideal state and one other state.** The weight
of the other state `σ` is `failureMass`, and `σ` has the reference marginal of the input. The
weight is the same for all inputs; `σ` may depend on the input. -/
theorem exists_recoveredState_eq (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0)
    (hV : IsCodeIsometry A B V) (hp : ∀ e, 0 ≤ p e) (hsum : ∑ e, p e = 1)
    {ρ : Matrix (Fin n × α) (Fin n × α) ℂ} (hρ : IsDensityOperator ρ) :
    ∃ σ : Matrix (Bits ι × α) (Bits ι × α) ℂ, IsDensityOperator σ ∧
      refMarginal σ = refMarginal ρ ∧
      recoveredState p V ρ = ((1 - failureMass p A B : ℝ) : ℂ) • applyLeft V ρ
        + ((failureMass p A B : ℝ) : ℂ) • σ := by
  classical
  have hq := failureMass_nonneg (A := A) (B := B) hp
  have hadd := recoveredState_eq_add hAB hV hsum ρ
  set q := failureMass p A B with hqdef
  rcases hq.eq_or_lt with h0 | hpos
  · refine ⟨applyLeft V ρ, isDensityOperator_applyLeft hV.isometry hρ,
      refMarginal_applyLeft hV.isometry ρ, ?_⟩
    rw [hadd, ← h0]
    have hz : ∀ e, (if e ∈ A.prod B then 0 else p e) = 0 := fun e =>
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun e => if e ∈ A.prod B then 0 else p e)
        fun e _ => by split <;> simp [hp e]).1
        (hqdef.symm.trans h0.symm) e (Finset.mem_univ e)
    congr 1
    rw [Complex.ofReal_zero, zero_smul]
    refine Finset.sum_eq_zero fun e _ => ?_
    have := hz e
    split
    · rfl
    · next he => rw [ite_eq_right he] at this; rw [this, Complex.ofReal_zero, zero_smul]
  · have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have h := fun e => isDensityOperator_applyLeft (pauliXZ_mul_isometry hV.isometry e) hρ
    have hqs : ∑ e, (if e ∈ A.prod B then (0 : ℂ) else (p e : ℂ)) = q := by
      rw [hqdef, failureMass, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun e _ => by split <;> simp
    refine ⟨(q : ℂ)⁻¹ • ∑ e, if e ∈ A.prod B then 0
      else (p e : ℂ) • applyLeft (pauliXZ e * V) ρ, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← Complex.ofReal_inv]
      refine (Matrix.posSemidef_sum _ fun e _ => ?_).smul
        (Complex.zero_le_real.2 (inv_nonneg.2 hq))
      split
      · exact Matrix.PosSemidef.zero
      · exact (h e).1.smul (Complex.zero_le_real.2 (hp e))
    · rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, inv_mul_eq_one₀ hqc, ← hqs]
      refine Finset.sum_congr rfl fun e _ => ?_
      split
      · simp
      · rw [Matrix.trace_smul, (h e).2, smul_eq_mul, mul_one]
    · ext a b
      have hm : ∀ e, ∑ k, applyLeft (pauliXZ e * V) ρ (k, a) (k, b) = refMarginal ρ a b :=
        fun e => congrFun (congrFun
          (refMarginal_applyLeft (pauliXZ_mul_isometry hV.isometry e) ρ) a) b
      simp only [refMarginal, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm, inv_mul_eq_iff_eq_mul₀ hqc, ← hqs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      split
      · simp
      · simp only [Matrix.smul_apply, smul_eq_mul]
        rw [← Finset.mul_sum]
        exact congrArg _ (hm e)
    · rw [hadd, smul_smul, mul_inv_cancel₀ hqc, one_smul]

/-- **Upper bound.** For every input and every finite reference the recovered state is
within trace distance `q` of the ideal state. -/
theorem traceDist_recoveredState_le (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0)
    (hV : IsCodeIsometry A B V) (hp : ∀ e, 0 ≤ p e) (hsum : ∑ e, p e = 1)
    {ρ : Matrix (Fin n × α) (Fin n × α) ℂ} (hρ : IsDensityOperator ρ) :
    traceDist (recoveredState p V ρ) (applyLeft V ρ) ≤ failureMass p A B := by
  obtain ⟨σ, hσ, -, h⟩ := exists_recoveredState_eq hAB hV hp hsum hρ
  have hq := failureMass_nonneg (A := A) (B := B) hp
  have hd : recoveredState p V ρ - applyLeft V ρ
      = ((failureMass p A B : ℝ) : ℂ) • (σ - applyLeft V ρ) := by
    rw [h, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]; abel
  have h1 := (traceDist_mem_Icc hσ (isDensityOperator_applyLeft hV.isometry hρ)).2
  unfold traceDist at h1 ⊢
  rw [hd, traceNorm_smul_nonneg hq]
  nlinarith

/-- **Equality at the maximally entangled input.** Each harmful branch is orthogonal to the
ideal joint state. The harmful branches need not be orthogonal to one another. -/
theorem traceDist_recoveredState_maxEntangled (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0)
    (hV : IsCodeIsometry A B V) (hp : ∀ e, 0 ≤ p e) (hsum : ∑ e, p e = 1) :
    traceDist (recoveredState p V (maxEntangled n)) (applyLeft V (maxEntangled n))
      = failureMass p A B := by
  classical
  have := hV.neZero
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 this.ne
  have hρ : IsDensityOperator (maxEntangled n) := isDensityOperator_maxEntangled
  refine le_antisymm (traceDist_recoveredState_le hAB hV hp hsum hρ) ?_
  have hid : applyLeft V (maxEntangled n) * applyLeft V (maxEntangled n)
      = applyLeft V (maxEntangled n) := by
    rw [applyLeft_maxEntangled_mul, hV.isometry, Matrix.trace_one, Fintype.card_fin]
    unfold applyLeft maxEntangled
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    field_simp
  refine le_traceDist_of_mul_eq (isDensityOperator_applyLeft hV.isometry hρ) hid
    (isDensityOperator_recoveredState hV.isometry hp hsum hρ) ?_
  rw [recoveredState_eq_add hAB hV hsum, Matrix.add_mul, Matrix.smul_mul, hid, Matrix.sum_mul,
    Finset.sum_eq_zero, add_zero]
  intro e _
  split
  · exact Matrix.zero_mul _
  · next he =>
    rw [Matrix.smul_mul, applyLeft_maxEntangled_mul, hV.trace_compression he, mul_zero, zero_smul,
      smul_zero]

/-! ### The half diamond distance -/

/-- Kraus operators `√p(e) X(a) Z(b) V` of storage with Pauli residuals of law `p`. The output
basis is numbered by `β`; the results below hold for every numbering `β`. -/
noncomputable def storedKraus (β : Fin (2 ^ Fintype.card ι) ≃ Bits ι) (p : PauliLabel ι → ℝ)
    (V : Matrix (Bits ι) (Fin n) ℂ) :
    Fin (Fintype.card (PauliLabel ι)) → Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ :=
  fun j => ((√(p ((Fintype.equivFin _).symm j)) : ℝ) : ℂ) •
    (pauliXZ ((Fintype.equivFin _).symm j) * V).submatrix β id

/-- The ideal storage channel `ρ ↦ V ρ Vᴴ`, with one Kraus operator. The output basis is
numbered by `β`. -/
def idealKraus (β : Fin (2 ^ Fintype.card ι) ≃ Bits ι) (V : Matrix (Bits ι) (Fin n) ℂ) :
    Fin 1 → Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ :=
  fun _ => V.submatrix β id

variable (β : Fin (2 ^ Fintype.card ι) ≃ Bits ι)

/-- The numbering of the output basis, with the reference. -/
def bitsProdEquiv (β : Fin (2 ^ Fintype.card ι) ≃ Bits ι) (α : Type*) :
    Fin (2 ^ Fintype.card ι) × α ≃ Bits ι × α :=
  β.prodCongr (Equiv.refl α)

omit [DecidableEq ι] in
theorem applyLeft_submatrix (W : Matrix (Bits ι) (Fin n) ℂ)
    (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    applyLeft (W.submatrix β id) ρ
      = (applyLeft W ρ).submatrix (bitsProdEquiv β α) (bitsProdEquiv β α) := rfl

omit [DecidableEq ι] in
theorem stabOut_idealKraus (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    stabOut (idealKraus β V) ρ
      = (applyLeft V ρ).submatrix (bitsProdEquiv β α) (bitsProdEquiv β α) := by
  rw [← applyLeft_submatrix]
  simp [stabOut, idealKraus, applyLeft]

theorem stabOut_storedKraus (hp : ∀ e, 0 ≤ p e) (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    stabOut (storedKraus β p V) ρ
      = (recoveredState p V ρ).submatrix (bitsProdEquiv β α) (bitsProdEquiv β α) := by
  have h : ∀ (c : ℝ) (W : Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ),
      applyLeft ((c : ℂ) • W) ρ = ((c * c : ℝ) : ℂ) • applyLeft W ρ := fun c W => by
    unfold applyLeft
    rw [Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    simp
  have h1 : stabOut (storedKraus β p V) ρ = ∑ j, applyLeft (storedKraus β p V j) ρ := rfl
  rw [h1]
  simp only [storedKraus, h, Real.mul_self_sqrt (hp _)]
  rw [(Fintype.equivFin (PauliLabel ι)).symm.sum_comp fun e =>
    (p e : ℂ) • applyLeft ((pauliXZ e * V).submatrix β id) ρ]
  ext x y
  simp [recoveredState, Matrix.sum_apply, applyLeft_submatrix]

/-- The noisy storage map preserves the trace. -/
theorem isRectKrausChannel_storedKraus (hV : Vᴴ * V = 1) (hp : ∀ e, 0 ≤ p e)
    (hsum : ∑ e, p e = 1) : IsRectKrausChannel (storedKraus β p V) := by
  have hs : ∀ W : Matrix (Bits ι) (Fin n) ℂ,
      (W.submatrix β id)ᴴ * W.submatrix β id = Wᴴ * W := fun W => by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have h : ∀ e, (((√(p e) : ℝ) : ℂ) • (pauliXZ e * V).submatrix β id)ᴴ
      * (((√(p e) : ℝ) : ℂ) • (pauliXZ e * V).submatrix β id)
      = (p e : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := fun e => by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hs, pauliXZ_mul_isometry hV,
      smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp e)]
  unfold IsRectKrausChannel storedKraus
  simp only [h]
  rw [(Fintype.equivFin (PauliLabel ι)).symm.sum_comp fun e =>
    (p e : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ), ← Finset.sum_smul, ← Complex.ofReal_sum, hsum,
    Complex.ofReal_one, one_smul]

theorem traceDist_stabOut_storedKraus (hp : ∀ e, 0 ≤ p e)
    (ρ : Matrix (Fin n × α) (Fin n × α) ℂ) :
    traceDist (stabOut (storedKraus β p V) ρ) (stabOut (idealKraus β V) ρ)
      = traceDist (recoveredState p V ρ) (applyLeft V ρ) := by
  unfold traceDist
  rw [stabOut_storedKraus β hp, stabOut_idealKraus,
    ← traceNorm_reindex_equiv (bitsProdEquiv β α) (recoveredState p V ρ - applyLeft V ρ)]
  rfl

/-- **The half diamond distance of storage is the failure probability.** The normalization is
that of `rectDiamondDist`: the supremum of the trace distance `½‖·‖₁`, so the diamond norm of
the difference is `2 * failureMass`. The value does not depend on the numbering `β`. -/
theorem rectDiamondDist_storedKraus (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0)
    (hV : IsCodeIsometry A B V) (hp : ∀ e, 0 ≤ p e) (hsum : ∑ e, p e = 1) :
    rectDiamondDist (storedKraus β p V) (idealKraus β V) = failureMass p A B := by
  refine le_antisymm (Real.sSup_le ?_ (failureMass_nonneg hp)) ?_
  · rintro d ⟨ρ, hρ, rfl⟩
    rw [traceDist_stabOut_storedKraus β hp]
    exact traceDist_recoveredState_le hAB hV hp hsum hρ
  · have := hV.neZero
    rw [← traceDist_recoveredState_maxEntangled hAB hV hp hsum,
      ← traceDist_stabOut_storedKraus β hp]
    exact le_ancillaDiamondDist _ _ isDensityOperator_maxEntangled

end Recovered

/-! ### Random residual labels

Below, `K` is an implementation of the noisy storage and recovery, as a channel from the
stored space to the data qubits only: ancillas and measurement records are traced out. The
hypothesis `hK` says that on every input with a reference `K` acts as the classical Pauli
mixture given by the law of the residual label, in the numbering `β` of the output basis.
`storedKraus` satisfies `hK` trivially; for a circuit it must be proved, including that the
correction is applied and the record discarded. `SyndromeRecovery.lean` proves it for one
perfect round. It is not derived for faulty rounds. -/

section Link

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of a random residual label. -/
noncomputable def residualLaw (μ : Measure Ω) (r : Ω → PauliLabel ι) (e : PauliLabel ι) : ℝ :=
  μ.real (r ⁻¹' {e})

omit [Fintype ι] in
theorem residualLaw_nonneg (μ : Measure Ω) (r : Ω → PauliLabel ι) (e : PauliLabel ι) :
    0 ≤ residualLaw μ r e := measureReal_nonneg

variable [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {r : Ω → PauliLabel ι}

theorem sum_residualLaw (hr : ∀ e, MeasurableSet (r ⁻¹' {e})) : ∑ e, residualLaw μ r e = 1 := by
  unfold residualLaw
  rw [sum_measureReal_preimage_singleton _ fun e _ => hr e]
  simp

/-- `failureMass` of the law is the probability that the residual is not a stabilizer. -/
theorem failureMass_residualLaw (hr : ∀ e, MeasurableSet (r ⁻¹' {e}))
    (A B : Submodule (ZMod 2) (Bits ι)) :
    failureMass (residualLaw μ r) A B = μ.real {ω | r ω ∉ A.prod B} := by
  classical
  have h : failureMass (residualLaw μ r) A B
      = ∑ e ∈ Finset.univ.filter (fun e => e ∉ A.prod B), residualLaw μ r e := by
    rw [failureMass, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by by_cases h : e ∈ A.prod B <;> simp [h]
  rw [h]
  unfold residualLaw
  rw [sum_measureReal_preimage_singleton _ fun e _ => hr e]
  congr 1
  ext ω
  simp

variable (β : Fin (2 ^ Fintype.card ι) ≃ Bits ι) {A B : Submodule (ZMod 2) (Bits ι)} {n : ℕ}
  {V : Matrix (Bits ι) (Fin n) ℂ}

/-- **The half diamond distance is the probability that the residual is not a stabilizer**,
for any random residual label `r`. -/
theorem rectDiamondDist_residualLaw (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0)
    (hV : IsCodeIsometry A B V) (hr : ∀ e, MeasurableSet (r ⁻¹' {e})) :
    rectDiamondDist (storedKraus β (residualLaw μ r) V) (idealKraus β V)
      = μ.real {ω | r ω ∉ A.prod B} := by
  rw [rectDiamondDist_storedKraus β hAB hV (residualLaw_nonneg _ _) (sum_residualLaw hr),
    failureMass_residualLaw hr]

/-- The same for an implementation `K` that acts as the mixture of the residuals. -/
theorem rectDiamondDist_eq_of_residualLaw (hAB : ∀ a ∈ A, ∀ b ∈ B, b ⬝ᵥ a = 0)
    (hV : IsCodeIsometry A B V) (hr : ∀ e, MeasurableSet (r ⁻¹' {e}))
    {m : ℕ} {K : Fin m → Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ}
    (hK : ∀ τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator τ →
      stabOut K τ = stabOut (storedKraus β (residualLaw μ r) V) τ) :
    rectDiamondDist K (idealKraus β V) = μ.real {ω | r ω ∉ A.prod B} := by
  rw [rectDiamondDist_congr_left hK, rectDiamondDist_residualLaw β hAB hV hr]

omit [Fintype ι] [DecidableEq ι] in
/-- Every event for a random variable in a finite type is measurable if the fibres are. -/
theorem measurableSet_preimage_of_fibres {F : Type*} [Finite F] {f : Ω → F}
    (hf : ∀ v, MeasurableSet (f ⁻¹' {v})) (s : Set F) : MeasurableSet (f ⁻¹' s) := by
  rw [← Set.biUnion_preimage_singleton]
  exact s.toFinite.measurableSet_biUnion fun v _ => hf v

omit [Fintype ι] [DecidableEq ι] in
/-- A label whose `X` part is a function of `f` and whose `Z` part is a function of `g` has
measurable fibres if `f` and `g` do. -/
theorem measurableSet_label {F G : Type*} [Finite F] [Finite G] {f : Ω → F} {g : Ω → G}
    (hf : ∀ v, MeasurableSet (f ⁻¹' {v})) (hg : ∀ v, MeasurableSet (g ⁻¹' {v}))
    (φ : F → Bits ι) (ψ : G → Bits ι) (e : PauliLabel ι) :
    MeasurableSet ((fun ω => ((φ (f ω), ψ (g ω)) : PauliLabel ι)) ⁻¹' {e}) := by
  have h : (fun ω => ((φ (f ω), ψ (g ω)) : PauliLabel ι)) ⁻¹' {e}
      = f ⁻¹' {v | φ v = e.1} ∩ g ⁻¹' {v | ψ v = e.2} := by
    ext ω; exact Prod.ext_iff
  rw [h]
  exact (measurableSet_preimage_of_fibres hf _).inter (measurableSet_preimage_of_fibres hg _)

end Link

/-! ### Residuals of a CSS decoder -/

namespace CSSCode

variable {ρ ρ' : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- The two row spaces of a CSS code are orthogonal. -/
theorem rowSpace_orthogonal (Q : CSSCode ρ ρ' ι) :
    ∀ a ∈ rowSpace Q.HX, ∀ b ∈ rowSpace Q.HZ, b ⬝ᵥ a = 0 := by
  intro a ha b hb
  unfold rowSpace at ha hb
  induction ha using Submodule.span_induction with
  | zero => exact dotProduct_zero _
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [dotProduct_comm]
      exact congrFun (congrFun Q.orthogonal i) j

/-- What is left on the qubits after the two corrections. -/
def residual (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (eX eZ : ι → ZMod 2) : PauliLabel ι :=
  (eX + DX (Q.HZ *ᵥ eX), eZ + DZ (Q.HX *ᵥ eZ))

/-- A logical failure is a residual that is not a stabilizer. `LogicalFailure` includes the
residuals with nonzero syndrome; for a minimum-weight decoder the syndrome is zero. -/
theorem logicalFailure_iff (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (eX eZ : ι → ZMod 2) :
    Q.LogicalFailure DX DZ eX eZ ↔
      Q.residual DX DZ eX eZ ∉ (rowSpace Q.HX).prod (rowSpace Q.HZ) := by
  rw [Submodule.mem_prod, not_and_or]; rfl

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem measurableSet_residual (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) {eX eZ : Ω → ι → ZMod 2}
    (hX : ∀ v, MeasurableSet (eX ⁻¹' {v})) (hZ : ∀ v, MeasurableSet (eZ ⁻¹' {v}))
    (e : PauliLabel ι) :
    MeasurableSet ((fun ω => Q.residual DX DZ (eX ω) (eZ ω)) ⁻¹' {e}) :=
  measurableSet_label hX hZ (fun v => v + DX (Q.HZ *ᵥ v)) (fun v => v + DZ (Q.HX *ᵥ v)) e

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ}
  (β : Fin (2 ^ Fintype.card ι) ≃ Bits ι)

/-- **The half diamond distance of storage is the probability of a logical failure.** The
two error parts `eX`, `eZ` may be correlated in any way; their joint law is used.
`LogicalFailure` includes the residuals with nonzero syndrome; for a minimum-weight decoder
the syndrome is zero. -/
theorem rectDiamondDist_eq_measure_failure (Q : CSSCode ρ ρ' ι)
    (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2)
    {eX eZ : Ω → ι → ZMod 2} (hX : ∀ v, MeasurableSet (eX ⁻¹' {v}))
    (hZ : ∀ v, MeasurableSet (eZ ⁻¹' {v}))
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) :
    rectDiamondDist
        (storedKraus β (residualLaw μ fun ω => Q.residual DX DZ (eX ω) (eZ ω)) V)
        (idealKraus β V)
      = μ.real {ω | Q.LogicalFailure DX DZ (eX ω) (eZ ω)} := by
  rw [rectDiamondDist_residualLaw β Q.rowSpace_orthogonal hV
    (Q.measurableSet_residual DX DZ hX hZ)]
  simp only [logicalFailure_iff]

/-- **From a bound on bit strings to a bound on stored states.** `K` is any implementation
of the noisy storage and recovery. It outputs the data qubits only; ancillas and records are
traced out. The hypothesis `hK` says that on every input with a reference it acts as the
classical Pauli mixture given by the law of the residuals. `storedKraus` satisfies `hK`
trivially; for a circuit it must be proved, including that the correction is applied and the
record discarded. -/
theorem stored_state_error_le (Q : CSSCode ρ ρ' ι)
    {DX : (ρ' → ZMod 2) → ι → ZMod 2} {DZ : (ρ → ZMod 2) → ι → ZMod 2}
    {eX eZ : Ω → ι → ZMod 2} (hX : ∀ v, MeasurableSet (eX ⁻¹' {v}))
    (hZ : ∀ v, MeasurableSet (eZ ⁻¹' {v}))
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {m : ℕ} {K : Fin m → Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ}
    (hK : ∀ τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator τ →
      stabOut K τ
        = stabOut (storedKraus β (residualLaw μ fun ω => Q.residual DX DZ (eX ω) (eZ ω)) V) τ)
    {ε : ℝ≥0∞} (hε : μ {ω | Q.LogicalFailure DX DZ (eX ω) (eZ ω)} ≤ ε) :
    ENNReal.ofReal (rectDiamondDist K (idealKraus β V)) ≤ ε := by
  rw [rectDiamondDist_congr_left hK, Q.rectDiamondDist_eq_measure_failure β DX DZ hX hZ hV,
    ofReal_measureReal]
  exact hε

/-- **Stored states below the threshold.** Checks of weight at most `w`, local stochastic
noise at rate `p < p₀ = rowThreshold w = 1/(4(w-1)²)`, one perfect syndrome measurement and
separate minimum-weight decoding. Under the hypothesis `hK` that `K` acts as the Pauli
mixture of the residuals, the half diamond distance between `K` and ideal storage is at most
`(2n/(d(w-1))) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`, for code distance at least `d ≥ 1`: the
bound of `CSSCode.measure_failure_le_rowWeight_div`. Here `p` is the rate of "`X` or `Z`" on a
qubit: one event `fail i` covers both types of error on qubit `i`. -/
theorem stored_state_error_le_rowWeight (Q : CSSCode ρ ρ' ι) {d w : ℕ}
    (hd : Q.DistanceAtLeast d) (hd1 : 1 ≤ d) (hw : 2 ≤ w)
    (hrowX : ∀ r, (Finset.univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hrowZ : ∀ r, (Finset.univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    {DX : (ρ' → ZMod 2) → ι → ZMod 2} (hDX : IsMinWeightDecoder Q.HZ DX)
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDZ : IsMinWeightDecoder Q.HX DZ)
    {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < rowThreshold w)
    {eX eZ : Ω → ι → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i)
    (hX : ∀ v, MeasurableSet (eX ⁻¹' {v})) (hZ : ∀ v, MeasurableSet (eZ ⁻¹' {v}))
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {m : ℕ} {K : Fin m → Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ}
    (hK : ∀ τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator τ →
      stabOut K τ
        = stabOut (storedKraus β (residualLaw μ fun ω => Q.residual DX DZ (eX ω) (eZ ω)) V) τ) :
    rectDiamondDist K (idealKraus β V) ≤
      2 * Fintype.card ι / (d * ((w : ℝ) - 1)) *
        (((p : ℝ) / rowThreshold w) ^ ((d : ℝ) / 2) / (1 - √(p / rowThreshold w))) := by
  have h1 := sqrt_div_rowThreshold_lt_one hw hp
  have h2 : (0 : ℝ) ≤ (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have h3 := (rowThreshold_pos hw).le
  refine (ENNReal.ofReal_le_ofReal_iff ?_).1 (Q.stored_state_error_le β hX hZ hV hK
    (Q.measure_failure_le_rowWeight_div hd hd1 hw hrowX hrowZ hDX hDZ hloc hp heX heZ))
  exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))

/-! ### Repeated faulty measurement

The label is the total qubit error of the history together with the total qubit error of the
decoded history. Flips of measured bits enter only through the record; they leave no operator
on the data. -/

section Repeated

variable [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] {T : ℕ}

/-- What is left on the qubits after `T` faulty rounds, a perfect one and the corrections. -/
def repeatedResidual (Q : CSSCode ρ ρ' ι)
    (DX : (Fin (T + 1) → ρ' → ZMod 2) → Loc ι ρ' T → ZMod 2)
    (DZ : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2)
    (hX : Loc ι ρ' T → ZMod 2) (hZ : Loc ι ρ T → ZMod 2) : PauliLabel ι :=
  (total hX + total (DX (record Q.HZ hX)), total hZ + total (DZ (record Q.HX hZ)))

omit [DecidableEq ρ] [DecidableEq ρ'] in
/-- **Repeated measurement: the half diamond distance is the probability of
`RepeatedFailure`**, for any `K` satisfying `hK`. -/
theorem rectDiamondDist_eq_measure_repeatedFailure (Q : CSSCode ρ ρ' ι)
    (DX : (Fin (T + 1) → ρ' → ZMod 2) → Loc ι ρ' T → ZMod 2)
    (DZ : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2)
    {hX : Ω → Loc ι ρ' T → ZMod 2} {hZ : Ω → Loc ι ρ T → ZMod 2}
    (hXm : ∀ v, MeasurableSet (hX ⁻¹' {v})) (hZm : ∀ v, MeasurableSet (hZ ⁻¹' {v}))
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {m : ℕ} {K : Fin m → Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ}
    (hK : ∀ τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator τ →
      stabOut K τ = stabOut (storedKraus β
        (residualLaw μ fun ω => Q.repeatedResidual DX DZ (hX ω) (hZ ω)) V) τ) :
    rectDiamondDist K (idealKraus β V)
      = μ.real {ω | Q.RepeatedFailure DX DZ (hX ω) (hZ ω)} := by
  rw [rectDiamondDist_eq_of_residualLaw β Q.rowSpace_orthogonal hV
    (measurableSet_label hXm hZm (fun v => total v + total (DX (record Q.HZ v)))
      fun v => total v + total (DZ (record Q.HX v))) hK]
  simp only [Submodule.mem_prod, not_and_or]
  rfl

/-- **Stored states with repeated faulty measurement.** Checks of weight at most `w`, code
distance at least `d ≥ 1`, and separate minimum-weight decoding of the two records; qubit
errors before each of `T + 1` rounds and flips in the first `T` rounds are local stochastic
noise at rate `p < p₀ = 1/(4(w+1)²)`; the last round is perfect. Under the hypothesis `hK`
that `K` acts as the Pauli mixture of the residuals, the half diamond distance between `K` and
ideal storage is at most
`((2n(T+1) + (|ρ|+|ρ'|)T) / (d(w+1))) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`, the bound of
`CSSCode.measure_repeated_failure_le_rowWeight_div`. One event per qubit and round covers `X`
and `Z` errors together. -/
theorem stored_state_error_repeated_le_rowWeight (Q : CSSCode ρ ρ' ι) {d w : ℕ}
    (hd : Q.DistanceAtLeast d) (hd1 : 1 ≤ d)
    (hrowX : ∀ r, (Finset.univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hrowZ : ∀ r, (Finset.univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    {DX : (Fin (T + 1) → ρ' → ZMod 2) → Loc ι ρ' T → ZMod 2}
    (hDX : IsMinWeightHistoryDecoder Q.HZ DX)
    {DZ : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2}
    (hDZ : IsMinWeightHistoryDecoder Q.HX DZ)
    {fail : Loc ι (ρ ⊕ ρ') T → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < rowThreshold (w + 2))
    {hX : Ω → Loc ι ρ' T → ZMod 2} {hZ : Ω → Loc ι ρ T → ZMod 2}
    (hXq : ∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hXf : ∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r)))
    (hZq : ∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hZf : ∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r)))
    (hXm : ∀ v, MeasurableSet (hX ⁻¹' {v})) (hZm : ∀ v, MeasurableSet (hZ ⁻¹' {v}))
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {m : ℕ} {K : Fin m → Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ}
    (hK : ∀ τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator τ →
      stabOut K τ = stabOut (storedKraus β
        (residualLaw μ fun ω => Q.repeatedResidual DX DZ (hX ω) (hZ ω)) V) τ) :
    rectDiamondDist K (idealKraus β V) ≤
      (2 * Fintype.card ι * (T + 1) + (Fintype.card ρ + Fintype.card ρ') * T) /
          (d * ((w : ℝ) + 1)) * (((p : ℝ) / rowThreshold (w + 2)) ^ ((d : ℝ) / 2) /
          (1 - √(p / rowThreshold (w + 2)))) := by
  have h1 := sqrt_div_rowThreshold_lt_one (by omega : 2 ≤ w + 2) hp
  have h3 := (rowThreshold_pos (by omega : 2 ≤ w + 2)).le
  rw [Q.rectDiamondDist_eq_measure_repeatedFailure β DX DZ hXm hZm hV hK]
  refine ENNReal.toReal_le_of_le_ofReal ?_
    (Q.measure_repeated_failure_le_rowWeight_div hd hd1 hrowX hrowZ hDX hDZ hloc hp hXq hXf hZq
      hZf)
  exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))

/-! ### Faults inside the measurement circuits

The label is the final qubit error of the fault model of `SyndromeCircuit` together with the
qubit error of the decoded faults. That a circuit with one ancilla per check, started on an
encoded state, acts as the mixture of these labels is the hypothesis `hK`. -/

variable {D : ℕ}

/-- What is left on the qubits after `T` rounds with circuit faults, a perfect round and the
corrections. -/
def circuitResidual (Q : CSSCode ρ ρ' ι) {τX : ρ → ι → Fin D} {τZ : ρ' → ι → Fin D}
    (DX : (Fin (T + 1) → ρ' → ZMod 2) → Fin T × (Q.xRound τX τZ).Fault → ZMod 2)
    (DZ : (Fin (T + 1) → ρ → ZMod 2) → Fin T × (Q.zRound τX τZ).Fault → ZMod 2)
    (fX : Fin T × (Q.xRound τX τZ).Fault → ZMod 2)
    (fZ : Fin T × (Q.zRound τX τZ).Fault → ZMod 2) : PauliLabel ι :=
  ((Q.xRound τX τZ).qubitError fX (Fin.last T) + (Q.xRound τX τZ).qubitError
      (DX ((Q.xRound τX τZ).measured fX)) (Fin.last T),
    (Q.zRound τX τZ).qubitError fZ (Fin.last T) + (Q.zRound τX τZ).qubitError
      (DZ ((Q.zRound τX τZ).measured fZ)) (Fin.last T))

/-- **Circuit faults: the half diamond distance is the probability of `CircuitFailure`**, for
any `K` satisfying `hK`. -/
theorem rectDiamondDist_eq_measure_circuitFailure (Q : CSSCode ρ ρ' ι)
    {τX : ρ → ι → Fin D} {τZ : ρ' → ι → Fin D}
    (DX : (Fin (T + 1) → ρ' → ZMod 2) → Fin T × (Q.xRound τX τZ).Fault → ZMod 2)
    (DZ : (Fin (T + 1) → ρ → ZMod 2) → Fin T × (Q.zRound τX τZ).Fault → ZMod 2)
    {fX : Ω → Fin T × (Q.xRound τX τZ).Fault → ZMod 2}
    {fZ : Ω → Fin T × (Q.zRound τX τZ).Fault → ZMod 2}
    (hXm : ∀ v, MeasurableSet (fX ⁻¹' {v})) (hZm : ∀ v, MeasurableSet (fZ ⁻¹' {v}))
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {m : ℕ} {K : Fin m → Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ}
    (hK : ∀ τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator τ →
      stabOut K τ = stabOut (storedKraus β
        (residualLaw μ fun ω => Q.circuitResidual DX DZ (fX ω) (fZ ω)) V) τ) :
    rectDiamondDist K (idealKraus β V)
      = μ.real {ω | Q.CircuitFailure DX DZ (fX ω) (fZ ω)} := by
  rw [rectDiamondDist_eq_of_residualLaw β Q.rowSpace_orthogonal hV
    (measurableSet_label hXm hZm
      (fun v => (Q.xRound τX τZ).qubitError v (Fin.last T) + (Q.xRound τX τZ).qubitError
        (DX ((Q.xRound τX τZ).measured v)) (Fin.last T))
      fun v => (Q.zRound τX τZ).qubitError v (Fin.last T) + (Q.zRound τX τZ).qubitError
        (DZ ((Q.zRound τX τZ).measured v)) (Fin.last T)) hK]
  simp only [Submodule.mem_prod, not_and_or]
  rfl

/-- **Stored states under circuit faults.** Checks of weight at most `w`, qubits in at most `c`
checks of each type, code distance at least `d`, `1 ≤ w`, `1 ≤ c`, and separate minimum-fault
decoding of the two types; `T` rounds with one ancilla per check and `D` layers of CNOTs, and a
perfect last round. For each error type the elementary faults are local stochastic noise at
rate `p < p₀ = clusterThreshold k`, `k = circuitDegree w c D`. Under the hypothesis `hK` that
`K` acts as the Pauli mixture of the residuals, the half diamond distance between `K` and ideal
storage is at most `(2TN/k) (p/p₀)^(⌈d/s⌉/2) / (1 - (p/p₀)^(1/2))`, where `s = max 1 (w/2)` and
`N = (D+1)(n + |ρ| + |ρ'|) + (|ρ| + |ρ'|) w`: the bound of `CSSCode.measure_circuit_failure_le`.
As there, the statement describes a circuit when the schedule is `RoundCircuit.Valid`. -/
theorem stored_state_error_circuit_le (Q : CSSCode ρ ρ' ι) {d w c : ℕ}
    (hd : Q.DistanceAtLeast d) (hw : 1 ≤ w) (hc : 1 ≤ c)
    (hrowX : ∀ r, (Finset.univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hcolX : ∀ i, (Finset.univ.filter fun r => Q.HX r i ≠ 0).card ≤ c)
    (hrowZ : ∀ r, (Finset.univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    (hcolZ : ∀ i, (Finset.univ.filter fun r => Q.HZ r i ≠ 0).card ≤ c)
    {τX : ρ → ι → Fin D} {τZ : ρ' → ι → Fin D}
    {DX : (Fin (T + 1) → ρ' → ZMod 2) → Fin T × (Q.xRound τX τZ).Fault → ZMod 2}
    (hDX : (Q.xRound τX τZ).IsMinFaultDecoder DX)
    {DZ : (Fin (T + 1) → ρ → ZMod 2) → Fin T × (Q.zRound τX τZ).Fault → ZMod 2}
    (hDZ : (Q.zRound τX τZ).IsMinFaultDecoder DZ)
    {p : ℝ≥0} (hp : (p : ℝ) < clusterThreshold (RoundCircuit.circuitDegree w c D))
    {failX : Fin T × (Q.xRound τX τZ).Fault → Set Ω} (hlocX : LocalStoch μ failX p)
    {failZ : Fin T × (Q.zRound τX τZ).Fault → Set Ω} (hlocZ : LocalStoch μ failZ p)
    {fX : Ω → Fin T × (Q.xRound τX τZ).Fault → ZMod 2} (hfX : ∀ ω y, fX ω y ≠ 0 → ω ∈ failX y)
    {fZ : Ω → Fin T × (Q.zRound τX τZ).Fault → ZMod 2} (hfZ : ∀ ω y, fZ ω y ≠ 0 → ω ∈ failZ y)
    (hXm : ∀ v, MeasurableSet (fX ⁻¹' {v})) (hZm : ∀ v, MeasurableSet (fZ ⁻¹' {v}))
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    {m : ℕ} {K : Fin m → Matrix (Fin (2 ^ Fintype.card ι)) (Fin n) ℂ}
    (hK : ∀ τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator τ →
      stabOut K τ = stabOut (storedKraus β
        (residualLaw μ fun ω => Q.circuitResidual DX DZ (fX ω) (fZ ω)) V) τ) :
    rectDiamondDist K (idealKraus β V) ≤
      2 * T * ((D + 1) * (Fintype.card ι + Fintype.card ρ + Fintype.card ρ') +
          (Fintype.card ρ + Fintype.card ρ') * w) / RoundCircuit.circuitDegree w c D *
        (√(p / clusterThreshold (RoundCircuit.circuitDegree w c D)) ^
            ((d + max 1 (w / 2) - 1) / max 1 (w / 2)) /
          (1 - √(p / clusterThreshold (RoundCircuit.circuitDegree w c D)))) := by
  have h1 : √((p : ℝ) / clusterThreshold (RoundCircuit.circuitDegree w c D)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow,
      div_lt_one (clusterThreshold_pos (RoundCircuit.one_le_circuitDegree hw hc D))]
    exact hp
  rw [Q.rectDiamondDist_eq_measure_circuitFailure β DX DZ hXm hZm hV hK]
  refine ENNReal.toReal_le_of_le_ofReal ?_ (Q.measure_circuit_failure_le hd hw hc hrowX hcolX
    hrowZ hcolZ hDX hDZ hp hlocX hlocZ hfX hfZ)
  exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))

end Repeated

end CSSCode

/-! ### Controls on one qubit without stabilizers -/

theorem codeProjector_bot [DecidableEq ι] :
    codeProjector (⊥ : Submodule (ZMod 2) (Bits ι)) ⊥ = 1 := by
  classical
  have h : ∀ e : PauliLabel ι,
      (if e ∈ (⊥ : Submodule (ZMod 2) (Bits ι)).prod (⊥ : Submodule (ZMod 2) (Bits ι))
        then pauliXZ e else 0) = if e = 0 then pauliXZ e else 0 := fun e => by
    simp [Submodule.prod_bot]
  unfold codeProjector
  simp only [h]
  rw [Finset.sum_ite_eq' Finset.univ 0, ite_eq_left (Finset.mem_univ _), pauliXZ_zero,
    Submodule.prod_bot]
  simp

/-- With probability `1/10` a bit flip and a phase flip occur together; otherwise nothing
happens. -/
noncomputable def coincidentLaw (e : PauliLabel (Fin 1)) : ℝ :=
  if e = 0 then 9 / 10 else if e = (1, 1) then 1 / 10 else 0

/-- **Marginals double count simultaneous faults.** The two one-type failure probabilities
of `coincidentLaw` are `1/10` each, with sum `2/10`; the state error is `1/10`. -/
theorem coincidentLaw_control (β : Fin (2 ^ Fintype.card (Fin 1)) ≃ Bits (Fin 1)) :
    (∑ e : PauliLabel (Fin 1), if e.1 = 0 then 0 else coincidentLaw e) = 1 / 10 ∧
    (∑ e : PauliLabel (Fin 1), if e.2 = 0 then 0 else coincidentLaw e) = 1 / 10 ∧
    ∃ (n : ℕ) (V : Matrix (Bits (Fin 1)) (Fin n) ℂ), IsCodeIsometry ⊥ ⊥ V ∧
      rectDiamondDist (storedKraus β coincidentLaw V) (idealKraus β V) = 1 / 10 := by
  classical
  have hne : ((1, 1) : PauliLabel (Fin 1)) ≠ 0 := by decide
  have hsplit : ∀ f : PauliLabel (Fin 1) → ℝ, (∀ e, e ≠ 0 → e ≠ (1, 1) → f e = 0) →
      ∑ e, f e = f 0 + f (1, 1) := fun f hf => by
    rw [← Finset.sum_pair hne.symm]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    exact hf e he.1 he.2
  have hp : ∀ e, 0 ≤ coincidentLaw e := fun e => by
    unfold coincidentLaw; split_ifs <;> norm_num
  have h0 : coincidentLaw 0 = 9 / 10 := by simp [coincidentLaw]
  have h1 : coincidentLaw (1, 1) = 1 / 10 := by
    rw [coincidentLaw, ite_eq_right hne, ite_eq_left rfl]
  have hz : ∀ e, e ≠ 0 → e ≠ (1, 1) → coincidentLaw e = 0 := fun e h h' => by
    rw [coincidentLaw, ite_eq_right h, ite_eq_right h']
  have hsum : ∑ e, coincidentLaw e = 1 := by rw [hsplit _ hz, h0, h1]; norm_num
  have horth : ∀ a ∈ (⊥ : Submodule (ZMod 2) (Bits (Fin 1))),
      ∀ b ∈ (⊥ : Submodule (ZMod 2) (Bits (Fin 1))), b ⬝ᵥ a = 0 := fun a ha b _ => by
    rw [(Submodule.mem_bot _).1 ha, dotProduct_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit _ fun e h h' => by rw [hz e h h', ite_self]]; simp [h1]
  · rw [hsplit _ fun e h h' => by rw [hz e h h', ite_self]]; simp [h1]
  · obtain ⟨n, V, hV⟩ := exists_isCodeIsometry horth
    refine ⟨n, V, hV, ?_⟩
    rw [rectDiamondDist_storedKraus β horth hV hp hsum, failureMass,
      hsplit _ fun e h h' => by rw [hz e h h', ite_self]]
    simp [h1]

/-- The basis vector `0` of one qubit, as an isometry from a one-dimensional space. -/
def zeroVector : Matrix (Bits (Fin 1)) (Fin 1) ℂ := Matrix.of fun x _ => if x = 0 then 1 else 0

/-- A phase flip that always happens. -/
noncomputable def phaseLaw (e : PauliLabel (Fin 1)) : ℝ := if e = (0, 1) then 1 else 0

/-- **The isometry must reach the whole code space.** `zeroVector` is an isometry into the
code space but not onto it. The phase flip fails with probability one, and yet the stored
state is unchanged: the distance is `0`, not `failureMass = 1`. -/
theorem proper_subspace_control (β : Fin (2 ^ Fintype.card (Fin 1)) ≃ Bits (Fin 1)) :
    zeroVectorᴴ * zeroVector = 1 ∧
    codeProjector (⊥ : Submodule (ZMod 2) (Bits (Fin 1))) ⊥ * zeroVector = zeroVector ∧
    zeroVector * zeroVectorᴴ ≠ codeProjector (⊥ : Submodule (ZMod 2) (Bits (Fin 1))) ⊥ ∧
    failureMass phaseLaw ⊥ ⊥ = 1 ∧
    rectDiamondDist (storedKraus β phaseLaw zeroVector) (idealKraus β zeroVector) = 0 := by
  classical
  have hp : ∀ e, 0 ≤ phaseLaw e := fun e => by unfold phaseLaw; split_ifs <;> norm_num
  have hfix : pauliXZ ((0, 1) : PauliLabel (Fin 1)) * zeroVector = zeroVector := by
    ext x j
    simp [pauliXZ, zeroVector, Matrix.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [zeroVector, Matrix.mul_apply]
  · rw [codeProjector_bot, Matrix.one_mul]
  · rw [codeProjector_bot]
    intro h
    have h1 := congrFun (congrFun h 1) 1
    simp [zeroVector, Matrix.mul_apply] at h1
  · rw [failureMass, Finset.sum_eq_single (0, 1)]
    · simp [phaseLaw]
    · intro e _ he
      simp [phaseLaw, he]
    · simp
  · have h : ∀ τ : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ,
        recoveredState phaseLaw zeroVector τ = applyLeft zeroVector τ := fun τ => by
      rw [recoveredState, Finset.sum_eq_single (0, 1)]
      · rw [hfix]; simp [phaseLaw]
      · intro e _ he
        simp [phaseLaw, he]
      · simp
    refine le_antisymm (Real.sSup_le ?_ le_rfl) (ancillaDiamondDist_nonneg (α := Fin 1) _ _)
    rintro d ⟨τ, -, rfl⟩
    rw [traceDist_stabOut_storedKraus β hp, h, traceDist_self]

end SKEFTHawking.FaultTolerance
