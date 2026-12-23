import SKEFTHawking.FKLW.ToffoliBenchmark
import SKEFTHawking.FKLW.CliffordCCZSU8PauliWords

/-!
# A five-CCZ implementation of the D8 benchmark

The replay in `papers/D8/toffoli_exact_search.mjs` acts on rows in time order.
The literal alphabet numbers wires from the most significant end and lifts H to
iH. We reverse the replay for `interp`, reverse CNOT directions where necessary,
and cancel the residual phase using Clifford gates alone.
-/

namespace SKEFTHawking.FKLW.MukhopadhyayCCZ.D8Block
open Matrix CliffordCCZSU8 TrappedIonSU4
open Complex (I)

private abbrev Integral := Matrix (Fin 8) (Fin 8) ℤ
private abbrev liftZ (A : Integral) := A.map (Int.castRingHom ℂ)

-- Literal labels use qubits 1, 2, 3 from most to least significant.
-- A z token packs two S gates, whose matrix is -i times Pauli Z.
private inductive Token
  | h1 | h2 | h3 | z1 | z2 | c12 | c13 | c23 | ccz

open Token

private def expand : Token → List CliffordCCZGate
  | h1 => [.clifford 0]
  | h2 => [.clifford 1]
  | h3 => [.clifford 2]
  | z1 => [.clifford 3, .clifford 3]
  | z2 => [.clifford 4, .clifford 4]
  | c12 => [.clifford 6]
  | c13 => [.clifford 7]
  | c23 => [.clifford 8]
  | ccz => [.ccz]

private def tensor (A B C : Matrix (Fin 2) (Fin 2) ℤ) : Integral :=
  Matrix.of fun i j ↦
    let x := bitIso8.symm i
    let y := bitIso8.symm j
    A x.1 y.1 * B x.2.1 y.2.1 * C x.2.2 y.2.2

private def H : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
private def Z : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

private def raw : Token → Integral
  | h1 => tensor H 1 1
  | h2 => tensor 1 H 1
  | h3 => tensor 1 1 H
  | z1 => tensor Z 1 1
  | z2 => tensor 1 Z 1
  | c12 => σ_cnot_12.permMatrix ℤ
  | c13 => σ_cnot_13.permMatrix ℤ
  | c23 => σ_cnot_23.permMatrix ℤ
  | ccz => diagonal (fun i ↦ if i = 7 then -1 else 1)

private noncomputable def scale : Token → ℂ
  | h1 | h2 | h3 => I / Real.sqrt 2
  | z1 | z2 => -I
  | _ => 1

private theorem lift_tensor (A B C : Matrix (Fin 2) (Fin 2) ℤ) :
    liftZ (tensor A B C) = kronSU8 (A.map (Int.castRingHom ℂ))
      (B.map (Int.castRingHom ℂ)) (C.map (Int.castRingHom ℂ)) := by
  ext i j
  obtain ⟨x, rfl⟩ := bitIso8.surjective i
  obtain ⟨y, rfl⟩ := bitIso8.surjective j
  rw [kronSU8_bitIso8_apply]
  simp [liftZ, tensor]

private theorem lift_H : GenericSU2.H_SU.val =
    (I / Real.sqrt 2 : ℂ) • H.map (Int.castRingHom ℂ) := by
  change GenericSU2.H_SU_mat = _
  unfold GenericSU2.H_SU_mat
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [H]

private theorem lift_Z : pauli4 3 = Z.map (Int.castRingHom ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Z, pauli4, SKEFTHawking.σ_z]

private theorem lift_perm (σ : Equiv.Perm (Fin 8)) :
    σ.permMatrix ℂ = liftZ (σ.permMatrix ℤ) := by
  ext i j
  simp [liftZ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite]

private theorem expand_correct (t : Token) :
    interp (expand t) = scale t • liftZ (raw t) := by
  cases t <;> simp only [expand, interp_cons, interp_nil, mul_one, scale, raw, one_smul]
  · change (qubit1Embed GenericSU2.H_SU).val = _
    rw [qubit1Embed_val, lift_H, kronSU8_smul_left, lift_tensor,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · change (qubit2Embed GenericSU2.H_SU).val = _
    rw [qubit2Embed_val, lift_H, kronSU8_smul_mid, lift_tensor,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · change (qubit3Embed GenericSU2.H_SU).val = _
    rw [qubit3Embed_val, lift_H, kronSU8_smul_right, lift_tensor,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · change (qubit1Embed S_SU).val * (qubit1Embed S_SU).val = _
    rw [qubit1Embed_val, ← kronSU8_mul, one_mul, S_val_sq, lift_Z,
      kronSU8_smul_left, lift_tensor, Matrix.map_one _ (map_zero _) (map_one _)]
  · change (qubit2Embed S_SU).val * (qubit2Embed S_SU).val = _
    rw [qubit2Embed_val, ← kronSU8_mul, one_mul, S_val_sq, lift_Z,
      kronSU8_smul_mid, lift_tensor, Matrix.map_one _ (map_zero _) (map_one _)]
  · exact lift_perm σ_cnot_12
  · exact lift_perm σ_cnot_13
  · exact lift_perm σ_cnot_23
  · change CliffordCCZ.CCZ_mat = _
    ext i j
    by_cases hij : i = j <;> by_cases hi : i = 7 <;>
      simp [CliffordCCZ.CCZ_mat, liftZ, Matrix.diagonal_apply, hij, hi]

-- Unroll the eight summands for the finite kernel reductions below.
private def dot (A B : Integral) : Integral := Matrix.of fun i j ↦
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
  A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j

private theorem dot_eq (A B : Integral) : dot A B = A * B := by
  ext i j
  simp only [dot, of_apply, Matrix.mul_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, add_assoc]
  rfl

private def product : List Token → Integral
  | [] => 1
  | t :: ts => dot (raw t) (product ts)

private theorem product_correct (ts : List Token) :
    interp (ts.flatMap expand) = (ts.map scale).prod • liftZ (product ts) := by
  induction ts with
  | nil => simp [product, liftZ]
  | cons t ts ih =>
    rw [List.flatMap_cons, interp_append, expand_correct, ih, List.map_cons,
      List.prod_cons, product, dot_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [liftZ, liftZ, liftZ, Matrix.map_mul]

-- Wire labels follow the replay (wire 0 is the least significant bit).
private def cx01 := [h3, h2, c23, h3, h2]
private def cx12 := [h2, h1, c12, h2, h1]
private def cx02 := [h3, h1, c13, h3, h1]

private def replay : List Token :=
  ([ccz, h2] ++ cx01 ++ [ccz, h1] ++ cx12 ++ [ccz, c12, h2] ++ cx02 ++
    [h3, ccz, h1] ++ cx01 ++ [ccz, c13] ++ cx01 ++ cx12).reverse

-- CNOT₁₂ Z₂ CNOT₁₂ = Z₁ Z₂. Five S² pairs thus contribute the scalar
-- (-i)⁵ with identity Pauli product, cancelling the phase of the replay.
private def correction := [z1, z1, z1, z2, c12, z2, c12]

-- Each of the six reversed CNOTs adds four H gates. The 29 factors of
-- √2 in the denominator leave the integer multiple 2¹³ of the numerator.
private theorem raw_check (i j : Fin 8) :
    product replay i j = 8192 * numerator i j := by
  revert j
  fin_cases i <;> decide +kernel

private theorem phase_check : product correction = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel

private theorem phase_scale : (correction.map scale).prod = -I := by
  simp [correction, scale, Complex.I_mul_I]

private theorem replay_scale :
    (replay.map scale).prod * 8192 = I * (Real.sqrt 8 : ℂ)⁻¹ := by
  have h : (replay.map scale).prod = (I / Real.sqrt 2 : ℂ) ^ 29 := by
    simp [replay, cx01, cx12, cx02, scale]
    ring
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ht : (Real.sqrt 8 : ℂ) = 2 * Real.sqrt 2 := by
    exact_mod_cast (show Real.sqrt 8 = 2 * Real.sqrt 2 by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)])
  rw [h, ht, div_pow, show 29 = 2 * 14 + 1 by decide, pow_succ I, pow_succ (Real.sqrt 2 : ℂ),
    pow_mul, pow_mul, Complex.I_sq, hs]
  ring

/-- The literal replay before correcting the SU(2) lifts of the Hadamards. -/
def replayWord := replay.flatMap expand

/-- The replay matrix has residual phase i. -/
theorem interp_replayWord : interp replayWord = I • benchmark := by
  have h : liftZ (product replay) = (8192 : ℂ) • liftZ numerator := by
    ext i j
    simp [liftZ, raw_check]
  rw [replayWord, product_correct, h, smul_smul, replay_scale, benchmark, smul_smul]

/-- Dropping the final Clifford phase correction fails exact matrix equality. -/
theorem replayWord_ne_benchmark : interp replayWord ≠ benchmark := by
  intro h
  rw [interp_replayWord] at h
  have k := congrArg (fun A ↦ A * benchmarkᴴ) h
  simp only [Matrix.smul_mul, benchmark_unitary] at k
  have q := congrArg (fun A : Matrix (Fin 8) (Fin 8) ℂ ↦ A 0 0) k
  simp at q
  simpa using congrArg Complex.im q

/-- An exact implementation, including the final Clifford phase correction. -/
def fiveCCZWord : List CliffordCCZGate := correction.flatMap expand ++ replayWord

/-- The literal word contains exactly five CCZ gates. -/
theorem fiveCCZWord_count : toffoliCount fiveCCZWord = 5 := by decide +kernel

/-- The full product equals the benchmark entrywise, including global phase. -/
theorem interp_fiveCCZWord : interp fiveCCZWord = benchmark := by
  rw [fiveCCZWord, interp_append, product_correct, phase_scale, phase_check, interp_replayWord]
  simp [liftZ, smul_smul, Complex.I_mul_I]

theorem benchmark_exact : IsExactlyCliffordCCZ benchmark :=
  ⟨fiveCCZWord, interp_fiveCCZWord⟩

theorem cost_upper_bound : toffoliCost benchmark ≤ 5 :=
  Nat.sInf_le (s := {n | ∃ gs, interp gs = benchmark ∧ toffoliCount gs = n})
    ⟨fiveCCZWord, interp_fiveCCZWord, fiveCCZWord_count⟩

/-- Unconditional bounds for exact, ancilla-free synthesis in the literal alphabet. -/
theorem benchmark_cost_bounds : 3 ≤ toffoliCost benchmark ∧ toffoliCost benchmark ≤ 5 :=
  ⟨cost_lower_bound benchmark_exact, cost_upper_bound⟩

end SKEFTHawking.FKLW.MukhopadhyayCCZ.D8Block
