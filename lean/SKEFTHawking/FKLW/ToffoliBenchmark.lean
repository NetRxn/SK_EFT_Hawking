import SKEFTHawking.FKLW.ToffoliMinor
import SKEFTHawking.FKLW.CCZGram

/-!
# The marked transfer block in the D8 three-qubit benchmark

The row and column labels use the Hermitian Pauli basis. Unit lower triangular
elimination preserves the determinant. The integral matrices are checked by
multiplication, without trusting a determinant algorithm.
-/

namespace SKEFTHawking.FKLW.MukhopadhyayCCZ.D8Block
open Matrix

/-- Four times the marked channel block in the D8 transfer replay. -/
def target : Matrix (Fin 22) (Fin 22) ℤ := Matrix.of ![
  ![1, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, -1, 0, -1, 1, 0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, -1, 1],
  ![0, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, -2, 0, 0, 1, 0, 1],
  ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0],
  ![0, 0, 0, 0, 1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  ![0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1, 1, 0]]

private def lower : Matrix (Fin 22) (Fin 22) ℤ := Matrix.of ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 1, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, -1, -2, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, -1, -2, 0, -2, 0, 4, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 3, 0, -2, 0, 1, -1, 0, 1, -2, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 2, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 1, 0, 1, 0, 0, 1, 1, 0],
  ![0, 0, 0, -1, 0, 1, 0, 1, 0, 0, 2, 0, 0, 0, -1, 0, -1, 0, 0, 1, -1, 1]]

private def upper : Matrix (Fin 22) (Fin 22) ℤ := Matrix.of ![
  ![1, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  ![0, -1, 2, 0, 0, 0, -2, 0, -1, 1, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, 1, 0, -4, 0, -1, 1, 0, -1, -4, 0, 0, 0, 0, 4, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 1],
  ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, -2, 0, 0, 1, 0, 1, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, -1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -4, -4, 0, 0, 4, 0, 0, 4, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, -4, 0, 0, 4, 0, 0, 8, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 4, -2, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -6, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]

private def dot (i j : Fin 22) : ℤ :=
  lower i 0 * target 0 j +
  lower i 1 * target 1 j +
  lower i 2 * target 2 j +
  lower i 3 * target 3 j +
  lower i 4 * target 4 j +
  lower i 5 * target 5 j +
  lower i 6 * target 6 j +
  lower i 7 * target 7 j +
  lower i 8 * target 8 j +
  lower i 9 * target 9 j +
  lower i 10 * target 10 j +
  lower i 11 * target 11 j +
  lower i 12 * target 12 j +
  lower i 13 * target 13 j +
  lower i 14 * target 14 j +
  lower i 15 * target 15 j +
  lower i 16 * target 16 j +
  lower i 17 * target 17 j +
  lower i 18 * target 18 j +
  lower i 19 * target 19 j +
  lower i 20 * target 20 j +
  lower i 21 * target 21 j

private theorem product_eq : lower * target = upper := by
  ext i j
  have h (i : Fin 22) : ∀ j, dot i j = upper i j := by
    fin_cases i <;> decide +kernel
  rw [Matrix.mul_apply]
  rw [← h i j]
  simp only [dot, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, add_assoc]
  rfl

private theorem lower_det : lower.det = 1 := by
  have h : ∀ i j : Fin 22, ¬ (i < j) ∨ lower i j = 0 := by
    intro i
    fin_cases i <;> decide +kernel
  have hd : ∀ i : Fin 22, lower i i = 1 := by decide +kernel
  rw [Matrix.det_of_isLowerTriangular lower (fun i j hij ↦ (h i j).resolve_left (not_not.mpr hij))]
  simp [hd]

/-- This block misses the divisibility required for two CCZs. -/
theorem target_det : target.det = -16384 := by
  have h : ∀ i j : Fin 22, ¬ (j < i) ∨ upper i j = 0 := by
    intro i
    fin_cases i <;> decide +kernel
  have he := congrArg Matrix.det product_eq
  rw [Matrix.det_mul, lower_det, one_mul] at he
  rw [he, Matrix.det_of_isUpperTriangular (M := upper)
    (fun i j hij ↦ (h i j).resolve_left (not_not.mpr hij))]
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  decide +kernel

end SKEFTHawking.FKLW.MukhopadhyayCCZ.D8Block

namespace SKEFTHawking.FKLW.MukhopadhyayCCZ.D8Block
open Matrix CliffordCCZSU8 TrappedIonSU4
open scoped ComplexConjugate
noncomputable section

private abbrev P3 := Fin 4 × Fin 4 × Fin 4

/-- Benchmark numerator in computational order. Divide by √8. -/
def numerator : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
  ![2, 1, 0, -1, 0, 1, 0, -1],
  ![2, -1, 0, 1, 0, -1, 0, 1],
  ![0, -1, 0, -1, 0, -1, -2, -1],
  ![0, -1, 0, -1, 0, -1, 2, -1],
  ![0, 1, 0, 1, 2, -1, 0, -1],
  ![0, -1, 2, 1, 0, 1, 0, -1],
  ![0, -1, 0, -1, 2, 1, 0, 1],
  ![0, 1, 2, -1, 0, -1, 0, 1]]

/-- The exact matrix target, ignoring global phase. -/
def benchmark : Matrix (Fin 8) (Fin 8) ℂ :=
  ((Real.sqrt 8 : ℂ)⁻¹) • numerator.map (Int.castRingHom ℂ)

/-- Marked Hermitian Pauli rows, with the first qubit most significant. -/
def rows : Fin 22 → P3 := ![
  (0, 0, 3), (0, 3, 0), (0, 0, 1), (0, 0, 2), (0, 3, 1),
  (0, 3, 2), (1, 0, 0), (2, 0, 0), (0, 3, 3), (3, 0, 0),
  (3, 0, 2), (0, 1, 0), (0, 1, 3), (0, 2, 0), (0, 2, 3),
  (0, 1, 1), (0, 1, 2), (1, 0, 3), (1, 3, 0), (2, 0, 3),
  (2, 3, 0), (2, 3, 3)]

/-- Marked Hermitian Pauli columns. -/
def cols : Fin 22 → P3 := ![
  (0, 3, 0), (0, 0, 1), (3, 0, 0), (0, 3, 2), (3, 3, 0),
  (0, 0, 2), (0, 1, 0), (0, 2, 0), (0, 3, 1), (3, 0, 1),
  (3, 2, 0), (0, 1, 1), (1, 1, 0), (0, 1, 2), (3, 3, 2),
  (3, 1, 0), (1, 2, 0), (0, 1, 3), (1, 0, 0), (0, 2, 3),
  (2, 0, 0), (0, 2, 1)]

private abbrev Gaussian := ℤ × ℤ
private def val (v : Gaussian) : ℂ := v.1 + v.2 * Complex.I
private def times (x y : Gaussian) : Gaussian :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private theorem val_times (x y : Gaussian) : val (times x y) = val x * val y := by
  simp only [val, times]
  push_cast
  linear_combination (-(x.2 : ℂ) * y.2) * Complex.I_sq

private def flip (r : Fin 4) (x : Fin 2) : Fin 2 :=
  if r = 1 ∨ r = 2 then 1 - x else x

private def entry (r : Fin 4) (x : Fin 2) : Gaussian :=
  match r with
  | 0 | 1 => (1, 0)
  | 2 => (0, if x = 0 then -1 else 1)
  | 3 => (if x = 0 then 1 else -1, 0)

private theorem pauli_row (r : Fin 4) (x y : Fin 2) :
    pauli4 r x y = if flip r x = y then val (entry r x) else 0 := by
  fin_cases r <;> fin_cases x <;> fin_cases y <;>
    norm_num [pauli4, SKEFTHawking.σ_x, SKEFTHawking.σ_y, SKEFTHawking.σ_z,
      flip, entry, val, Matrix.one_apply]

private def perm (r : P3) (x : Fin 8) : Fin 8 :=
  let (a,b,c) := bitIso8.symm x
  bitIso8 (flip r.1 a, flip r.2.1 b, flip r.2.2 c)

private def weight (r : P3) (x : Fin 8) : Gaussian :=
  let (a,b,c) := bitIso8.symm x
  times (times (entry r.1 a) (entry r.2.1 b)) (entry r.2.2 c)

private theorem kron_row (r : P3) (x y : Fin 8) :
    kronK8 r x y = if perm r x = y then val (weight r x) else 0 := by
  obtain ⟨⟨a,b,c⟩, rfl⟩ := bitIso8.surjective x
  obtain ⟨⟨d,e,f⟩, rfl⟩ := bitIso8.surjective y
  rw [kronK8_bitIso8_apply]
  simp only [pauli_row, perm, weight, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, val_times, ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and]
  simp only [and_comm, and_assoc]

private theorem row_action (r : P3) (M : Matrix (Fin 8) (Fin 8) ℂ) (x y : Fin 8) :
    (kronK8 r * M) x y = val (weight r x) * M (perm r x) y := by
  simp [Matrix.mul_apply, kron_row, ite_mul]

private def term (r s : P3) (x y : Fin 8) : Gaussian :=
  let z := times (weight r x) (weight s y)
  let a := numerator (perm r x) y * numerator x (perm s y)
  (z.1 * a, z.2 * a)

private theorem term_value (r s : P3) (x y : Fin 8) :
    val (term r s x y) =
      val (weight r x) * numerator (perm r x) y *
        (val (weight s y) * numerator x (perm s y)) := by
  rw [show val (term r s x y) = val (times (weight r x) (weight s y)) *
        ((numerator (perm r x) y : ℂ) * numerator x (perm s y)) by
      simp only [term, val]; push_cast; ring, val_times]
  ring

private theorem trace_sum (r s : P3) :
    4 * channelRep benchmark r s =
      (∑ x, ∑ y, val (term r s x y)) / 16 := by
  have h : (Real.sqrt 8 : ℂ)^2 = 8 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  let A := numerator.map (Int.castRingHom ℂ)
  have htr : (kronK8 r * (A * kronK8 s * Aᴴ)).trace = ∑ x, ∑ y, val (term r s x y) := by
    rw [Matrix.mul_assoc A, Matrix.trace]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.diag_apply, row_action, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [row_action, Matrix.conjTranspose_apply, term_value]
    simp only [A, Matrix.map_apply, Int.coe_castRingHom, star_intCast]
    ring
  rw [channelRep_eq_trace, benchmark, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, htr]
  rw [smul_eq_mul, smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_assoc ((Real.sqrt 8 : ℂ)⁻¹), ← pow_two, inv_pow, h]
  ring

private def sum8 (f : Fin 8 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

private theorem sum8_cast (f : Fin 8 → ℤ) :
    (sum8 f : ℂ) = ∑ x, (f x : ℂ) := by
  simp only [sum8, Int.cast_add, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, add_assoc]
  rfl


private theorem numerator_mul :
    numerator * numeratorᵀ = (8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  ext i j
  have dot (i j : Fin 8) :
      sum8 (fun k ↦ numerator i k * numerator j k) = if i = j then 8 else 0 := by
    revert j
    fin_cases i <;> decide +kernel
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ← dot]
  simp only [Matrix.transpose_apply, sum8, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, add_assoc]
  rfl

/-- Orthogonality of the explicit target after the prescribed normalization. -/
theorem benchmark_unitary : benchmark * benchmarkᴴ = 1 := by
  have h : (Real.sqrt 8 : ℂ)^2 = 8 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  have ha : (numerator.map (Int.castRingHom ℂ))ᴴ = numeratorᵀ.map (Int.castRingHom ℂ) := by
    ext i j
    simp
  have hb : ((8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)).map (Int.castRingHom ℂ) =
      (8 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Matrix.one_apply, Matrix.one_apply]
    split <;> norm_num
  rw [benchmark, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    star_inv₀, Complex.star_def, Complex.conj_ofReal, smul_smul, ← pow_two, inv_pow, h,
    ha, ← Matrix.map_mul, numerator_mul, hb, inv_smul_smul₀ (by norm_num : (8 : ℂ) ≠ 0)]

private def component (g : Gaussian → ℤ) (i j : Fin 22) : ℤ :=
  sum8 fun x ↦ sum8 fun y ↦ g (term (rows i) (cols j) x y)

private def Correct (i j : Fin 22) : Prop :=
  component Prod.fst i j = 16 * target i j ∧ component Prod.snd i j = 0

-- Each row has a separate kernel reduction so no resource override is needed.
private theorem row0 (j : Fin 22) : Correct 0 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row1 (j : Fin 22) : Correct 1 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row2 (j : Fin 22) : Correct 2 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row3 (j : Fin 22) : Correct 3 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row4 (j : Fin 22) : Correct 4 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row5 (j : Fin 22) : Correct 5 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row6 (j : Fin 22) : Correct 6 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row7 (j : Fin 22) : Correct 7 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row8 (j : Fin 22) : Correct 8 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row9 (j : Fin 22) : Correct 9 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row10 (j : Fin 22) : Correct 10 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row11 (j : Fin 22) : Correct 11 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row12 (j : Fin 22) : Correct 12 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row13 (j : Fin 22) : Correct 13 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row14 (j : Fin 22) : Correct 14 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row15 (j : Fin 22) : Correct 15 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row16 (j : Fin 22) : Correct 16 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row17 (j : Fin 22) : Correct 17 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row18 (j : Fin 22) : Correct 18 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row19 (j : Fin 22) : Correct 19 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row20 (j : Fin 22) : Correct 20 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem row21 (j : Fin 22) : Correct 21 j := by
  unfold Correct
  revert j
  decide +kernel

private theorem data_check (i j : Fin 22) : Correct i j := by
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j
  · exact row6 j
  · exact row7 j
  · exact row8 j
  · exact row9 j
  · exact row10 j
  · exact row11 j
  · exact row12 j
  · exact row13 j
  · exact row14 j
  · exact row15 j
  · exact row16 j
  · exact row17 j
  · exact row18 j
  · exact row19 j
  · exact row20 j
  · exact row21 j

/-- The marked integral matrix is computed from the normalized matrix target. -/
theorem marked :
    target.map (Int.castRingHom ℂ) = (4 : ℂ) • ((channelRep benchmark).submatrix rows cols) := by
  ext i j
  change (target i j : ℂ) = 4 * channelRep benchmark (rows i) (cols j)
  rw [trace_sum]
  obtain ⟨hr, hi⟩ := data_check i j
  have hs : (∑ x, ∑ y, val (term (rows i) (cols j) x y)) =
      (component Prod.fst i j : ℂ) + (component Prod.snd i j : ℂ) * Complex.I := by
    simp only [val, component, sum8_cast, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hs, hr, hi]
  push_cast
  ring

/-- There is no exact three-qubit ancilla-free Clifford+CCZ implementation
of this channel with two or fewer CCZ gates. Global phase is immaterial. -/
theorem benchmark_lower_bound (gs : List CliffordCCZGate)
    (h : channelRep (interp gs) = channelRep benchmark) : 3 ≤ toffoliCount gs := by
  obtain ⟨V, hV⟩ := channelRep_CCZ_gram
  apply ToffoliMinor.three_le_toffoliCount benchmark (-V) Vᵀ 1 target rows cols hV marked _ gs h
  rw [target_det]
  decide

/-- The same obstruction holds for the minimum over exact matrix implementations
whenever the target belongs to the exact gate set. -/
theorem cost_lower_bound (h : IsExactlyCliffordCCZ benchmark) : 3 ≤ toffoliCost benchmark := by
  obtain ⟨V, hV⟩ := channelRep_CCZ_gram
  apply ToffoliMinor.three_le_toffoliCost benchmark h (-V) Vᵀ 1 target rows cols hV marked
  rw [target_det]
  decide

end
end SKEFTHawking.FKLW.MukhopadhyayCCZ.D8Block
