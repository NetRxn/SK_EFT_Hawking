import SKEFTHawking.FiniteQubitPauliProcess

/-! Measuring twice without the reversal. When an instrument is applied twice to a state,
the table of its pairs of outcomes need not be symmetric, so it need not be a positive
semidefinite kernel. For an instrument whose branches are multiples `c` of the compression
by projections of rank one, the entry at `(a, b)` is `c ^ 2` times the weight of the first
projection in the state times the overlap of the two, so for `c ≠ 0` the table is symmetric
exactly when any two outcomes with a nonzero overlap have the same weight in the state. The
six Pauli projections in the qubit state with weights `16/25` and `9/25` violate this. The
reversed instrument of the reflected process is what makes its kernel symmetric. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteProjectiveRepeat
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess
open FiniteQubitPauliHistory FiniteKMSGeometry

variable {n : Type*} [Fintype n]

/-- Compression by the matrix of a vector `v` is its pairing with the matrix `v v*` times
`v v*`. -/
theorem vecMulVec_mul_mul_vecMulVec (v : n → ℂ) (X : Matrix n n ℂ) :
    vecMulVec v (star v) * X * vecMulVec v (star v) =
      (vecMulVec v (star v) * X).trace • vecMulVec v (star v) := by
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    Matrix.vecMulVec_smul, dotProduct_comm v]

variable [DecidableEq n] {o : ℕ}

/-- The table of pairs of outcomes of an instrument applied twice to a matrix. The row is
the first outcome. -/
def repeatTable (I : FiniteInstrument n o) (ρ : Matrix n n ℂ) : Matrix (Fin o) (Fin o) ℂ :=
  Matrix.of fun a b => (I.branch b (I.branch a ρ)).trace

variable {I : FiniteInstrument n o} {P : Fin o → Matrix n n ℂ} {c : ℂ}

/-- For branches that are `c` times the compression by `P a`, with `P a` idempotent and
`P a X P a = tr (P a X) P a`, an entry of the table is `c ^ 2` times the weight of the first
outcome in the state times the overlap of the two. -/
theorem repeatTable_apply (hI : ∀ a X, I.branch a X = c • (P a * X * P a))
    (hP : ∀ a X, P a * X * P a = (P a * X).trace • P a) (hid : ∀ a, P a * P a = P a)
    (ρ : Matrix n n ℂ) (a b : Fin o) :
    repeatTable I ρ a b = c ^ 2 * (P a * ρ).trace * (P a * P b).trace := by
  change (I.branch b (I.branch a ρ)).trace = _
  rw [hI, hI, hP a ρ, Matrix.trace_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_cycle, hid,
    Matrix.trace_mul_comm (P b)]
  simp only [smul_eq_mul]
  ring

/-- Under the same conditions and for `c ≠ 0` the table is symmetric exactly when outcomes
with a nonzero overlap have the same weight in the state. -/
theorem repeatTable_symm_iff (hI : ∀ a X, I.branch a X = c • (P a * X * P a))
    (hP : ∀ a X, P a * X * P a = (P a * X).trace • P a) (hid : ∀ a, P a * P a = P a)
    (hc : c ≠ 0) (ρ : Matrix n n ℂ) :
    (repeatTable I ρ)ᵀ = repeatTable I ρ ↔
      ∀ a b, (P a * P b).trace ≠ 0 → (P a * ρ).trace = (P b * ρ).trace := by
  constructor
  · intro h a b hab
    have e := congrFun (congrFun h b) a
    rw [Matrix.transpose_apply, repeatTable_apply hI hP hid, repeatTable_apply hI hP hid,
      Matrix.trace_mul_comm (P b) (P a)] at e
    exact mul_left_cancel₀ (pow_ne_zero 2 hc) (mul_right_cancel₀ hab e)
  · intro h
    ext a b
    rw [Matrix.transpose_apply, repeatTable_apply hI hP hid, repeatTable_apply hI hP hid,
      Matrix.trace_mul_comm (P b) (P a)]
    by_cases hab : (P a * P b).trace = 0
    · rw [hab, mul_zero, mul_zero]
    · rw [h a b hab]

/-- The projective instrument of the six Pauli effects: an axis at random with equal
probabilities, then the projection onto the observed sign. -/
def pauliProjective : FiniteInstrument (Fin 2) 6 where
  count := 1
  operators a _ := ((Real.sqrt (1/3) : ℝ) : ℂ) • pauliProjector a
  normalized := by
    rw [← sum_pauliEffect]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_one, Matrix.conjTranspose_smul, pauliProjector_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliProjector_idem, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), pauliEffect]
    norm_num

/-- A branch of the projective instrument is one third of the compression by the
projection. -/
theorem pauliProjective_branch (a : Fin 6) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliProjective.branch a X = (1/3 : ℂ) • (pauliProjector a * X * pauliProjector a) := by
  change krausMap (fun _ : Fin 1 => ((Real.sqrt (1/3) : ℝ) : ℂ) • pauliProjector a) X = _
  rw [krausMap_singleton, Matrix.conjTranspose_smul, pauliProjector_conjTranspose,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- A Pauli projection compresses a matrix to a multiple of itself. -/
theorem pauliProjector_compression (a : Fin 6) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliProjector a * X * pauliProjector a =
      (pauliProjector a * X).trace • pauliProjector a := by
  have h : ∃ v : Fin 2 → ℂ, ∃ r : ℂ, pauliProjector a = r • vecMulVec v (star v) := by
    refine ⟨![![1, 1], ![1, -1], ![1, Complex.I], ![1, -Complex.I], ![1, 0], ![0, 1]] a,
      ![1/2, 1/2, 1/2, 1/2, 1, 1] a, ?_⟩
    ext i j
    rw [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply]
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      norm_num [pauliProjector, pauliX, pauliY, pauliZ]
  obtain ⟨v, r, hv⟩ := h
  rw [hv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_mul_vecMulVec,
    Matrix.trace_smul]
  simp only [smul_smul, smul_eq_mul]
  congr 1
  ring

/-- Measuring the six Pauli effects twice with the projective instrument in the qubit state
gives a table that is not Hermitian. -/
theorem repeatTable_pauliProjective_not_isHermitian :
    ¬ (repeatTable pauliProjective qubitRoot.rho).IsHermitian := by
  intro h
  have e := h.apply 0 4
  rw [repeatTable_apply pauliProjective_branch pauliProjector_compression pauliProjector_idem,
    repeatTable_apply pauliProjective_branch pauliProjector_compression pauliProjector_idem,
    qubitRoot_rho] at e
  norm_num [pauliProjector, pauliX, pauliZ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] at e

/-- That table is not positive semidefinite. -/
theorem repeatTable_pauliProjective_not_posSemidef :
    ¬ (repeatTable pauliProjective qubitRoot.rho).PosSemidef :=
  fun h => repeatTable_pauliProjective_not_isHermitian h.isHermitian

end SKEFTHawking.FiniteProjectiveRepeat
