import SKEFTHawking.FiniteQubitPauliProcess

/-! Measuring twice without the reversal. When an instrument is applied twice to a state,
the table of its pairs of outcomes need not be symmetric, so it need not be a positive
semidefinite kernel. For an instrument whose branches are multiples `c` of the compression
by projections of rank one, the entry at `(a, b)` is `c ^ 2` times the weight of the first
projection in the state times the overlap of the two, so for `c ≠ 0` the table is symmetric
exactly when any two outcomes with a nonzero overlap have the same weight in the state.

The table of such an instrument is symmetric when the instrument leaves the state unchanged.
The six Pauli projections do not leave the qubit state with weights `16/25` and `9/25`
unchanged, and their table there is not symmetric. For other instruments leaving the state
unchanged is not enough: the instrument that reads one of three basis states and moves it to
the next leaves the uniform state unchanged, and its table is not symmetric. -/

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

/-- When the `P a` are positive semidefinite as well and the instrument leaves a positive
semidefinite `ρ` unchanged, the table is symmetric. -/
theorem repeatTable_symm_of_stationary
    (hI : ∀ a X, I.branch a X = c • (P a * X * P a))
    (hP : ∀ a X, P a * X * P a = (P a * X).trace • P a) (hid : ∀ a, P a * P a = P a)
    (hpsd : ∀ a, (P a).PosSemidef) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hs : ∑ a, I.branch a ρ = ρ) : (repeatTable I ρ)ᵀ = repeatTable I ρ := by
  let w a := (P a * ρ).trace
  let M a b := c * (P a * P b).trace
  have hMs a b : M a b = M b a := by simp only [M]; rw [Matrix.trace_mul_comm]
  have hM0 a b : 0 ≤ M a b := by
    have := (I.branch_posSemidef a (hpsd b)).trace_nonneg
    rwa [hI, Matrix.trace_smul, Matrix.trace_mul_cycle, hid, smul_eq_mul] at this
  have hw0 a : 0 ≤ w a := trace_mul_nonneg (hpsd a) hρ
  have ht a : ∑ b, M a b = (P a).trace := by
    rw [← I.sum_trace (P a)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hMs, hI, Matrix.trace_smul, Matrix.trace_mul_cycle, hid, smul_eq_mul]
  have htw a : (P a).trace * w a = w a := by
    have h := hP a 1
    rw [Matrix.mul_one, hid] at h
    simp only [w]
    conv_rhs => rw [h, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hst b : ∑ a, M a b * w a = w b := by
    simp only [w]
    conv_rhs => rw [← hs, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hI, hP, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_comm (P b)]
    simp only [M, smul_eq_mul]; ring
  have key : ∑ a, ∑ b, M a b * (w a - w b) ^ 2 = 0 := by
    have e1 : ∑ a, ∑ b, M a b * w a ^ 2 = ∑ a, w a ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, ht, sq, ← mul_assoc, htw]
    have e2 : ∑ a, ∑ b, M a b * w b ^ 2 = ∑ a, w a ^ 2 := by
      rw [Finset.sum_comm, ← e1]; simp only [hMs]
    have e3 : ∑ a, ∑ b, M a b * w a * w b = ∑ a, w a ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul, hst, sq]
    have : ∀ a b, M a b * (w a - w b) ^ 2 =
        M a b * w a ^ 2 - 2 * (M a b * w a * w b) + M a b * w b ^ 2 := fun a b => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e1, e2, e3]; ring
  have hreal a b : 0 ≤ (w a - w b) ^ 2 := by
    have h1 := (Complex.le_def.mp (hw0 a)).2
    have h2 := (Complex.le_def.mp (hw0 b)).2
    have : w a - w b = (((w a).re - (w b).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp_all [← h1, ← h2]
    rw [this, ← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr (sq_nonneg _)
  have hz a b : M a b * (w a - w b) ^ 2 = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (hM0 a b) (hreal a b)).mp key a (Finset.mem_univ a)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (hM0 a b) (hreal a b)).mp h1 b (Finset.mem_univ b)
  ext a b
  rw [Matrix.transpose_apply, repeatTable_apply hI hP hid, repeatTable_apply hI hP hid,
    Matrix.trace_mul_comm (P b) (P a)]
  rcases mul_eq_zero.mp (hz a b) with h | h
  · have h' : c * (P a * P b).trace = 0 := h
    linear_combination (c * (P b * ρ).trace - c * (P a * ρ).trace) * h'
  · have h' : (P a * ρ).trace = (P b * ρ).trace :=
      sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
    rw [h']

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

/-- The projective instrument of the six Pauli effects does not leave the qubit state
unchanged. -/
theorem pauliProjective_not_stationary :
    ∑ a, pauliProjective.branch a qubitRoot.rho ≠ qubitRoot.rho := by
  intro h
  have e := congrFun (congrFun h 0) 0
  simp only [pauliProjective_branch, qubitRoot_rho] at e
  norm_num [Fin.sum_univ_succ, pauliProjector, pauliX, pauliY, pauliZ, Matrix.mul_apply,
    Complex.ext_iff] at e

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

/-- The instrument that reads one of three basis states and moves it to the next. -/
def cyclicInstrument : FiniteInstrument (Fin 3) 3 where
  count := 1
  operators a _ := Matrix.single (a + 1) a 1
  normalized := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

/-- A branch of the cyclic instrument moves the weight of its basis state to the next. -/
theorem cyclicInstrument_branch (a : Fin 3) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    cyclicInstrument.branch a X = Matrix.single (a + 1) (a + 1) (X a a) := by
  change krausMap (fun _ : Fin 1 => Matrix.single (a + 1) a (1 : ℂ)) X = _
  rw [krausMap_singleton]
  simp [Matrix.conjTranspose_single]

/-- The cyclic instrument leaves the uniform state unchanged. -/
theorem cyclicInstrument_stationary :
    ∑ a, cyclicInstrument.branch a ((1/3 : ℂ) • 1) = (1/3 : ℂ) • 1 := by
  simp only [cyclicInstrument_branch]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply, Fin.sum_univ_succ]

/-- The table of the cyclic instrument at the uniform state is not Hermitian, although the
instrument leaves that state unchanged. -/
theorem repeatTable_cyclic_not_isHermitian :
    ¬ (repeatTable cyclicInstrument ((1/3 : ℂ) • 1)).IsHermitian := by
  intro h
  have e := h.apply 0 1
  simp [repeatTable, cyclicInstrument_branch, Matrix.single_apply] at e

end SKEFTHawking.FiniteProjectiveRepeat
