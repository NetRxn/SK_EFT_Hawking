import SKEFTHawking.FiniteReflectedSchedule
import SKEFTHawking.FiniteQubitPauliHistory

/-! The qubit Pauli history space as the space of an actual process. Each of the six Pauli
branches at the qubit state with weights `16/25` and `9/25` has one Kraus operator: the
square root of the state times the projector of the outcome, divided by three times the
square root of the weight of the outcome's effect. Together they form an instrument whose
branches are the measure-and-prepare state maps. With slices of reset and dephasing as gaps
this is a realization, so the chronological weights of the reflected process are positive
semidefinite for every central slice; with a central slice of the same rates as a slice and
twice its duration they are the form kernel of the Pauli history effects under the
Heisenberg action of that slice, and the space reconstructed from those weights has
dimension four. At depth one the weight of the outcome `Z+` on both halves is
`(256 + 144 α) / 5625`, where `α` is the scalar of the centered retained sector for the central slice; it
is at most `16/225` and lies strictly above the product `(16/75)^2` of the two outcome
probabilities. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteQubitPauliHistory
open FinitePositiveKernel FiniteKMSGeometry FiniteDephasingSchedule FiniteHistoryEffects
open FiniteReflectedProcess
open QuantumNetwork QuantumNetwork.FiniteInterventionProcess

/-- The weights of the six Pauli effects in the state, as real numbers. -/
def pauliWeight : Fin 6 → ℝ := ![1/6, 1/6, 1/6, 1/6, 16/75, 3/25]

/-- The six weights are positive. -/
theorem pauliWeight_pos (k : Fin 6) : 0 < pauliWeight k := by
  fin_cases k <;> norm_num [pauliWeight]

/-- The weight of each effect in the state is the real weight of its outcome. -/
theorem pauliEffect_weight_real (k : Fin 6) :
    (qubitRoot.rho * pauliEffect k).trace = (pauliWeight k : ℂ) := by
  rw [pauliEffect_weight]
  fin_cases k <;> norm_num [pauliWeight]

/-- The six projectors are self-adjoint. -/
theorem pauliProjector_conjTranspose (k : Fin 6) :
    (pauliProjector k)ᴴ = pauliProjector k := by
  have hP : pauliProjector k = (3 : ℂ) • pauliEffect k := by
    rw [pauliEffect, smul_smul]
    norm_num
  rw [hP, conjTranspose_smul, pauliEffect_conjTranspose]
  simp

/-- The Kraus operator of an outcome: the square root of the state times the projector of
the outcome, divided by three times the square root of the weight of the outcome's
effect. -/
def pauliKraus (k : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((3 * Real.sqrt (pauliWeight k))⁻¹ : ℝ) : ℂ) • (qubitRoot.R * pauliProjector k)

/-- In the Heisenberg picture the Kraus operator of an outcome acts as its branch. -/
theorem pauliKraus_heisenberg (k : Fin 6) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliKraus k)ᴴ * A * pauliKraus k = pauliBranch k A := by
  have hc : (((3 * Real.sqrt (pauliWeight k))⁻¹ : ℝ) : ℂ) *
      (((3 * Real.sqrt (pauliWeight k))⁻¹ : ℝ) : ℂ) =
      (9 * (qubitRoot.rho * pauliEffect k).trace)⁻¹ := by
    rw [pauliEffect_weight_real, ← Complex.ofReal_mul, ← mul_inv]
    have h : 3 * Real.sqrt (pauliWeight k) * (3 * Real.sqrt (pauliWeight k)) =
        9 * pauliWeight k := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (pauliWeight_pos k).le]
      norm_num
    rw [h]
    push_cast
    rfl
  rw [pauliBranch_eq_sandwich, pauliKraus, conjTranspose_smul, conjTranspose_mul,
    qubitRoot.R_adjoint, pauliProjector_conjTranspose, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← hc]
  simp [Matrix.mul_assoc]

/-- The six Kraus operators are nonzero. -/
theorem pauliKraus_ne_zero (k : Fin 6) : pauliKraus k ≠ 0 := by
  intro h
  have h1 := pauliKraus_heisenberg k 1
  rw [h, Matrix.mul_zero, pauliBranch_one] at h1
  have h2 := pauliEffect_weight_ne_zero k
  rw [← h1, Matrix.mul_zero, Matrix.trace_zero] at h2
  exact h2 rfl

/-- The instrument of the six Pauli branches, one Kraus operator per outcome. -/
def pauliInstrument : FiniteInstrument (Fin 2) 6 where
  count := 1
  operators a _ := pauliKraus a
  normalized := by
    rw [← sum_pauliBranch_one]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_one, ← pauliKraus_heisenberg, Matrix.mul_one]

/-- The branches of the instrument are the measure-and-prepare state maps. -/
theorem pauliInstrument_branch (a : Fin 6) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliInstrument.branch a X = measurePrepareState qubitRoot pauliEffect a X := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun A => ?_
  rw [(measurePrepare_pair qubitRoot pauliEffect a (pauliEffect_conjTranspose a)).dual]
  change (A * krausMap (fun _ : Fin 1 => pauliKraus a) X).trace = (pauliBranch a A * X).trace
  rw [krausMap_singleton, ← pauliKraus_heisenberg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- A signature that separates the two basis states. -/
def qubitSignature : Fin 1 → Fin 2 → ℝ := fun _ i => (i : ℕ)

/-- The signature has a nonzero rate between the two basis states. -/
theorem qubitSignature_separates (i j : Fin 2)
    (h : DiagonalLindblad.rate qubitSignature i j = 0) : i = j := by
  fin_cases i <;> fin_cases j <;> simp [DiagonalLindblad.rate, qubitSignature] at h ⊢

/-- The block dephasing map of the separating signature is the qubit dephasing map. -/
theorem qubitBlockDephasing_eq :
    (diagonalBlockDephasing qubitSignature ![16/25, 9/25]
      (by intro i; fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num) :
        Dephasing qubitRoot) = qubitDephasing :=
  Dephasing.ext_D (LinearMap.ext fun X =>
    (blockDephasing_D _ _ _ X).trans
      (blockExpectation_eq_diagonalPart _ qubitSignature_separates X))

/-- The Pauli process: the six Pauli branches with slices of reset and dephasing as
gaps. -/
def pauliProcess : Realization qubitRoot 6 Slice :=
  sliceRealization qubitSignature ![16/25, 9/25] _ _ pauliInstrument
    (measurePrepareState qubitRoot pauliEffect) pauliBranch
    (fun k => measurePrepare_pair qubitRoot pauliEffect k (pauliEffect_conjTranspose k))
    pauliInstrument_branch

/-- The Heisenberg branches of the Pauli process are the Pauli branches. -/
theorem pauliProcess_branch (k : Fin 6) : pauliProcess.branch k = pauliBranch k := rfl

/-- The Heisenberg gap of a slice in the Pauli process is its schedule action for the
qubit dephasing map. -/
theorem pauliProcess_gap (h : Slice) :
    pauliProcess.gap h = observable qubitDephasing [h] := by
  rw [← qubitBlockDephasing_eq]
  rfl

/-- For every central slice the chronological weights of the reflected Pauli process are
positive semidefinite. -/
theorem pauliProcess_kernel_posSemidef (c : Slice) (rs : List Slice) :
    (pauliProcess.kernel c rs).PosSemidef :=
  sliceRealization_kernel_posSemidef _ _ _ _ _ _ _ _ _ c rs

/-- With a central slice of the same rates as a slice and twice its duration, the
chronological weights of the reflected Pauli process are the form kernel of its history
effects under the Heisenberg action of that slice. -/
theorem pauliProcess_kernel_twice (h : Slice) (rs : List Slice) :
    pauliProcess.kernel h.twice rs =
      qubitRoot.formKernel fun u => observable qubitDephasing [h] (pauliProcess.effect rs u) := by
  rw [← qubitBlockDephasing_eq]
  exact sliceRealization_kernel_twice _ _ _ _ _ _ _ _ _ h rs

/-- At depth one, the weight of the outcome `Z+` on both halves is `(256 + 144 α) / 5625`,
where `α` is the scalar of the centered retained sector for the central slice. -/
theorem pauliProcess_kernel_zz (c : Slice) :
    pauliProcess.kernel c [] ((4, ()) : History 6 1) ((4, ()) : History 6 1) =
      (256 + 144 * (alpha [c] : ℂ)) / 5625 := by
  refine (Realization.kernel_apply _ _ _ _ _).trans ?_
  change qubitRoot.form (pauliProcess.branch 4 1)
    (pauliProcess.gap c (pauliProcess.branch 4 1)) = _
  have hd : qubitDephasing.D !![(1/3 : ℂ), 0; 0, 0] = !![(1/3 : ℂ), 0; 0, 0] := by
    change diagonalPart _ = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalPart_apply]
  rw [pauliProcess_gap, pauliProcess_branch, pauliBranch_one, observable,
    Dephasing.heisenberg_apply, expectation_apply, Root.form, pauliEffect_conjTranspose,
    qubitRoot_R, pauliEffect_weight, pauliEffect_eq]
  change ((((16/75 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (alpha [c] : ℂ) • (qubitDephasing.D !![(1/3 : ℂ), 0; 0, 0] - (16/75 : ℂ) • 1) +
      (beta [c] : ℂ) • (!![(1/3 : ℂ), 0; 0, 0] - qubitDephasing.D !![(1/3 : ℂ), 0; 0, 0])) *
      !![(4/5 : ℂ), 0; 0, 3/5] * !![(1/3 : ℂ), 0; 0, 0] * !![(4/5 : ℂ), 0; 0, 3/5]).trace) = _
  rw [hd, sub_self, smul_zero, add_zero]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The weight of the outcome `Z+` on both halves at depth one is at most `16/225` and lies
strictly above the product `(16/75)^2` of the two outcome probabilities, for every central
slice. -/
theorem pauliProcess_kernel_zz_bounds (c : Slice) :
    (16 / 75 : ℝ) ^ 2 < (pauliProcess.kernel c [] ((4, ()) : History 6 1)
        ((4, ()) : History 6 1)).re ∧
      (pauliProcess.kernel c [] ((4, ()) : History 6 1)
        ((4, ()) : History 6 1)).re ≤ 16 / 225 := by
  have h : pauliProcess.kernel c [] ((4, ()) : History 6 1) ((4, ()) : History 6 1) =
      (((256 + 144 * alpha [c]) / 5625 : ℝ) : ℂ) := by
    rw [pauliProcess_kernel_zz]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]
  have h1 := alpha_pos [c]
  have h2 := alpha_le_one [c]
  constructor <;> nlinarith

/-- The history effects of the Pauli process under the Heisenberg action of a slice span
all observables. -/
theorem span_pauliProcess (h : Slice) (rs : List Slice) :
    Submodule.span ℂ (Set.range fun u =>
      observable qubitDephasing [h] (pauliProcess.effect rs u)) = ⊤ := by
  rw [pauliProcess.span_effect]
  refine span_range_comp_eq_top (observable_surjective _ [h])
    (span_pauliHistory _ fun g hg => ?_)
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
  exact pauliProcess.gap_one r

/-- With a central slice of the same rates as a slice and twice its duration, the space
reconstructed from the chronological weights of the reflected Pauli process has dimension
four. -/
theorem finrank_pauliProcess (h : Slice) (rs : List Slice) :
    Module.finrank ℂ (Space (pauliProcess.kernel h.twice rs)
      (pauliProcess_kernel_posSemidef h.twice rs)) = 4 := by
  rw [(qubitRoot.finrank_form_eq_iff _ (pauliProcess_kernel_twice h rs)).mpr
    (span_pauliProcess h rs)]
  simp

end SKEFTHawking.FiniteQubitPauliHistory
