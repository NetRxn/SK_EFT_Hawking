import SKEFTHawking.FiniteHistoryEffects
import SKEFTHawking.FiniteDephasingGenerator
import SKEFTHawking.QuantumNetwork.NamedChannels

/-! The six Pauli effects at the qubit state with weights `16/25` and `9/25`. The effects
are thirds of the projectors onto the two signs of each Pauli matrix; they are positive,
sum to the identity, have nonzero weight in the state and span all observables. The
projectors of the two signs of one Pauli matrix are orthogonal and sum to the identity;
the dephasing map sends the `X` and `Y` projectors to half the identity and fixes the `Z`
projectors. For unital
gaps the history effects of their measure-and-prepare instrument reversed at the state
span all observables at every depth, so the reconstructed history space has dimension four
after a reset and dephasing map with nonzero scalars and dimension one after a full reset.
The identity and the three centered modes `X`, `Y` and `Z - 7/25` are orthogonal for the
form of the state with squared lengths `1`, `24/25`, `24/25` and `576/625`. In the
reconstructed space of any spanning family, in particular of the images of the history
effects under a reset and dephasing map with nonzero scalars, their classes span the space
and diagonalize the reset and dephasing transfer, its flow and its generator. -/

noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteQubitPauliHistory
open FinitePositiveKernel FiniteKMSGeometry FiniteKMSSectors FiniteDephasingSchedule
open FiniteHistoryEffects QuantumNetwork QuantumNetwork.FiniteInterventionProcess

/-- The entries of the state. -/
theorem qubitRoot_rho : qubitRoot.rho = !![(16/25 : ℂ), 0; 0, 9/25] := by
  rw [qubitRoot, Root.ofWeights_rho]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The projectors onto the two signs of `X`, of `Y` and of `Z`, in that order. -/
def pauliProjector : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(1/2 : ℂ) • (1 + pauliX), (1/2 : ℂ) • (1 - pauliX), (1/2 : ℂ) • (1 + pauliY),
    (1/2 : ℂ) • (1 - pauliY), (1/2 : ℂ) • (1 + pauliZ), (1/2 : ℂ) • (1 - pauliZ)]

/-- The six Pauli effects: each projector with weight one third. -/
def pauliEffect (k : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ := (1/3 : ℂ) • pauliProjector k

/-- The entries of the six effects. -/
theorem pauliEffect_eq (k : Fin 6) :
    pauliEffect k =
      ![!![(1/6 : ℂ), 1/6; 1/6, 1/6], !![(1/6 : ℂ), -(1/6); -(1/6), 1/6],
        !![(1/6 : ℂ), -(Complex.I/6); Complex.I/6, 1/6],
        !![(1/6 : ℂ), Complex.I/6; -(Complex.I/6), 1/6],
        !![(1/3 : ℂ), 0; 0, 0], !![(0 : ℂ), 0; 0, 1/3]] k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliEffect, pauliProjector, pauliX, pauliY, pauliZ] <;> ring

theorem pauliEffect_conjTranspose (k : Fin 6) : (pauliEffect k)ᴴ = pauliEffect k := by
  rw [pauliEffect_eq]
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply] <;> ring

theorem sum_pauliEffect : ∑ k, pauliEffect k = 1 := by
  simp only [pauliEffect_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> ring

/-- The six projectors are idempotent. -/
theorem pauliProjector_idem (k : Fin 6) :
    pauliProjector k * pauliProjector k = pauliProjector k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliProjector, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The six effects are positive semidefinite. -/
theorem pauliEffect_posSemidef (k : Fin 6) : (pauliEffect k).PosSemidef := by
  have h : pauliEffect k = (3 : ℂ) • ((pauliEffect k)ᴴ * pauliEffect k) := by
    rw [pauliEffect_conjTranspose, pauliEffect_eq]
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp <;> ring_nf <;> simp [Complex.I_sq] <;>
      ring
  rw [h]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)

/-- The six projectors have trace one. -/
theorem pauliProjector_trace (k : Fin 6) : (pauliProjector k).trace = 1 := by
  fin_cases k <;> simp [pauliProjector, pauliX, pauliY, pauliZ, Matrix.trace_fin_two]

/-- The six projectors are positive semidefinite. -/
theorem pauliProjector_posSemidef (k : Fin 6) : (pauliProjector k).PosSemidef := by
  have h : pauliProjector k = (3 : ℂ) • pauliEffect k := by
    rw [pauliEffect, smul_smul]
    norm_num
  rw [h]
  exact (pauliEffect_posSemidef k).smul (by norm_num)

/-- The outcome of the opposite sign of the same Pauli matrix. -/
def pauliOpposite : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

/-- The opposite of the opposite outcome is the outcome. -/
theorem pauliOpposite_pauliOpposite (k : Fin 6) : pauliOpposite (pauliOpposite k) = k := by
  fin_cases k <;> rfl

/-- An outcome is one of the four `X` and `Y` outcomes, which have index below four,
exactly when the opposite outcome is. -/
theorem pauliOpposite_lt_four (k : Fin 6) : (pauliOpposite k).val < 4 ↔ k.val < 4 := by
  fin_cases k <;> simp [pauliOpposite]

/-- The projectors of opposite outcomes are orthogonal. -/
theorem pauliProjector_opposite_mul (k : Fin 6) :
    pauliProjector (pauliOpposite k) * pauliProjector k = 0 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliOpposite, pauliProjector, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- The projectors of opposite outcomes sum to the identity. -/
theorem pauliProjector_add_opposite (k : Fin 6) :
    pauliProjector k + pauliProjector (pauliOpposite k) = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliOpposite, pauliProjector, pauliX, pauliY, pauliZ] <;> ring

/-- The dephasing map of the qubit sends the projectors of the four `X` and `Y` outcomes,
which have index below four, to half the identity. -/
theorem qubitDephasing_pauliProjector_of_lt {k : Fin 6} (hk : k.val < 4) :
    qubitDephasing.D (pauliProjector k) = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change diagonalPart (pauliProjector k) = _
  rw [diagonalPart_apply]
  fin_cases k <;> first
    | exact absurd hk (by decide)
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliProjector, pauliX, pauliY, pauliZ])

/-- The dephasing map of the qubit fixes the projectors of the two `Z` outcomes, which
have index four and five. -/
theorem qubitDephasing_pauliProjector_of_le {k : Fin 6} (hk : 4 ≤ k.val) :
    qubitDephasing.D (pauliProjector k) = pauliProjector k := by
  change diagonalPart (pauliProjector k) = _
  rw [diagonalPart_apply]
  fin_cases k <;> first
    | exact absurd hk (by decide)
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliProjector, pauliX, pauliY, pauliZ])

/-- The weights of the six effects in the state. -/
theorem pauliEffect_weight (k : Fin 6) :
    (qubitRoot.rho * pauliEffect k).trace = ![1/6, 1/6, 1/6, 1/6, 16/75, 3/25] k := by
  rw [qubitRoot_rho, pauliEffect_eq]
  fin_cases k <;> simp [Matrix.trace_fin_two] <;> norm_num

theorem pauliEffect_weight_ne_zero (k : Fin 6) : (qubitRoot.rho * pauliEffect k).trace ≠ 0 := by
  rw [pauliEffect_weight]
  fin_cases k <;> norm_num

/-- The six effects span all observables. -/
theorem span_pauliEffect : Submodule.span ℂ (Set.range pauliEffect) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![3 * (A 0 1 + A 1 0) / 2, -(3 * (A 0 1 + A 1 0) / 2),
    3 * Complex.I * (A 0 1 - A 1 0) / 2, -(3 * Complex.I * (A 0 1 - A 1 0) / 2),
    3 * A 0 0, 3 * A 1 1], ?_⟩
  simp only [pauliEffect_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-- The Heisenberg branches of the measure-and-prepare instrument of the six effects,
reversed at the state. -/
def pauliBranch (k : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  measurePrepare qubitRoot pauliEffect k

theorem pauliBranch_one (k : Fin 6) : pauliBranch k 1 = pauliEffect k :=
  measurePrepare_one qubitRoot pauliEffect k (pauliEffect_weight_ne_zero k)

theorem sum_pauliBranch_one : ∑ k, pauliBranch k 1 = 1 :=
  sum_measurePrepare_one qubitRoot pauliEffect pauliEffect_weight_ne_zero sum_pauliEffect

theorem span_pauliBranch_one : Submodule.span ℂ (Set.range fun k => pauliBranch k 1) = ⊤ := by
  simp only [pauliBranch_one]
  exact span_pauliEffect

theorem pauliBranch_conjTranspose (k : Fin 6) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliBranch k A)ᴴ = pauliBranch k Aᴴ :=
  measurePrepare_conjTranspose qubitRoot pauliEffect k (pauliEffect_conjTranspose k) A

/-- Each branch is symmetric for the form of the state. -/
theorem form_pauliBranch (k : Fin 6) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitRoot.form (pauliBranch k A) B = qubitRoot.form A (pauliBranch k B) :=
  form_measurePrepare qubitRoot pauliEffect k (pauliEffect_conjTranspose k) A B

/-- Each branch preserves positivity. -/
theorem pauliBranch_posSemidef (k : Fin 6) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) : (pauliBranch k A).PosSemidef :=
  measurePrepare_posSemidef qubitRoot pauliEffect k (pauliEffect_posSemidef k) hA

/-- Each branch is the sandwich of the observable between the root of the state and the
projector of the outcome, normalized by nine times the weight of the effect, which is
three times the weight of the projector. -/
theorem pauliBranch_eq_sandwich (k : Fin 6) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliBranch k A =
      (9 * (qubitRoot.rho * pauliEffect k).trace)⁻¹ •
        (pauliProjector k * qubitRoot.R * A * qubitRoot.R * pauliProjector k) := by
  have hP : pauliProjector k = (3 : ℂ) • pauliEffect k := by
    rw [pauliEffect, smul_smul]
    norm_num
  rw [pauliBranch, measurePrepare_apply, hP, pauliEffect_weight, Root.Gamma_apply,
    qubitRoot_R, pauliEffect_eq, Matrix.eta_fin_two A]
  fin_cases k <;>
    simp [Matrix.trace_fin_two_of] <;> ring_nf <;> simp [Complex.I_sq] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

section History
variable (gs : List (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
variable {K : Matrix (History 6 (gs.length + 1)) (History 6 (gs.length + 1)) ℂ}
variable (hK : K.PosSemidef)

/-- For gaps preserving adjoints the history effects are self-adjoint. -/
theorem pauliHistory_conjTranspose (hg : ∀ g ∈ gs, ∀ A, (g A)ᴴ = g Aᴴ)
    (u : History 6 (gs.length + 1)) :
    (effect pauliBranch gs u)ᴴ = effect pauliBranch gs u :=
  effect_conjTranspose pauliBranch gs pauliBranch_conjTranspose hg u

/-- For gaps preserving positivity the history effects are positive semidefinite. -/
theorem pauliHistory_posSemidef
    (hg : ∀ g ∈ gs, ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef → (g A).PosSemidef)
    (u : History 6 (gs.length + 1)) : (effect pauliBranch gs u).PosSemidef :=
  effect_posSemidef pauliBranch gs (fun k _ hA => pauliBranch_posSemidef k hA) hg u

/-- For unital gaps the history effects of every depth span all observables. -/
theorem span_pauliHistory (hg : ∀ g ∈ gs, g 1 = 1) :
    Submodule.span ℂ (Set.range (effect pauliBranch gs)) = ⊤ :=
  span_effect_eq_top pauliBranch gs sum_pauliBranch_one hg span_pauliBranch_one

/-- For unital gaps the images of the history effects under a reset and dephasing map with
nonzero scalars span all observables. -/
theorem span_pauliMidpoint (hg : ∀ g ∈ gs, g 1 = 1) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Submodule.span ℂ
      (Set.range fun u => qubitDephasing.heisenberg a b (effect pauliBranch gs u)) = ⊤ :=
  span_range_comp_eq_top (qubitDephasing.heisenberg_surjective ha hb)
    (span_pauliHistory gs hg)

/-- For unital gaps, after a reset and dephasing map with nonzero scalars the history
space has dimension four. -/
theorem finrank_pauliHistory (hg : ∀ g ∈ gs, g 1 = 1) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hKM : K = qubitRoot.formKernel fun u =>
      qubitDephasing.heisenberg a b (effect pauliBranch gs u)) :
    Module.finrank ℂ (Space K hK) = 4 :=
  finrank_history qubitRoot pauliBranch gs hK sum_pauliBranch_one hg span_pauliBranch_one
    (qubitDephasing.heisenberg_surjective ha hb) hKM

/-- For unital gaps, after a full reset the history space has dimension one. -/
theorem finrank_pauliHistory_reset (hg : ∀ g ∈ gs, g 1 = 1)
    (hKM : K = qubitRoot.formKernel fun u =>
      expectation qubitRoot (effect pauliBranch gs u)) :
    Module.finrank ℂ (Space K hK) = 1 :=
  finrank_history_reset qubitRoot pauliBranch gs hK sum_pauliBranch_one hg hKM

end History

section Modes

/-- The identity and the three centered modes `X`, `Y` and `Z - 7/25`. -/
def fourMode : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, pauliX, pauliY, pauliZ - (7/25 : ℂ) • 1]

/-- The squared lengths of the four modes in the form of the state. -/
def fourNorm : Fin 4 → ℝ := ![1, 24/25, 24/25, 576/625]

/-- The entries of the four modes. -/
theorem fourMode_eq (k : Fin 4) :
    fourMode k =
      ![!![(1 : ℂ), 0; 0, 1], !![(0 : ℂ), 1; 1, 0], !![(0 : ℂ), -Complex.I; Complex.I, 0],
        !![(18/25 : ℂ), 0; 0, -(32/25)]] k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [fourMode, pauliX, pauliY, pauliZ] <;> norm_num

theorem fourMode_conjTranspose (k : Fin 4) : (fourMode k)ᴴ = fourMode k := by
  rw [fourMode_eq]
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply]

/-- The four modes are orthogonal for the form of the state, with squared lengths
`fourNorm`. -/
theorem form_fourMode (j k : Fin 4) :
    qubitRoot.form (fourMode j) (fourMode k) = if j = k then (fourNorm j : ℂ) else 0 := by
  rw [Root.form, fourMode_conjTranspose, qubitRoot_R, fourMode_eq, fourMode_eq]
  fin_cases j <;> fin_cases k <;> simp [fourNorm, Matrix.trace_fin_two]
  all_goals ring_nf
  simp [Complex.I_sq]
  norm_num

/-- The three centered modes have expectation zero in the state. -/
theorem expectation_fourMode_succ (k : Fin 3) :
    expectation qubitRoot (fourMode k.succ) = 0 := by
  rw [expectation_apply, qubitRoot_rho, fourMode_eq]
  fin_cases k <;> simp [Matrix.trace_fin_two]
  norm_num

/-- The dephasing map keeps the identity and the centered `Z` mode and removes the `X` and
`Y` modes. -/
theorem D_fourMode (k : Fin 4) :
    qubitDephasing.D (fourMode k) = (![1, 0, 0, 1] k : ℂ) • fourMode k := by
  change diagonalPart (fourMode k) = _
  rw [diagonalPart_apply, fourMode_eq]
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- The four modes are eigenvectors of the reset and dephasing map: the identity is fixed,
`X` and `Y` are scaled by the second scalar and the centered `Z` mode by the first. -/
theorem heisenberg_fourMode (a b : ℝ) (k : Fin 4) :
    qubitDephasing.heisenberg a b (fourMode k) = (![1, b, b, a] k : ℂ) • fourMode k := by
  fin_cases k
  · simpa [fourMode] using qubitDephasing.heisenberg_apply_one a b
  · have h := D_fourMode 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_smul] at h
    simpa using qubitDephasing.heisenberg_of_dephased a b h
  · have h := D_fourMode 2
    simp only [Matrix.cons_val_two, zero_smul, Matrix.tail_cons, Matrix.head_cons] at h
    simpa using qubitDephasing.heisenberg_of_dephased a b h
  · have h := D_fourMode 3
    have he := expectation_fourMode_succ 2
    simp at h
    simpa using qubitDephasing.heisenberg_of_centered a b h he

/-- The four modes span all observables. -/
theorem span_fourMode : Submodule.span ℂ (Set.range fourMode) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![16/25 * A 0 0 + 9/25 * A 1 1, (A 0 1 + A 1 0) / 2,
    Complex.I * (A 0 1 - A 1 0) / 2, (A 0 0 - A 1 1) / 2], ?_⟩
  simp only [fourMode_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

end Modes

section Vectors
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix (Fin 2) (Fin 2) ℂ}
variable (hK : K.PosSemidef) (hKM : K = qubitRoot.formKernel M)
variable (hM : Submodule.span ℂ (Set.range M) = ⊤)

/-- The classes of the four modes in the reconstructed space of a spanning family. -/
def fourVector (k : Fin 4) : Space K hK :=
  qubitRoot.vector hK hKM (fourMode k) (Submodule.eq_top_iff'.mp hM _)

theorem coordinates_fourVector (k : Fin 4) :
    qubitRoot.coordinates hK hKM (fourVector hK hKM hM k) = fourMode k :=
  qubitRoot.coordinates_vector hK hKM _ _

/-- The four classes are orthogonal with squared lengths `fourNorm`. -/
theorem inner_fourVector (j k : Fin 4) :
    ⟪fourVector hK hKM hM j, fourVector hK hKM hM k⟫_ℂ =
      if j = k then (fourNorm j : ℂ) else 0 := by
  rw [fourVector, fourVector, qubitRoot.inner_vector, form_fourMode]

theorem norm_sq_fourVector (k : Fin 4) : ‖fourVector hK hKM hM k‖ ^ 2 = fourNorm k := by
  rw [fourVector, qubitRoot.norm_sq_vector, form_fourMode]
  simp

/-- The four classes span the reconstructed space. -/
theorem span_fourVector : Submodule.span ℂ (Set.range (fourVector hK hKM hM)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hA : qubitRoot.coordinates hK hKM z ∈ Submodule.span ℂ (Set.range fourMode) := by
    rw [span_fourMode]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hA
  have hz : z = ∑ k, c k • fourVector hK hKM hM k := by
    apply qubitRoot.coordinates_injective hK hKM
    rw [map_sum, ← hc]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, coordinates_fourVector]
  rw [hz]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

variable (hE : ∀ u, expectation qubitRoot (M u) ∈ Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, qubitDephasing.D (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The four classes diagonalize the reset and dephasing transfer: the class of the
identity is fixed, the classes of `X` and `Y` are scaled by the second scalar and the
class of the centered `Z` mode by the first. -/
theorem transfer_fourVector (a b : ℝ) (k : Fin 4) :
    qubitDephasing.transfer hK hKM hE hD a b (fourVector hK hKM hM k) =
      (![1, b, b, a] k : ℂ) • fourVector hK hKM hM k :=
  qubitDephasing.transfer_vector_of_eigen hK hKM hE hD a b _ (heisenberg_fourMode a b k)

/-- A schedule scales the classes of `X` and `Y` by its dephased scalar and the class of
the centered `Z` mode by its retained scalar. -/
theorem scheduleTransfer_fourVector (s : Schedule) (k : Fin 4) :
    scheduleTransfer qubitDephasing hK hKM hE hD s (fourVector hK hKM hM k) =
      (![1, beta s, beta s, alpha s] k : ℂ) • fourVector hK hKM hM k :=
  transfer_fourVector hK hKM hM hE hD (alpha s) (beta s) k

/-- The scalar projection keeps the class of the identity and annihilates the classes of
the three centered modes. -/
theorem scalarProjection_fourVector (k : Fin 4) :
    qubitDephasing.scalarProjection hK hKM hE hD (fourVector hK hKM hM k) =
      if k = 0 then fourVector hK hKM hM 0 else 0 := by
  rw [Dephasing.scalarProjection, transfer_fourVector]
  fin_cases k <;> simp

/-- The retained projection keeps the classes of the identity and of the centered `Z`
mode and annihilates the classes of `X` and `Y`. -/
theorem retainedProjection_fourVector (k : Fin 4) :
    qubitDephasing.retainedProjection hK hKM hE hD (fourVector hK hKM hM k) =
      (![1, 0, 0, 1] k : ℂ) • fourVector hK hKM hM k := by
  rw [Dephasing.retainedProjection, transfer_fourVector]
  fin_cases k <;> simp

/-- The flow scales the classes of `X` and `Y` by the decay at the sum of the rates and
the class of the centered `Z` mode by the decay at the reset rate. -/
theorem flow_fourVector (γ η t : ℝ) (k : Fin 4) :
    qubitDephasing.flow hK hKM hE hD γ η t (fourVector hK hKM hM k) =
      (![1, Real.exp (-(γ + η) * t), Real.exp (-(γ + η) * t), Real.exp (-γ * t)] k : ℂ) •
        fourVector hK hKM hM k :=
  transfer_fourVector hK hKM hM hE hD _ _ k

/-- The generator annihilates the class of the identity, has the sum of the rates on the
classes of `X` and `Y` and the reset rate on the class of the centered `Z` mode. -/
theorem generator_fourVector (γ η : ℝ) (k : Fin 4) :
    qubitDephasing.generator hK hKM hE hD γ η (fourVector hK hKM hM k) =
      (![0, γ + η, γ + η, γ] k : ℂ) • fourVector hK hKM hM k := by
  rw [Dephasing.generator_apply, scalarProjection_fourVector, retainedProjection_fourVector]
  fin_cases k <;> simp [add_smul]

end Vectors

section HistoryVectors
variable (gs : List (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
variable {K : Matrix (History 6 (gs.length + 1)) (History 6 (gs.length + 1)) ℂ}
variable (hK : K.PosSemidef)

/-- At the kernel of the images of the Pauli history effects under a reset and dephasing
map with nonzero scalars, for unital gaps, the closure conditions of the transfer hold and
the classes of the four modes are its eigenvectors. -/
theorem transfer_fourVector_pauliHistory (hg : ∀ g ∈ gs, g 1 = 1) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0)
    (hKM : K = qubitRoot.formKernel fun u =>
      qubitDephasing.heisenberg a b (effect pauliBranch gs u)) (c d : ℝ) (k : Fin 4) :
    qubitDephasing.transfer hK hKM
        (fun _ => Submodule.eq_top_iff'.mp (span_pauliMidpoint gs hg ha hb) _)
        (fun _ => Submodule.eq_top_iff'.mp (span_pauliMidpoint gs hg ha hb) _) c d
        (fourVector hK hKM (span_pauliMidpoint gs hg ha hb) k) =
      (![1, d, d, c] k : ℂ) • fourVector hK hKM (span_pauliMidpoint gs hg ha hb) k :=
  transfer_fourVector hK hKM _ _ _ c d k

end HistoryVectors

end SKEFTHawking.FiniteQubitPauliHistory
