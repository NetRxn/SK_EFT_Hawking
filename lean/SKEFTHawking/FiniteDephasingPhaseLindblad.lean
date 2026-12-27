import SKEFTHawking.FiniteDephasingPhase
import SKEFTHawking.FiniteDephasingScheduleLindblad
import SKEFTHawking.FiniteGibbsHamiltonianRelaxation

/-! The rotation of a diagonal Hamiltonian as a form isometry of a diagonal faithful state. The
Heisenberg rotation for the time `t` is conjugation by the state unitary, which is diagonal
and so commutes with the square root of the state; the rotation of the states for the time
`t` is the Heisenberg rotation for `-t`. The rotation is unital, preserves the trace, fixes
the state, forms a one-parameter group and commutes with every block expectation and with
the state action of every schedule, so the results on form isometries combined with reset
and dephasing apply: on the reconstructed space of a form kernel a schedule followed by a
rotation is a contraction, its adjoint has the opposite rotation, and rotation times and
schedules add under composition. A matrix unit is an eigenvector of the rotation with the
phase of its energy difference; its class carries that phase times the dephasing scalar of
the schedule when the signature separates its two levels, and times the reset scalar when
the levels are distinct with equal signature. The propagator of the generator with the
Hamiltonian, reset and block dephasing is the state action of a slice followed by the
rotation of the states for its duration, and the propagators of the slices of a schedule
compose to the state action of the schedule followed by the rotation of the states for the
total duration. -/

noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteDephasingSchedule
open FinitePositiveKernel FiniteKMSGeometry FiniteKMSSectors
open QuantumNetwork OpenSystems GibbsObservable DiagonalLindblad BlockConditionalExpectation
open GibbsHamiltonianRelaxation

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

section Rotation
variable (E : n → ℝ)

/-- The Heisenberg rotation of a diagonal Hamiltonian for the time `t`, as conjugation by
the state unitary: `A ↦ (unitary E t)ᴴ * A * unitary E t`. The rotation of the states for
the time `t` is `phase E (-t)`. -/
def phase (t : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := conjugation (unitary E t)

/-- The conjugation is the Heisenberg rotation of the Hamiltonian. -/
theorem phase_apply (t : ℝ) (A : Matrix n n ℂ) : phase E t A = rotation E t A := by
  have h := rotation_sandwich E (-t) A
  rw [neg_neg, unitary_adjoint, neg_neg] at h
  rw [h, phase, conjugation_apply, unitary_adjoint]

/-- The rotation multiplies the entry `(i, j)` by the phase `exp (i t (E i - E j))`. -/
theorem phase_entry (t : ℝ) (A : Matrix n n ℂ) (i j : n) :
    phase E t A i j = Complex.exp (Complex.I * t * ((E i : ℂ) - E j)) * A i j := by
  rw [phase_apply, rotation_entry]

/-- A matrix unit is an eigenvector of the rotation, with the phase of its energy
difference. -/
theorem phase_single (t : ℝ) (i j : n) :
    phase E t (Matrix.single i j 1) =
      Complex.exp (Complex.I * t * ((E i : ℂ) - E j)) • Matrix.single i j 1 := by
  rw [phase_apply, rotation_single]

/-- The rotation is unital. -/
theorem phase_one (t : ℝ) : phase E t 1 = 1 :=
  conjugation_one (unitary_mem_unitaryGroup E t)

/-- The rotation at time zero is the identity. -/
theorem phase_zero (A : Matrix n n ℂ) : phase E 0 A = A := by
  ext i j
  simp [phase_entry]

/-- Rotations compose by adding their times. -/
theorem phase_add (s t : ℝ) (A : Matrix n n ℂ) :
    phase E (s + t) A = phase E s (phase E t A) := by
  ext i j
  rw [phase_entry, phase_entry, phase_entry, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The rotation commutes with every block expectation. -/
theorem phase_blockExpectation (ell : κ → n → ℝ) (t : ℝ) (A : Matrix n n ℂ) :
    phase E t (blockExpectation ell A) = blockExpectation ell (phase E t A) := by
  rw [phase_apply, phase_apply, rotation_block]

/-- The rotation commutes with the diagonal part. -/
theorem phase_diagonalPart (t : ℝ) (A : Matrix n n ℂ) :
    phase E t (diagonalPart A) = diagonalPart (phase E t A) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [phase_entry, diagonalPart_apply]
  · simp [phase_entry, diagonalPart_apply, h]

variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

/-- The rotation is a form isometry of every diagonal faithful state, with the opposite
rotation as its inverse. -/
theorem formIsometry_phase (t : ℝ) :
    (Root.ofWeights w hw hsum).FormIsometry (phase E t) (phase E (-t)) := by
  have h := (Root.ofWeights w hw hsum).formIsometry_conjugation
    (unitary_mem_unitaryGroup E t) (by
      rw [Root.ofWeights_R, unitary_eq_diagonal]
      exact (Matrix.commute_diagonal _ _))
  rwa [unitary_adjoint] at h

/-- The rotation commutes with the block dephasing map of a diagonal faithful state. -/
theorem phase_diagonalBlockDephasing (ell : κ → n → ℝ) (t : ℝ) (A : Matrix n n ℂ) :
    phase E t ((diagonalBlockDephasing ell w hw hsum).D A) =
      (diagonalBlockDephasing ell w hw hsum).D (phase E t A) := by
  rw [diagonalBlockDephasing, blockDephasing_D, blockDephasing_D, phase_blockExpectation]

/-- The rotation preserves the trace. -/
theorem trace_phase (t : ℝ) (A : Matrix n n ℂ) : (phase E t A).trace = A.trace :=
  trace_conjugation (unitary_mem_unitaryGroup E t) A

/-- The rotation fixes every diagonal faithful state. -/
theorem phase_rho (t : ℝ) :
    phase E t (Root.ofWeights w hw hsum).rho = (Root.ofWeights w hw hsum).rho := by
  rw [Root.ofWeights_rho]
  ext i j
  by_cases h : i = j
  · subst h
    simp [phase_entry]
  · simp [phase_entry, Matrix.diagonal_apply_ne _ h]

/-- The rotation commutes with the state action of every schedule of reset and block
dephasing. -/
theorem phase_scheduleState (ell : κ → n → ℝ) (t : ℝ) (s : Schedule) (X : Matrix n n ℂ) :
    phase E t (scheduleState (diagonalBlockDephasing ell w hw hsum) s X) =
      scheduleState (diagonalBlockDephasing ell w hw hsum) s (phase E t X) := by
  simp only [scheduleState, Dephasing.state_apply, map_add, map_sub, map_smul,
    phase_diagonalBlockDephasing, phase_rho, trace_phase]

/-- The propagator of the generator with a diagonal Hamiltonian, reset and block dephasing
is the state action of the slice followed by the rotation of the states for the slice's
duration, which is the Heisenberg rotation at minus the duration. -/
theorem propagator_eq_phase_scheduleState (ell : κ → n → ℝ) (h : Slice) (X : Matrix n n ℂ) :
    lindbladPropagatorAction (density E) (GibbsBlockRelaxation.jumps ell w h.gamma h.eta)
        h.duration X =
      phase E (-h.duration) (scheduleState (diagonalBlockDephasing ell w hw hsum) [h] X) := by
  rw [GibbsHamiltonianRelaxation.propagator_state E ell w (fun i => (hw i).le) hsum _ _ _
    h.gamma_nonneg h.eta_nonneg, scheduleState_singleton, phase_apply]

/-- The Heisenberg action of a slice followed by the rotation for the slice's duration is
the trace dual of the propagator with the Hamiltonian. -/
theorem trace_mul_propagator (ell : κ → n → ℝ) (h : Slice) (A X : Matrix n n ℂ) :
    (A * lindbladPropagatorAction (density E)
        (GibbsBlockRelaxation.jumps ell w h.gamma h.eta) h.duration X).trace =
      (phase E h.duration (observable (diagonalBlockDephasing ell w hw hsum) [h] A) *
        X).trace := by
  rw [propagator_eq_phase_scheduleState E w hw hsum, phase, ← unitary_adjoint,
    trace_mul_conjugation]
  change (phase E h.duration A * _).trace = _
  rw [(schedulePair _ [h]).dual, observable_formIsometry _ (formIsometry_phase E w hw hsum _)
    (phase_one E _) (phase_diagonalBlockDephasing E w hw hsum ell _)]

/-- The propagators of the slices of a schedule with a diagonal Hamiltonian, reset and
block dephasing, applied in order with the head first. -/
def schedulePropagator (ell : κ → n → ℝ) : Schedule → Matrix n n ℂ → Matrix n n ℂ
  | [], X => X
  | h :: t, X => schedulePropagator ell t (lindbladPropagatorAction (density E)
      (GibbsBlockRelaxation.jumps ell w h.gamma h.eta) h.duration X)

omit [Fintype κ] in
/-- The propagators of a concatenation apply the second schedule after the first. -/
theorem schedulePropagator_append (ell : κ → n → ℝ) (s t : Schedule) (X : Matrix n n ℂ) :
    schedulePropagator E w ell (s ++ t) X =
      schedulePropagator E w ell t (schedulePropagator E w ell s X) := by
  induction s generalizing X with
  | nil => rfl
  | cons h s ih => exact ih _

omit [Fintype κ] in
/-- With zero energies the propagators of a schedule are its evolution without a
Hamiltonian. -/
theorem schedulePropagator_zero (ell : κ → n → ℝ) (s : Schedule) (X : Matrix n n ℂ) :
    schedulePropagator (0 : n → ℝ) w ell s X = evolve ell w s X := by
  have h0 : density (0 : n → ℝ) = 0 := by
    ext i j
    simp [density]
  rw [evolve]
  induction s generalizing X with
  | nil => rfl
  | cons h s ih => rw [schedulePropagator, ih, h0, List.foldl_cons]

/-- The propagators of a schedule compose to the state action of the schedule followed by
the rotation of the states for the total duration. -/
theorem schedulePropagator_eq_phase_scheduleState (ell : κ → n → ℝ) (s : Schedule)
    (X : Matrix n n ℂ) :
    schedulePropagator E w ell s X =
      phase E (-elapsed s) (scheduleState (diagonalBlockDephasing ell w hw hsum) s X) := by
  induction s generalizing X with
  | nil => rw [schedulePropagator, elapsed, neg_zero, phase_zero, scheduleState_nil]
  | cons h t ih =>
    rw [schedulePropagator, ih, propagator_eq_phase_scheduleState E w hw hsum,
      ← phase_scheduleState, ← phase_add, elapsed, ← scheduleState_append]
    congr 2
    ring

/-- The Heisenberg action of a schedule followed by the rotation for its total duration is
the trace dual of the propagators of the schedule. -/
theorem trace_mul_schedulePropagator (ell : κ → n → ℝ) (s : Schedule) (A X : Matrix n n ℂ) :
    (A * schedulePropagator E w ell s X).trace =
      (phase E (elapsed s) (observable (diagonalBlockDephasing ell w hw hsum) s A) *
        X).trace := by
  rw [schedulePropagator_eq_phase_scheduleState E w hw hsum, phase, ← unitary_adjoint,
    trace_mul_conjugation]
  change (phase E (elapsed s) A * _).trace = _
  rw [(schedulePair _ s).dual, observable_formIsometry _ (formIsometry_phase E w hw hsum _)
    (phase_one E _) (phase_diagonalBlockDephasing E w hw hsum ell _)]

end Rotation

section Transfer
variable (E : n → ℝ) (ell : κ → n → ℝ)
variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = (Root.ofWeights w hw hsum).formKernel M)
variable (hE : ∀ u, expectation (Root.ofWeights w hw hsum) (M u) ∈
  Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, (diagonalBlockDephasing ell w hw hsum).D (M u) ∈
  Submodule.span ℂ (Set.range M))
variable (hC : ∀ θ u, phase E θ (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The action of a schedule of reset and block dephasing followed by the rotation of a
diagonal Hamiltonian, on the reconstructed space of a form kernel at a diagonal faithful
state. -/
def rotatedTransfer (θ : ℝ) (s : Schedule) : Space K hK →ₗ[ℂ] Space K hK :=
  phaseTransfer (diagonalBlockDephasing ell w hw hsum) hK hKM hE hD
    (formIsometry_phase E w hw hsum θ) (hC θ) s

/-- In coordinates the action is the Heisenberg action of the schedule followed by the
rotation. -/
theorem coordinates_rotatedTransfer (θ : ℝ) (s : Schedule) (z : Space K hK) :
    (Root.ofWeights w hw hsum).coordinates hK hKM
        (rotatedTransfer E ell w hw hsum hK hKM hE hD hC θ s z) =
      phase E θ (observable (diagonalBlockDephasing ell w hw hsum) s
        ((Root.ofWeights w hw hsum).coordinates hK hKM z)) :=
  coordinates_phaseTransfer _ hK hKM hE hD _ _ s z

/-- With no rotation and the empty schedule the action is the identity. -/
theorem rotatedTransfer_zero_nil (z : Space K hK) :
    rotatedTransfer E ell w hw hsum hK hKM hE hD hC 0 [] z = z := by
  apply (Root.ofWeights w hw hsum).coordinates_injective hK hKM
  rw [coordinates_rotatedTransfer, observable_nil, phase_zero]

/-- With the empty schedule the action is the action of the rotation. -/
theorem rotatedTransfer_nil (θ : ℝ) (z : Space K hK) :
    rotatedTransfer E ell w hw hsum hK hKM hE hD hC θ [] z =
      (Root.ofWeights w hw hsum).isometry hK hKM (formIsometry_phase E w hw hsum θ)
        (hC θ) z :=
  phaseTransfer_nil _ hK hKM hE hD _ _ z

/-- At rotation time zero the action is the action of the schedule. -/
theorem rotatedTransfer_zero (s : Schedule) (z : Space K hK) :
    rotatedTransfer E ell w hw hsum hK hKM hE hD hC 0 s z =
      scheduleTransfer (diagonalBlockDephasing ell w hw hsum) hK hKM hE hD s z := by
  apply (Root.ofWeights w hw hsum).coordinates_injective hK hKM
  rw [coordinates_rotatedTransfer, phase_zero, coordinates_scheduleTransfer]

/-- Compositions add the rotation times and the schedules. -/
theorem rotatedTransfer_add (θ φ : ℝ) (s t : Schedule) (z : Space K hK) :
    rotatedTransfer E ell w hw hsum hK hKM hE hD hC θ s
        (rotatedTransfer E ell w hw hsum hK hKM hE hD hC φ t z) =
      rotatedTransfer E ell w hw hsum hK hKM hE hD hC (θ + φ) (s ++ t) z := by
  apply (Root.ofWeights w hw hsum).coordinates_injective hK hKM
  rw [coordinates_rotatedTransfer, coordinates_rotatedTransfer, coordinates_rotatedTransfer,
    observable_append, phase_add,
    ← observable_formIsometry _ (formIsometry_phase E w hw hsum φ) (phase_one E φ)
      (phase_diagonalBlockDephasing E w hw hsum ell φ) s]

/-- The adjoint of a schedule followed by a rotation is the schedule followed by the
opposite rotation. -/
theorem inner_rotatedTransfer_left (θ : ℝ) (s : Schedule) (z w' : Space K hK) :
    ⟪rotatedTransfer E ell w hw hsum hK hKM hE hD hC θ s z, w'⟫_ℂ =
      ⟪z, rotatedTransfer E ell w hw hsum hK hKM hE hD hC (-θ) s w'⟫_ℂ :=
  inner_phaseTransfer_left _ hK hKM hE hD _ _ (phase_one E θ)
    (phase_diagonalBlockDephasing E w hw hsum ell θ) s z w'

/-- A schedule followed by a rotation is a contraction. -/
theorem norm_rotatedTransfer_le (θ : ℝ) (s : Schedule) (z : Space K hK) :
    ‖rotatedTransfer E ell w hw hsum hK hKM hE hD hC θ s z‖ ≤ ‖z‖ :=
  norm_phaseTransfer_le _ hK hKM hE hD _ _ s z

/-- The class of a matrix unit whose two levels the signature separates carries the phase
of its energy difference times the dephasing scalar of the schedule. -/
theorem rotatedTransfer_single_of_separated (θ : ℝ) (s : Schedule) {i j : n}
    (hr : rate ell i j ≠ 0)
    (hA : Matrix.single i j (1 : ℂ) ∈ Submodule.span ℂ (Set.range M)) :
    rotatedTransfer E ell w hw hsum hK hKM hE hD hC θ s
        ((Root.ofWeights w hw hsum).vector hK hKM _ hA) =
      (Complex.exp (Complex.I * θ * ((E i : ℂ) - E j)) * (beta s : ℂ)) •
        (Root.ofWeights w hw hsum).vector hK hKM _ hA :=
  phaseTransfer_vector_of_dephased _ hK hKM hE hD _ _ s hA (phase_single E θ i j) (by
    rw [diagonalBlockDephasing, blockDephasing_D, block_single, ite_eq_right hr])

/-- The class of a matrix unit between two distinct levels with equal signature carries the
phase of its energy difference times the reset scalar of the schedule. -/
theorem rotatedTransfer_single_of_retained (θ : ℝ) (s : Schedule) {i j : n} (hij : i ≠ j)
    (hr : rate ell i j = 0)
    (hA : Matrix.single i j (1 : ℂ) ∈ Submodule.span ℂ (Set.range M)) :
    rotatedTransfer E ell w hw hsum hK hKM hE hD hC θ s
        ((Root.ofWeights w hw hsum).vector hK hKM _ hA) =
      (Complex.exp (Complex.I * θ * ((E i : ℂ) - E j)) * (alpha s : ℂ)) •
        (Root.ofWeights w hw hsum).vector hK hKM _ hA :=
  phaseTransfer_vector_of_centered _ hK hKM hE hD _ _ s hA (phase_single E θ i j) (by
    rw [diagonalBlockDephasing, blockDephasing_D, block_single, ite_eq_left hr]) (by
    rw [expectation_apply, Root.ofWeights_rho, Matrix.trace_mul_single]
    simp [Matrix.diagonal_apply_ne _ hij.symm])

/-- The action of a schedule with the rotation for its total duration. -/
def timedTransfer (s : Schedule) : Space K hK →ₗ[ℂ] Space K hK :=
  rotatedTransfer E ell w hw hsum hK hKM hE hD hC (elapsed s) s

/-- Timed schedules compose by concatenation. -/
theorem timedTransfer_append (s t : Schedule) (z : Space K hK) :
    timedTransfer E ell w hw hsum hK hKM hE hD hC (s ++ t) z =
      timedTransfer E ell w hw hsum hK hKM hE hD hC s
        (timedTransfer E ell w hw hsum hK hKM hE hD hC t z) := by
  rw [timedTransfer, timedTransfer, timedTransfer, rotatedTransfer_add, elapsed_append]

end Transfer

end SKEFTHawking.FiniteDephasingSchedule
