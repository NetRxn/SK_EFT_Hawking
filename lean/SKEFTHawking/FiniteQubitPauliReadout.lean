import SKEFTHawking.FiniteRetainedReadout
import SKEFTHawking.FiniteQubitPauliProcess

/-!
Readout of a qubit memory after a reset and dephasing schedule, for the six Pauli
eigenstates.

The memory is the qubit with the diagonal dephasing map. It sits beside a qubit system in
the state `Z+`. In the first scenario there is a single history and the memory holds a
Pauli eigenstate or the opposite eigenstate of the same Pauli matrix. The least error
after the schedule is `(1 - beta) / 2` for the `X` and `Y` eigenstates and
`(1 - alpha) / 2` for the `Z` eigenstates. In the second scenario the history carries one
recorded bit, each value with probability one half, and the memory holds the `Z`
eigenstate of the record or of its flip. Before the schedule, comparing the memory with
the record tells the two apart without error. After it the least error is
`(1 - alpha) / 2`, attained by the same comparison, while a rule that reads the history
alone, or the final state alone, has error one half. At the slice `logTwoSlice` the least
errors are `3 / 8` for the `X` eigenstates and `1 / 4` for the recorded bit. In the third
scenario the record sits in the system, beside the stationary state of the memory. The
two families then have different system marginals at every history and stay at branch
distance one under every schedule, above `alpha` times their branch distance at
`logTwoSlice`.
-/

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

namespace SKEFTHawking.FiniteQubitPauliHistory
open FiniteKMSGeometry FiniteDephasingSchedule FiniteMemoryLift FiniteRetainedReadout
open QuantumNetwork QuantumNetwork.FiniteFamilyReadout
open QuantumNetwork.FiniteAdaptiveReadoutDiscrimination

/-- The dephasing map of the qubit satisfies `LiftPositive` beside every finite
spectator. -/
theorem qubitDephasing_liftPositive {σ : Type*} [Finite σ] : LiftPositive σ qubitDephasing :=
  liftPositive_diagonalDephasing _ _ _

/-- The memory in the Pauli eigenstate `k`, beside the system in the state `Z+`. -/
def pauliMemoryState (k : Fin 6) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pauliProjector 4 ⊗ₖ pauliProjector k

/-- The effect that finds the memory in the Pauli eigenstate `k`. -/
def pauliMemoryEffect (k : Fin 6) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliProjector k

/-- The joint state with the memory in a Pauli eigenstate is positive semidefinite. -/
theorem pauliMemoryState_posSemidef (k : Fin 6) : (pauliMemoryState k).PosSemidef :=
  (pauliProjector_posSemidef 4).kronecker (pauliProjector_posSemidef k)

/-- The joint state with the memory in a Pauli eigenstate has trace one. -/
theorem pauliMemoryState_trace (k : Fin 6) : (pauliMemoryState k).trace = 1 := by
  rw [pauliMemoryState, Matrix.trace_kronecker, pauliProjector_trace, pauliProjector_trace,
    one_mul]

/-- The system marginal does not depend on the eigenstate held by the memory. -/
theorem marginal_pauliMemoryState (k : Fin 6) :
    marginal (pauliMemoryState k) = pauliProjector 4 := by
  rw [pauliMemoryState, marginal_kronecker, pauliProjector_trace, one_smul]

/-- A lifted map acts on the joint state through the eigenstate of the memory. -/
theorem lift_pauliMemoryState (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 6) : lift Φ (pauliMemoryState k) = pauliProjector 4 ⊗ₖ Φ (pauliProjector k) :=
  lift_kronecker Φ _ _

/-- The effect that finds the memory in a Pauli eigenstate is a projective effect. -/
theorem pauliMemoryEffect_isBinaryPOVM (k : Fin 6) : IsBinaryPOVM (pauliMemoryEffect k) :=
  isBinaryPOVM_one_kronecker (pauliProjector_conjTranspose k) (pauliProjector_idem k)

/-- The effect of an eigenstate has score one on the difference between that eigenstate
and the opposite one. -/
theorem trace_pauliMemoryState_sub_mul (k : Fin 6) :
    ((pauliMemoryState k - pauliMemoryState (pauliOpposite k)) * pauliMemoryEffect k).trace =
      1 := by
  rw [Matrix.sub_mul, pauliMemoryState, pauliMemoryState, pauliMemoryEffect,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    pauliProjector_idem, pauliProjector_opposite_mul, Matrix.kronecker_zero, sub_zero,
    Matrix.trace_kronecker, pauliProjector_trace, pauliProjector_trace, one_mul]

section Single

/-- With a single history, the memory in a Pauli eigenstate is a branch family. -/
theorem pauliMemoryState_isBranchFamily (k : Fin 6) :
    IsBranchFamily fun _ : Unit => pauliMemoryState k :=
  ⟨fun _ => pauliMemoryState_posSemidef k, by simp [pauliMemoryState_trace]⟩

/-- Before the schedule an eigenstate and the opposite eigenstate are told apart without
error. -/
theorem advantage_pauliMemoryState (k : Fin 6) :
    advantage (fun _ : Unit => pauliMemoryState k)
      (fun _ => pauliMemoryState (pauliOpposite k)) (fun _ => pauliMemoryEffect k) = 1 := by
  simp [advantage, trace_pauliMemoryState_sub_mul]

/-- Before the schedule an eigenstate and the opposite eigenstate are at branch distance
one. -/
theorem branchDistance_pauliMemoryState (k : Fin 6) :
    branchDistance (fun _ : Unit => pauliMemoryState k)
      (fun _ => pauliMemoryState (pauliOpposite k)) = 1 :=
  branchDistance_eq_one_of_advantage (pauliMemoryState_isBranchFamily k)
    (pauliMemoryState_isBranchFamily _) (fun _ => pauliMemoryEffect_isBinaryPOVM k)
    (advantage_pauliMemoryState k)

/-- The fraction of the branch distance that a schedule leaves between a Pauli eigenstate
and the opposite one: `beta` for the `X` and `Y` eigenstates, which have index below four,
and `alpha` for the `Z` eigenstates. -/
def pauliRetention (s : Schedule) (k : Fin 6) : ℝ := if k.val < 4 then beta s else alpha s

/-- After any schedule the branch distance between a Pauli eigenstate of the memory and
the opposite eigenstate is `beta` for `X` and `Y` and `alpha` for `Z`, every rule keeps
that fraction of its advantage, and the least error is one half of one minus that
fraction. -/
theorem pauliMemoryState_isLeast (s : Schedule) (k : Fin 6) :
    branchDistance (retained qubitDephasing s fun _ : Unit => pauliMemoryState k)
        (retained qubitDephasing s fun _ => pauliMemoryState (pauliOpposite k)) =
        pauliRetention s k ∧
      (∀ F : Unit → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        advantage (retained qubitDephasing s fun _ : Unit => pauliMemoryState k)
            (retained qubitDephasing s fun _ => pauliMemoryState (pauliOpposite k)) F =
          pauliRetention s k * advantage (fun _ : Unit => pauliMemoryState k)
            (fun _ => pauliMemoryState (pauliOpposite k)) F) ∧
      IsLeast {x : ℝ | ∃ G : Unit → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        (∀ h, IsBinaryPOVM (G h)) ∧
        readoutError (retained qubitDephasing s fun _ : Unit => pauliMemoryState k)
          (retained qubitDephasing s fun _ => pauliMemoryState (pauliOpposite k)) G = x}
        ((1 - pauliRetention s k) / 2) := by
  by_cases hk : k.val < 4
  · simp only [pauliRetention, hk, ↓reduceIte]
    have h := retained_isLeast_of_dephased qubitDephasing s
      (pauliMemoryState_isBranchFamily k) (pauliMemoryState_isBranchFamily (pauliOpposite k))
      fun _ => by
        rw [map_sub, lift_pauliMemoryState, lift_pauliMemoryState,
          qubitDephasing_pauliProjector_of_lt hk,
          qubitDephasing_pauliProjector_of_lt ((pauliOpposite_lt_four k).mpr hk), sub_self]
    rwa [branchDistance_pauliMemoryState, mul_one] at h
  · simp only [pauliRetention, hk, ↓reduceIte]
    have h := retained_isLeast_of_fixed qubitDephasing s
      (pauliMemoryState_isBranchFamily k) (pauliMemoryState_isBranchFamily (pauliOpposite k))
      (fun _ => by rw [marginal_pauliMemoryState, marginal_pauliMemoryState]) fun _ => by
        rw [map_sub, lift_pauliMemoryState, lift_pauliMemoryState,
          qubitDephasing_pauliProjector_of_le (not_lt.mp hk),
          qubitDephasing_pauliProjector_of_le
            (not_lt.mp fun h => hk ((pauliOpposite_lt_four k).mp h)),
          pauliMemoryState, pauliMemoryState]
    rwa [branchDistance_pauliMemoryState, mul_one] at h

/-- The effect of the eigenstate attains the least error after any schedule. -/
theorem pauliMemoryState_readoutError (s : Schedule) (k : Fin 6) :
    readoutError (retained qubitDephasing s fun _ : Unit => pauliMemoryState k)
        (retained qubitDephasing s fun _ => pauliMemoryState (pauliOpposite k))
        (fun _ => pauliMemoryEffect k) = (1 - pauliRetention s k) / 2 := by
  rw [readoutError_eq (sum_trace_retained qubitDephasing s
    (pauliMemoryState_isBranchFamily k).2), (pauliMemoryState_isLeast s k).2.1,
    advantage_pauliMemoryState, mul_one]

/-- At the slice `logTwoSlice` the least error of telling the two `X` eigenstates of the
memory apart is `3 / 8`. -/
theorem pauliMemoryState_isLeast_logTwo :
    IsLeast {x : ℝ | ∃ G : Unit → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∀ h, IsBinaryPOVM (G h)) ∧
      readoutError (retained qubitDephasing [logTwoSlice] fun _ : Unit => pauliMemoryState 0)
        (retained qubitDephasing [logTwoSlice] fun _ => pauliMemoryState (pauliOpposite 0))
        G = x} (3 / 8) := by
  have h := (pauliMemoryState_isLeast [logTwoSlice] 0).2.2
  have hr : (1 - pauliRetention [logTwoSlice] 0) / 2 = 3 / 8 := by
    have h0 : pauliRetention [logTwoSlice] 0 = beta [logTwoSlice] := by
      simp [pauliRetention]
    rw [h0, logTwo_coefficients.2]
    norm_num
  rwa [hr] at h

end Single

section Record

/-- The two `Z` outcomes as a function of a bit. -/
def zOutcome : Fin 2 → Fin 6 := ![4, 5]

/-- The record with every outcome replaced by the opposite outcome. -/
def pauliFlip (c : Fin 2 → Fin 6) (h : Fin 2) : Fin 6 := pauliOpposite (c h)

/-- The memory holds the Pauli eigenstate `c h` at the history `h`, and each of the two
histories has probability one half. -/
def pauliRecord (c : Fin 2 → Fin 6) (h : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • pauliMemoryState (c h)

/-- A recorded eigenstate is a branch family. -/
theorem pauliRecord_isBranchFamily (c : Fin 2 → Fin 6) : IsBranchFamily (pauliRecord c) := by
  refine ⟨fun h => (pauliMemoryState_posSemidef _).smul
    (Complex.zero_le_real.mpr (by norm_num)), ?_⟩
  simp only [pauliRecord, Matrix.trace_smul, pauliMemoryState_trace, smul_eq_mul, mul_one,
    Complex.ofReal_re, Fin.sum_univ_two]
  norm_num

/-- The system marginal of a recorded eigenstate does not depend on the record. -/
theorem marginal_pauliRecord (c : Fin 2 → Fin 6) (h : Fin 2) :
    marginal (pauliRecord c h) = ((1 / 2 : ℝ) : ℂ) • pauliProjector 4 := by
  rw [pauliRecord, map_smul, marginal_pauliMemoryState]

/-- Before the schedule, comparing the memory with the record tells a recorded eigenstate
from the record of the opposite eigenstates without error. -/
theorem advantage_pauliRecord (c : Fin 2 → Fin 6) :
    advantage (pauliRecord c) (pauliRecord (pauliFlip c))
      (fun h => pauliMemoryEffect (c h)) = 1 := by
  have h1 (h : Fin 2) :
      ((pauliRecord c h - pauliRecord (pauliFlip c) h) * pauliMemoryEffect (c h)).trace =
        ((1 / 2 : ℝ) : ℂ) := by
    rw [pauliRecord, pauliRecord, pauliFlip, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul,
      trace_pauliMemoryState_sub_mul, smul_eq_mul, mul_one]
  simp only [advantage, h1, Complex.ofReal_re, Fin.sum_univ_two]
  norm_num

/-- Before the schedule a recorded eigenstate and the record of the opposite eigenstates
are at branch distance one. -/
theorem branchDistance_pauliRecord (c : Fin 2 → Fin 6) :
    branchDistance (pauliRecord c) (pauliRecord (pauliFlip c)) = 1 :=
  branchDistance_eq_one_of_advantage (pauliRecord_isBranchFamily c)
    (pauliRecord_isBranchFamily _) (fun h => pauliMemoryEffect_isBinaryPOVM (c h))
    (advantage_pauliRecord c)

/-- Two recorded eigenstates have the same law of histories, so a rule that reads the
history alone has error one half after any schedule. -/
theorem historyError_pauliRecord (s : Schedule) (c c' : Fin 2 → Fin 6) (a : Fin 2 → ℝ) :
    historyError (retained qubitDephasing s (pauliRecord c))
      (retained qubitDephasing s (pauliRecord c')) a = 1 / 2 := by
  rw [historyError_retained]
  refine historyError_of_same_law (pauliRecord_isBranchFamily c).2 (fun h => ?_) a
  simp only [pauliRecord, Matrix.trace_smul, pauliMemoryState_trace]

/-- A record whose two values are opposite outcomes sums to half the system state beside
the identity of the memory. -/
theorem sum_pauliRecord (c : Fin 2 → Fin 6) (hc : c 1 = pauliOpposite (c 0)) :
    ∑ h, pauliRecord c h =
      ((1 / 2 : ℝ) : ℂ) • (pauliProjector 4 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [Fin.sum_univ_two, pauliRecord, pauliRecord, hc, ← smul_add, pauliMemoryState,
    pauliMemoryState, ← Matrix.kronecker_add, pauliProjector_add_opposite]

/-- When the two values of the record are opposite outcomes, a rule that reads the final
state alone has error one half after any schedule. -/
theorem readoutError_pauliRecord_const (s : Schedule) (c : Fin 2 → Fin 6)
    (hc : c 1 = pauliOpposite (c 0)) (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    readoutError (retained qubitDephasing s (pauliRecord c))
      (retained qubitDephasing s (pauliRecord (pauliFlip c))) (fun _ => F) = 1 / 2 := by
  refine readoutError_retained_const qubitDephasing s (pauliRecord_isBranchFamily c).2 ?_ F
  rw [sum_pauliRecord c hc, sum_pauliRecord (pauliFlip c) (by simp only [pauliFlip, hc])]

/-- The outcome of a bit is one of the two `Z` outcomes, which have index four and five. -/
theorem four_le_zOutcome (h : Fin 2) : 4 ≤ (zOutcome h).val := by
  fin_cases h <;> simp [zOutcome]

/-- The dephasing map of the qubit fixes the `Z` eigenstate of a bit. -/
theorem qubitDephasing_zOutcome (h : Fin 2) :
    qubitDephasing.D (pauliProjector (zOutcome h)) = pauliProjector (zOutcome h) :=
  qubitDephasing_pauliProjector_of_le (four_le_zOutcome h)

/-- The dephasing map of the qubit fixes the `Z` eigenstate of a flipped bit. -/
theorem qubitDephasing_pauliFlip_zOutcome (h : Fin 2) :
    qubitDephasing.D (pauliProjector (pauliFlip zOutcome h)) =
      pauliProjector (pauliFlip zOutcome h) :=
  qubitDephasing_pauliProjector_of_le
    (not_lt.mp fun hlt => absurd ((pauliOpposite_lt_four _).mp hlt)
      (not_lt.mpr (four_le_zOutcome h)))

/-- The lifted dephasing map fixes a record whose eigenstates the dephasing map fixes. -/
theorem lift_pauliRecord {c : Fin 2 → Fin 6}
    (hc : ∀ h, qubitDephasing.D (pauliProjector (c h)) = pauliProjector (c h)) (h : Fin 2) :
    lift qubitDephasing.D (pauliRecord c h) = pauliRecord c h := by
  rw [pauliRecord, map_smul, lift_pauliMemoryState, hc, pauliMemoryState]

/-- The lifted dephasing map fixes the effect of an eigenstate that the dephasing map
fixes. -/
theorem lift_pauliMemoryEffect {k : Fin 6}
    (hk : qubitDephasing.D (pauliProjector k) = pauliProjector k) :
    lift qubitDephasing.D (pauliMemoryEffect k) = pauliMemoryEffect k := by
  rw [pauliMemoryEffect, lift_kronecker, hk]

/-- The recorded bit. After any schedule the branch distance between the record of a bit
and the record of its flip is `alpha`, every rule keeps `alpha` times its advantage, and
the least error over rules that read the history and the final state is
`(1 - alpha) / 2`. -/
theorem pauliRecord_zOutcome_isLeast (s : Schedule) :
    branchDistance (retained qubitDephasing s (pauliRecord zOutcome))
        (retained qubitDephasing s (pauliRecord (pauliFlip zOutcome))) = alpha s ∧
      (∀ F : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        advantage (retained qubitDephasing s (pauliRecord zOutcome))
            (retained qubitDephasing s (pauliRecord (pauliFlip zOutcome))) F =
          alpha s * advantage (pauliRecord zOutcome) (pauliRecord (pauliFlip zOutcome)) F) ∧
      IsLeast {x : ℝ | ∃ G : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        (∀ h, IsBinaryPOVM (G h)) ∧
        readoutError (retained qubitDephasing s (pauliRecord zOutcome))
          (retained qubitDephasing s (pauliRecord (pauliFlip zOutcome))) G = x}
        ((1 - alpha s) / 2) := by
  have h := retained_isLeast_of_fixed qubitDephasing s (pauliRecord_isBranchFamily zOutcome)
    (pauliRecord_isBranchFamily (pauliFlip zOutcome))
    (fun h => by rw [marginal_pauliRecord, marginal_pauliRecord]) fun h => by
      rw [map_sub, lift_pauliRecord qubitDephasing_zOutcome,
        lift_pauliRecord qubitDephasing_pauliFlip_zOutcome]
  rwa [branchDistance_pauliRecord, mul_one] at h

/-- Comparing the memory with the record attains the least error after any schedule. -/
theorem readoutError_pauliRecord_zOutcome (s : Schedule) :
    readoutError (retained qubitDephasing s (pauliRecord zOutcome))
        (retained qubitDephasing s (pauliRecord (pauliFlip zOutcome)))
        (fun h => pauliMemoryEffect (zOutcome h)) = (1 - alpha s) / 2 := by
  have h := (retained_isLeast qubitDephasing qubitDephasing_liftPositive s
    (pauliRecord_isBranchFamily zOutcome) (pauliRecord_isBranchFamily (pauliFlip zOutcome))
    (fun h => by rw [marginal_pauliRecord, marginal_pauliRecord])
    (fun h => pauliMemoryEffect_isBinaryPOVM (zOutcome h))
    (fun h => lift_pauliMemoryEffect (qubitDephasing_zOutcome h))
    ((advantage_pauliRecord zOutcome).trans (branchDistance_pauliRecord zOutcome).symm)).2.1
  rwa [branchDistance_pauliRecord, mul_one] at h

/-- A rule that reads the final state alone cannot tell the recorded bit from its flip
after any schedule: its error is one half. -/
theorem readoutError_pauliRecord_zOutcome_const (s : Schedule)
    (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    readoutError (retained qubitDephasing s (pauliRecord zOutcome))
      (retained qubitDephasing s (pauliRecord (pauliFlip zOutcome))) (fun _ => F) = 1 / 2 :=
  readoutError_pauliRecord_const s zOutcome rfl F

/-- At the slice `logTwoSlice` the least error of telling the recorded bit from its flip
is `1 / 4`. -/
theorem pauliRecord_zOutcome_isLeast_logTwo :
    IsLeast {x : ℝ | ∃ G : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∀ h, IsBinaryPOVM (G h)) ∧
      readoutError (retained qubitDephasing [logTwoSlice] (pauliRecord zOutcome))
        (retained qubitDephasing [logTwoSlice] (pauliRecord (pauliFlip zOutcome))) G = x}
      (1 / 4) := by
  have h := (pauliRecord_zOutcome_isLeast [logTwoSlice]).2.2
  have hr : (1 - alpha [logTwoSlice]) / 2 = 1 / 4 := by
    rw [logTwo_coefficients.1]
    norm_num
  rwa [hr] at h

end Record

section System

/-- The system holds the Pauli eigenstate `c h` at the history `h`, beside the stationary
state of the memory, and each of the two histories has probability one half. -/
def pauliSystemRecord (c : Fin 2 → Fin 6) (h : Fin 2) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (((1 / 2 : ℝ) : ℂ) • pauliProjector (c h)) ⊗ₖ qubitRoot.rho

/-- A record held by the system is a branch family. -/
theorem pauliSystemRecord_isBranchFamily (c : Fin 2 → Fin 6) :
    IsBranchFamily (pauliSystemRecord c) := by
  refine ⟨fun h => ((pauliProjector_posSemidef _).smul
    (Complex.zero_le_real.mpr (by norm_num))).kronecker qubitRoot.rho_posDef.posSemidef, ?_⟩
  simp only [pauliSystemRecord, Matrix.trace_kronecker, Matrix.trace_smul,
    pauliProjector_trace, Root.rho_trace, smul_eq_mul, mul_one, Complex.ofReal_re,
    Fin.sum_univ_two]
  norm_num

/-- The system marginal of a record held by the system is half the recorded eigenstate. -/
theorem marginal_pauliSystemRecord (c : Fin 2 → Fin 6) (h : Fin 2) :
    marginal (pauliSystemRecord c h) = ((1 / 2 : ℝ) : ℂ) • pauliProjector (c h) := by
  rw [pauliSystemRecord, marginal_kronecker, Root.rho_trace, one_smul]

/-- The system marginals of a record held by the system and of the record of the opposite
eigenstates differ at every history. -/
theorem marginal_pauliSystemRecord_ne (c : Fin 2 → Fin 6) (h : Fin 2) :
    marginal (pauliSystemRecord c h) ≠ marginal (pauliSystemRecord (pauliFlip c) h) := by
  rw [marginal_pauliSystemRecord, marginal_pauliSystemRecord, pauliFlip]
  intro he
  have h2 : pauliProjector (c h) = pauliProjector (pauliOpposite (c h)) := by
    have := congrArg (fun M => (2 : ℂ) • M) he
    simpa [smul_smul] using this
  have h3 := pauliProjector_opposite_mul (c h)
  rw [← h2, pauliProjector_idem] at h3
  have h4 := pauliProjector_trace (c h)
  rw [h3, Matrix.trace_zero] at h4
  exact zero_ne_one h4

/-- Reading the eigenstate of the system tells a record held by the system from the record
of the opposite eigenstates without error. -/
theorem advantage_pauliSystemRecord (c : Fin 2 → Fin 6) :
    advantage (pauliSystemRecord c) (pauliSystemRecord (pauliFlip c))
      (fun h => pauliProjector (c h) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  have h1 (h : Fin 2) : ((pauliSystemRecord c h - pauliSystemRecord (pauliFlip c) h) *
      (pauliProjector (c h) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace =
        ((1 / 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mul, pauliSystemRecord, pauliSystemRecord, pauliFlip,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.smul_mul, pauliProjector_idem, pauliProjector_opposite_mul,
      smul_zero, Matrix.zero_kronecker, sub_zero, Matrix.trace_kronecker, Matrix.trace_smul,
      pauliProjector_trace, Root.rho_trace, smul_eq_mul, mul_one, mul_one]
  simp only [advantage, h1, Complex.ofReal_re, Fin.sum_univ_two]
  norm_num

/-- A record held by the system and the record of the opposite eigenstates are at branch
distance one. -/
theorem branchDistance_pauliSystemRecord (c : Fin 2 → Fin 6) :
    branchDistance (pauliSystemRecord c) (pauliSystemRecord (pauliFlip c)) = 1 :=
  branchDistance_eq_one_of_advantage (pauliSystemRecord_isBranchFamily c)
    (pauliSystemRecord_isBranchFamily _)
    (fun _ => isBinaryPOVM_kronecker_one (pauliProjector_conjTranspose _)
      (pauliProjector_idem _))
    (advantage_pauliSystemRecord c)

/-- A record held by the system keeps branch distance one from the record of the opposite
eigenstates under every schedule. -/
theorem branchDistance_retained_pauliSystemRecord (s : Schedule) (c : Fin 2 → Fin 6) :
    branchDistance (retained qubitDephasing s (pauliSystemRecord c))
      (retained qubitDephasing s (pauliSystemRecord (pauliFlip c))) = 1 :=
  (branchDistance_retained_kronecker_rho qubitDephasing s _ _).trans
    (branchDistance_pauliSystemRecord c)

/-- The branch distance of a record held by the system from the record of the opposite
eigenstates, after the slice `logTwoSlice`, exceeds `alpha` times their branch distance
before it. By `marginal_pauliSystemRecord_ne` their system marginals differ. -/
theorem alpha_mul_branchDistance_pauliSystemRecord_lt (c : Fin 2 → Fin 6) :
    alpha [logTwoSlice] *
        branchDistance (pauliSystemRecord c) (pauliSystemRecord (pauliFlip c)) <
      branchDistance (retained qubitDephasing [logTwoSlice] (pauliSystemRecord c))
        (retained qubitDephasing [logTwoSlice] (pauliSystemRecord (pauliFlip c))) := by
  rw [branchDistance_retained_pauliSystemRecord, branchDistance_pauliSystemRecord,
    logTwo_coefficients.1]
  norm_num

end System

end SKEFTHawking.FiniteQubitPauliHistory
