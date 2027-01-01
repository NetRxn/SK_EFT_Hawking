/-
# Phase 6n Wave 2b (QCrooks-α) — Concrete Stage 2-3 substantive lift

The canonical 2-level Perarnau-Llobet counterexample, made concrete.

**Substrate.** The 2-dim Hilbert space ℂ² with computational basis {|0⟩, |1⟩}.
Hamiltonians:

  H_i = diag(0, 1) = !![0, 0; 0, 1]      -- energy levels 0, 1 in {|0⟩, |1⟩} basis
  H_f = σ_x        = !![0, 1; 1, 0]      -- eigenvalues ±1 in {|±⟩} basis

with U = identity (no nontrivial evolution). Two initial density matrices:

  ρ_+    = |+⟩⟨+| = !![1/2, 1/2; 1/2, 1/2]   -- maximally coherent superposition
  ρ_diag = diag(1/2, 1/2) = !![1/2, 0; 0, 1/2]   -- maximally mixed (TPM-projected ρ_+)

Both density matrices have the **same diagonal** (1/2, 1/2) in the H_i
eigenbasis. Therefore TPM (which projects ρ onto the H_i eigenbasis
*before* measuring energy) cannot distinguish them — `tpmAverage ρ_+ = tpmAverage ρ_diag`.

But the *true* average energy change differs because H_f does not commute
with H_i — H_f's off-diagonal elements pick up the coherences of ρ_+:

  trueAverage(ρ)      := Tr[H_f · ρ] − Tr[H_i · ρ]
  trueAverage(ρ_+)    = +1/2
  trueAverage(ρ_diag) = -1/2

So the true average disagrees with the TPM-derived average on ρ_+:

  trueAverage(ρ_+)   = +1/2
  tpmAverage(ρ_+)    = trueAverage(ρ_diag) = -1/2
  difference         = 1

**Content.**

  - The functions `trueAverage_perarnau` and `tpmAverage_perarnau` via
    `Matrix.trace`, and their values on ρ_+ and ρ_diag
    (`trueAverage_ρ_plus`, `trueAverage_ρ_diag`, `tpmAverage_ρ_plus`,
    `perarnau_llobet_disagreement`). These are the example.
  - `perarnau_arithmetic_check_real`: the parametric statement
    `perarnau_llobet_no_go_parametric` at constant functions with these
    two values. It says that -1/2 and 1/2 differ. It contains no
    measurement and is not the no-go theorem.

**The no-go theorem** is `WorkMeasurement.exists_iff_commute` in
`QuantumCrooks/WorkMeasurementNoGo.lean`: a state-independent measurement of
work with the two-point law on diagonal states and the right mean on all
states exists exactly when the final Hamiltonian, seen at the start,
commutes with H_i. `WorkMeasurement.qubit_noGo` applies it to the
Hamiltonians of this file.

References:
- Perarnau-Llobet et al., PRL 118, 070601 (2017),
  doi:10.1103/PhysRevLett.118.070601 — the canonical 2-level setup
- Phase 6n DR Appendix §5.A item 5
- temporary/working-docs/phase6n/wave_2b_QCrooks_stage1.md
-/
import SKEFTHawking.QuantumCrooks.Setup
import SKEFTHawking.QuantumCrooks.PerarnauLlobet
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

namespace SKEFTHawking.QuantumCrooks

open Matrix

/-! ## The canonical 2-level Perarnau-Llobet substrate. -/

/-- The maximally coherent superposition state ρ_+ = |+⟩⟨+|, where
|+⟩ = (|0⟩ + |1⟩)/√2. Off-diagonal elements 1/2 encode the coherence
between |0⟩ and |1⟩ in the H_i eigenbasis. -/
noncomputable def ρ_plus : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 1/2; 1/2, 1/2]

/-- The maximally mixed state ρ_diag = (1/2)|0⟩⟨0| + (1/2)|1⟩⟨1|. This is
the TPM projection of ρ_+ onto the H_i = diag(0,1) eigenbasis — both
states have the same H_i-diagonal but ρ_+ has nontrivial coherences. -/
noncomputable def ρ_diag : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 0; 0, 1/2]

/-- The initial Hamiltonian H_i = diag(0, 1) — energy levels 0 (state
|0⟩) and 1 (state |1⟩) in the computational basis. -/
def H_i_perarnau : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]

/-- The final Hamiltonian H_f = σ_x = !![0, 1; 1, 0] — Pauli X. Its
eigenvalues are ±1, in eigenbasis {|+⟩, |−⟩}. Crucially, H_f does NOT
commute with H_i (they share no common eigenbasis), so tracing
H_f against ρ picks up the off-diagonal coherences of ρ. -/
def H_f_perarnau : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-! ## The substantive average-energy functionals. -/

/--
**The "true" average energy change for the Perarnau-Llobet 2-level
protocol** with U = identity:

  trueAverage(ρ) := Tr[H_f · ρ] − Tr[H_i · ρ]

This is the substantive `Tr[H_f U ρ U†] − Tr[H_i ρ]` form specialized
to U = identity. It captures the actual quantum-mechanical average energy
change for ANY initial state ρ (including coherent ones). -/
noncomputable def trueAverage_perarnau (ρ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (H_f_perarnau * ρ).trace - (H_i_perarnau * ρ).trace

/--
**The TPM-derived average energy change for the Perarnau-Llobet 2-level
protocol.**

TPM (two-point measurement) projects ρ onto the H_i eigenbasis BEFORE
measuring energy, so its computed average uses only the diagonal of ρ
in the H_i basis. For our setup (H_i diagonal in computational basis),
the TPM-projection of ρ is `Matrix.diagonal (fun i => ρ i i)`.

So: `tpmAverage(ρ) := trueAverage(diag-projection of ρ)`. -/
noncomputable def tpmAverage_perarnau (ρ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  trueAverage_perarnau (Matrix.diagonal (fun i => ρ i i))

/-! ## Concrete numerical identities (proved via direct matrix computation). -/

/-- The TPM projection of ρ_+ equals ρ_diag — they share their H_i-diagonal
(1/2, 1/2). This is the load-bearing structural fact: TPM cannot
distinguish ρ_+ from ρ_diag because they have the same diagonal. -/
theorem ρ_plus_diag_projection :
    Matrix.diagonal (fun i => ρ_plus i i) = ρ_diag := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, ρ_plus, ρ_diag]

/-- `trueAverage_perarnau ρ_+ = +1/2` — the substantive content of
"H_f picks up the off-diagonal coherences of ρ_+ via Tr[H_f · ρ_+]". -/
theorem trueAverage_ρ_plus : trueAverage_perarnau ρ_plus = 1/2 := by
  simp [trueAverage_perarnau, H_f_perarnau, H_i_perarnau, ρ_plus,
        Matrix.trace, Fin.sum_univ_two]

/-- `trueAverage_perarnau ρ_diag = -1/2` — the energy change for a
maximally mixed state under our H_i, H_f. -/
theorem trueAverage_ρ_diag : trueAverage_perarnau ρ_diag = -1/2 := by
  simp [trueAverage_perarnau, H_f_perarnau, H_i_perarnau, ρ_diag,
        Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- `tpmAverage_perarnau ρ_+ = -1/2` — TPM averages over ρ_+ give the
same answer as for ρ_diag, because TPM projects coherences away first. -/
theorem tpmAverage_ρ_plus : tpmAverage_perarnau ρ_plus = -1/2 := by
  rw [tpmAverage_perarnau, ρ_plus_diag_projection]
  exact trueAverage_ρ_diag

/-! ## The disagreement witness. -/

/--
**The Perarnau-Llobet disagreement witness.**

Substantive content: `trueAverage_perarnau ρ_+ = +1/2` while
`tpmAverage_perarnau ρ_+ = -1/2`. They differ by `+1`. This is the
load-bearing physics content of the Perarnau-Llobet no-go: the true
average energy change of a coherent state disagrees with the TPM-derived
average, because TPM projects coherences away before computing work. -/
theorem perarnau_llobet_disagreement :
    trueAverage_perarnau ρ_plus ≠ tpmAverage_perarnau ρ_plus := by
  rw [trueAverage_ρ_plus, tpmAverage_ρ_plus]
  norm_num

/-! ## Specialization to the parametric framework. -/

/--
**The constant function −1/2**, the value `tpmAverage_perarnau ρ_plus`, at
every distribution. It does not depend on its argument, so it is not the
first moment of a distribution. -/
noncomputable def perarnau_firstMoment : WorkDistribution → ℝ :=
  fun _ => tpmAverage_perarnau ρ_plus

/-- The constant function 1/2, the value `trueAverage_perarnau ρ_plus`, at every β. -/
noncomputable def perarnau_trueAverage : ℝ → ℝ :=
  fun _ => trueAverage_perarnau ρ_plus

/-- The zero distribution at every β. It has no mass and is not the two-point law of the
protocol; the value is not used in the proofs below. -/
noncomputable def perarnau_canonicalTPM : ℝ → WorkDistribution :=
  fun _ => WorkDistribution.zero

/-- The h_disagree witness specialized to the Perarnau-Llobet substrate.
At every β, `perarnau_trueAverage β = +1/2 ≠ -1/2 = perarnau_firstMoment
(perarnau_canonicalTPM β)`. -/
theorem perarnau_h_disagree :
    ∃ β : ℝ, perarnau_trueAverage β ≠ perarnau_firstMoment (perarnau_canonicalTPM β) := by
  refine ⟨0, ?_⟩
  unfold perarnau_trueAverage perarnau_firstMoment
  rw [trueAverage_ρ_plus, tpmAverage_ρ_plus]
  norm_num

/-! ## The parametric statement at these values. -/

/--
**Arithmetic check, not a no-go theorem.**

`perarnau_llobet_no_go_parametric` at the constant functions
`perarnau_firstMoment = -1/2` and `perarnau_trueAverage = 1/2`. The first
condition reads `-1/2 = 1/2` for every `MS`, so it fails alone, and the
condition on two-point measurements is not needed. The statement about
measurements is `WorkMeasurement.exists_iff_commute`, with this protocol as
the example `WorkMeasurement.qubit_noGo`. -/
theorem perarnau_arithmetic_check_real :
    ¬ ∃ MS : MeasurementScheme,
      ReproducesAverageEnergy MS perarnau_firstMoment perarnau_trueAverage ∧
      RecoversTPMOnDiagonal MS perarnau_canonicalTPM :=
  perarnau_llobet_no_go_parametric perarnau_h_disagree

@[deprecated perarnau_arithmetic_check_real (since := "2027-01-01")]
alias perarnau_llobet_no_go_quantum := perarnau_arithmetic_check_real

end SKEFTHawking.QuantumCrooks
