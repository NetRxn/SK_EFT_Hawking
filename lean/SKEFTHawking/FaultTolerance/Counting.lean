/-
Location counts and malignant-pair counts for the Steane [[7,1,3]] extended
rectangles.

What comes from the source (Aliferis–Gottesman–Preskill, arXiv:quant-ph/0504218v3,
§8.3) and what does not:

  - M_CNOT = 575: the CNOT 1-exRec has 575 locations, four 1-ECs of 142
    locations each and the 7 CNOT gates (stated before eq. 29).
  - A_CNOT = 35,235: the malignant-pair count of the CNOT exRec, stated after
    eq. (32), p. 36. `1/35235 = 2.838 × 10⁻⁵` is the threshold of the
    pair-only recursion. The source's bound uses two further constants:
    `A' ≈ 36,108`, which absorbs the cubic term with `B = C(575, 3) = 31,519,775`
    triples (eqs. 16–19, 30, 32), and `A'' ≈ (1.0111) A' ≈ 36,511`, which
    absorbs the ancilla-acceptance factor (eqs. 33–35). The published bound is
    `1/A'' ≥ 2.73 × 10⁻⁵`; see `AGP/PublishedRecursion.lean`.
  - M_prep = 240, M_meas = 240, M_gate1 = 295 and the counts
    A_prep = A_meas = A_gate1 = 16,000 are NOT taken from the source. They are
    placeholders that satisfy the well-formedness inequality
    `A ≤ C(M, 2)`, and no threshold statement in this tree depends on them: the
    threshold results use `A_CNOT` only, on the source's assertion that the
    CNOT rectangle dominates.

The count 35,235 is an external input: it is the result of the source's
enumeration and is not derived here.
-/

import Mathlib
import SKEFTHawking.FaultTolerance.Basic
import SKEFTHawking.FaultTolerance.StabilizerCode
import SKEFTHawking.FaultTolerance.ExRec
import SKEFTHawking.FaultTolerance.Malignant
import SKEFTHawking.FaultTolerance.SteaneCode

set_option autoImplicit false

namespace SKEFTHawking.FaultTolerance

/-! ## 1. Steane [[7,1,3]] ex-Rec location counts

The Steane CNOT ex-Rec consists of (in concatenated-Steane terms):
  1-EC ∘ 1-CNOT_L ∘ 1-EC
where 1-EC is a level-1 error-correction round and 1-CNOT_L is the transversal
CNOT on the Steane block. `M_CNOT = 575` is the source's count; the other three
location counts are placeholders (see the module header).
-/

/-- Steane CNOT extended rectangle. -/
def steaneCNOTExRec : ExRec :=
  { M := 575, M_pos := by decide }

/-- Steane preparation extended rectangle. -/
def steanePrepExRec : ExRec :=
  { M := 240, M_pos := by decide }

/-- Steane measurement extended rectangle. -/
def steaneMeasExRec : ExRec :=
  { M := 240, M_pos := by decide }

/-- Steane single-qubit gate (Hadamard) extended rectangle. -/
def steaneGate1ExRec : ExRec :=
  { M := 295, M_pos := by decide }

/-- The Steane gate ex-Recs as a bundle. -/
def steaneGateExRecs : GateExRecs steaneCode :=
  { cnot := steaneCNOTExRec
    gate1 := steaneGate1ExRec
    meas := steaneMeasExRec
    prep := steanePrepExRec }

/-! ## 2. Steane malignant-pair counts

`A_CNOT = 35,235` is the source's malignant-pair count for the CNOT rectangle.
The pair-only threshold `1/A_CNOT` exceeds `2.73 × 10⁻⁵` exactly when
`A_CNOT ≤ 36,630`. The other three counts are placeholders.
-/

/-- The Steane malignant-pair counts: the source's `A_CNOT = 35235`, and
placeholders for the other three rectangle types. -/
def steaneMalignancyCounts : MalignancyCounts steaneCode :=
  { A_CNOT  := 35235   -- AGP 2006 §8.3, stated after eq. (32)
    A_prep  := 16000
    A_meas  := 16000
    A_gate1 := 16000 }

/-- The number of pairs within the CNOT ex-Rec is `575.choose 2 = 165,025`.
    The A_CNOT count `35,235` is below this bound (verifying well-formedness). -/
theorem steaneMalignancyCounts_A_CNOT_le_choose_two :
    steaneMalignancyCounts.A_CNOT ≤ steaneCNOTExRec.M.choose 2 := by
  show 35235 ≤ (575 : ℕ).choose 2
  rw [Nat.choose_two_right]; decide

theorem steaneMalignancyCounts_A_prep_le_choose_two :
    steaneMalignancyCounts.A_prep ≤ steanePrepExRec.M.choose 2 := by
  show 16000 ≤ (240 : ℕ).choose 2
  rw [Nat.choose_two_right]; decide

theorem steaneMalignancyCounts_A_meas_le_choose_two :
    steaneMalignancyCounts.A_meas ≤ steaneMeasExRec.M.choose 2 := by
  show 16000 ≤ (240 : ℕ).choose 2
  rw [Nat.choose_two_right]; decide

theorem steaneMalignancyCounts_A_gate1_le_choose_two :
    steaneMalignancyCounts.A_gate1 ≤ steaneGate1ExRec.M.choose 2 := by
  show 16000 ≤ (295 : ℕ).choose 2
  rw [Nat.choose_two_right]; decide

/-! ## 3. Attestations for Steane

Only the CNOT attestation carries the source's count; the other three carry
placeholder counts. -/

/-- The Steane CNOT malignant-pair attestation. -/
def steaneCNOTAttestation : MalignantPairAttestation steaneCNOTExRec :=
  cnotAttestation steaneGateExRecs steaneMalignancyCounts
    steaneMalignancyCounts_A_CNOT_le_choose_two

/-- The Steane preparation malignant-pair attestation. -/
def steanePrepAttestation : MalignantPairAttestation steanePrepExRec :=
  prepAttestation steaneGateExRecs steaneMalignancyCounts
    steaneMalignancyCounts_A_prep_le_choose_two

/-- The Steane measurement malignant-pair attestation. -/
def steaneMeasAttestation : MalignantPairAttestation steaneMeasExRec :=
  measAttestation steaneGateExRecs steaneMalignancyCounts
    steaneMalignancyCounts_A_meas_le_choose_two

/-- The Steane Hadamard malignant-pair attestation. -/
def steaneGate1Attestation : MalignantPairAttestation steaneGate1ExRec :=
  gate1Attestation steaneGateExRecs steaneMalignancyCounts
    steaneMalignancyCounts_A_gate1_le_choose_two

/-! ## 4. The pair-only threshold bound

`1 / A_CNOT > 2.73 × 10⁻⁵`. This is the inverse pair count, the threshold of
the pair-only recursion. The published threshold is `1/36511`
(`AGP.steanePublishedThreshold_gt`). -/

/-- `1 / A_CNOT > 2.73 × 10⁻⁵`: the pair-only threshold for Steane [[7,1,3]]. -/
theorem agp_threshold_steane_bound :
    (1 : ℝ) / (steaneMalignancyCounts.A_CNOT : ℝ) > 2.73e-5 := by
  show (1 : ℝ) / (35235 : ℝ) > 2.73e-5
  norm_num

/-- A_CNOT is positive. -/
theorem steaneMalignancyCounts_A_CNOT_pos : 0 < steaneMalignancyCounts.A_CNOT := by
  show 0 < 35235
  decide

/-! ## 5. Module summary

Counting.lean: Steane [[7,1,3]] location counts and malignant-pair counts.

  - `steaneCNOTExRec` (M = 575), `steanePrepExRec` (M = 240),
    `steaneMeasExRec` (M = 240), `steaneGate1ExRec` (M = 295).
  - `steaneGateExRecs : GateExRecs steaneCode`.
  - `steaneMalignancyCounts : MalignancyCounts steaneCode` (A_CNOT = 35235).
  - 4 well-formedness lemmas: `*_le_choose_two`.
  - 4 attestations: `steaneCNOTAttestation`, `steanePrepAttestation`,
    `steaneMeasAttestation`, `steaneGate1Attestation`.
  - `agp_threshold_steane_bound`: `1 / A_CNOT > 2.73e-5` (pair-only threshold).
  - `steaneMalignancyCounts_A_CNOT_pos`.

Only `M_CNOT = 575` and `A_CNOT = 35235` are the source's values; the other
counts are placeholders (module header).

Consumed by `AGP/Threshold.lean`.

Zero sorry. Zero axioms.
-/

end SKEFTHawking.FaultTolerance
