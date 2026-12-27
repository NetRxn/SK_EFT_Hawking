/-
SK_EFT_Hawking Phase 6p Wave 1b.3: AGP Concatenated-Steane Threshold Theorem

The closed form of the PAIR-ONLY recursion `ε_{L+1} = A · ε_L²` for the
concatenated Steane [[7,1,3]] code, with `A = A_CNOT = 35,235` malignant pairs.

Headline result:

  agp_threshold_steane :
    the sequence defined by the pair-only recursion from a rate ε satisfies
       A_CNOT · εL L ≤ (A_CNOT · ε)^(2^L),
    so it decays double-exponentially in L when ε < 1 / A_CNOT.

Scope. This module is about a sequence of real numbers. `1 / A_CNOT`
(`steaneAGPThreshold`) is the threshold of the pair-only recursion. It is NOT
the published threshold of the source: the source's recursion has a cubic term
(eq. 16) and an ancilla-acceptance factor (eqs. 33–35), which raise the
constant to `A'' = 36,511`. The published bound `1/36511 > 2.73 × 10⁻⁵` and
the recursion with both corrections are in `AGP/PublishedRecursion.lean`; the
derivation of the recursion from local stochastic noise is in
`LocalStochastic.lean`.

Relation to existing libraries:
  - Coq SQIR / QWIRE / CoqQ / Coq-QECC, Chen-Liu-Fang CAV 2025,
    Huang-Zhou-Fang-Zhao-Ying PLDI 2025: stabilizer / Hoare-logic /
    single-level FT content; no threshold theorem.
  - Isabelle/HOL AFP 2023 concentration; QHLProver; CHSH/Tsirelson 2024:
    concentration-inequality substrate present; no connected threshold.
  - Lean-QuantumInfo (Oct 2025, arXiv:2510.08672): capacity-side primitives;
    no ε-thresholding.

Primary source: Aliferis-Gottesman-Preskill 2006, arXiv:quant-ph/0504218
                (Quantum Inf. Comput. 6, 97–165).
-/

import Mathlib
import SKEFTHawking.FaultTolerance.Basic
import SKEFTHawking.FaultTolerance.NoiseModel
import SKEFTHawking.FaultTolerance.StabilizerCode
import SKEFTHawking.FaultTolerance.SteaneCode
import SKEFTHawking.FaultTolerance.ExRec
import SKEFTHawking.FaultTolerance.Malignant
import SKEFTHawking.FaultTolerance.Counting
import SKEFTHawking.FaultTolerance.Chernoff
import SKEFTHawking.FaultTolerance.DoubleExp
import SKEFTHawking.FaultTolerance.Concatenation

set_option autoImplicit false

namespace SKEFTHawking.FaultTolerance.AGP

open SKEFTHawking.FaultTolerance

/-! ## 1. The pair-only threshold

The threshold of the pair-only recursion is the inverse of the malignant-pair
count: `1 / A_CNOT = 1/35235`. It exceeds `2.73 × 10⁻⁵`, and it exceeds the
published threshold `1/36511` (`AGP.steanePublishedThreshold_lt_pairOnly`).
-/

/-- The threshold of the pair-only recursion for a malignant-pair count `A`. -/
noncomputable def agpThreshold (A : ℕ) : ℝ := 1 / (A : ℝ)

/-- The Steane [[7,1,3]] pair-only threshold `1/35235`: the inverse of the
malignant-pair count of the CNOT rectangle. This is not the published bound,
which is `steanePublishedThreshold = 1/36511` in `AGP/PublishedRecursion.lean`. -/
noncomputable def steaneAGPThreshold : ℝ :=
  agpThreshold steaneMalignancyCounts.A_CNOT

/-- The pair-only threshold exceeds `2.73 × 10⁻⁵`. -/
theorem steaneAGPThreshold_gt :
    steaneAGPThreshold > 2.73e-5 := by
  unfold steaneAGPThreshold agpThreshold
  show (1 : ℝ) / (steaneMalignancyCounts.A_CNOT : ℝ) > 2.73e-5
  exact agp_threshold_steane_bound

/-- The Steane AGP threshold is positive. -/
theorem steaneAGPThreshold_pos : 0 < steaneAGPThreshold := by
  have : (0 : ℝ) < 2.73e-5 := by norm_num
  linarith [steaneAGPThreshold_gt]

/-- The Steane AGP threshold is at most 1 (in fact much less). -/
theorem steaneAGPThreshold_le_one : steaneAGPThreshold ≤ 1 := by
  unfold steaneAGPThreshold agpThreshold
  have h_A_pos : (0 : ℝ) < (steaneMalignancyCounts.A_CNOT : ℝ) := by
    have := steaneMalignancyCounts_A_CNOT_pos
    exact_mod_cast this
  have h_A_ge_one : (1 : ℝ) ≤ (steaneMalignancyCounts.A_CNOT : ℝ) := by
    show (1 : ℝ) ≤ (35235 : ℝ)
    norm_num
  rw [div_le_one h_A_pos]
  exact h_A_ge_one

/-! ## 2. The headline AGP threshold theorem for Steane [[7,1,3]]

For per-location failure rate ε satisfying `A_CNOT · ε < 1` (equivalently
`ε < ε₀ = 1 / A_CNOT`), the concatenated-Steane level-L logical error rate
satisfies the closed-form double-exponential bound from `Concatenation.lean` ∘
`DoubleExp.lean`.
-/

/-- **Closed form of the pair-only recursion at the Steane count.**

For `0 ≤ ε`, the sequence `εL` defined by `εL (L+1) = A_CNOT · (εL L)²` from
`εL 0 = ε` satisfies
    `A_CNOT · εL L ≤ (A_CNOT · ε)^(2^L)`.
This is a statement about that sequence. That a failure probability obeys the
recursion is `levelFailure_le_agpSeq` (pair-only, under its hypotheses) and
`steane_localStoch_failure_double_exp` (pairs and triples, from local
stochastic noise). -/
theorem agp_threshold_steane (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ L, (steaneMalignancyCounts.A_CNOT : ℝ) * agpLevelSequence
        (steaneMalignancyCounts.A_CNOT : ℝ) ε L ≤
      ((steaneMalignancyCounts.A_CNOT : ℝ) * ε) ^ (2 ^ L) := by
  apply agpLevelSequence_double_exp_bound
  · exact Nat.cast_nonneg _
  · exact hε

/-- **Below-threshold strict bound.** If the per-location rate is strictly
    below the AGP threshold `ε₀ = 1 / A_CNOT`, then for every level `L ≥ 1`,
    the rescaled logical-error rate is strictly less than 1, i.e., the
    logical error rate stays below the threshold inverse-A.

    This is the AGP threshold theorem in the "useful" form: under-threshold
    physical rates suppress logical errors arbitrarily by concatenation. -/
theorem agp_threshold_steane_strict (ε : ℝ) (hε : 0 ≤ ε)
    (h_below : ε < steaneAGPThreshold) :
    ∀ L, 1 ≤ L →
      (steaneMalignancyCounts.A_CNOT : ℝ) * agpLevelSequence
        (steaneMalignancyCounts.A_CNOT : ℝ) ε L < 1 := by
  apply agpLevelSequence_below_threshold
  · exact Nat.cast_nonneg _
  · exact hε
  -- A · ε < 1 from ε < 1/A
  · have h_A_pos : (0 : ℝ) < (steaneMalignancyCounts.A_CNOT : ℝ) := by
      have := steaneMalignancyCounts_A_CNOT_pos
      exact_mod_cast this
    have h_below' : ε < 1 / (steaneMalignancyCounts.A_CNOT : ℝ) := h_below
    rw [lt_div_iff₀ h_A_pos] at h_below'
    linarith

/-! ## 3. Numerical certificate

The pair-only threshold `1/35235` exceeds `2.73 × 10⁻⁵`. -/

/-- **Numerical certificate for the pair-only threshold.** `1/35235` is
    greater than `2.73 × 10⁻⁵` and at most `1`. The certificate for the
    published threshold `1/36511` is `steanePublishedThreshold_gt`. -/
theorem agp_threshold_steane_numerical :
    steaneAGPThreshold > 2.73e-5 ∧ steaneAGPThreshold ≤ 1 :=
  ⟨steaneAGPThreshold_gt, steaneAGPThreshold_le_one⟩

/-! ## 4. Module summary

AGP/Threshold.lean: the AGP concatenated-Steane threshold theorem.

  - `agpThreshold A := 1 / A` — the pair-only threshold for pair count `A`.
  - `steaneAGPThreshold` — the Steane [[7,1,3]] pair-only threshold `1/35235`.
  - `steaneAGPThreshold_gt` — `> 2.73 × 10⁻⁵`.
  - `steaneAGPThreshold_pos`, `steaneAGPThreshold_le_one`.
  - **`agp_threshold_steane`** — the headline theorem (closed-form bound).
  - **`agp_threshold_steane_strict`** — the strict below-threshold form.
  - **`agp_threshold_steane_numerical`** — numerical certificate.

These are statements about the pair-only recursion sequence. The published
recursion and threshold are in `AGP/PublishedRecursion.lean`.

Zero sorry. Zero axioms.
-/

end SKEFTHawking.FaultTolerance.AGP
