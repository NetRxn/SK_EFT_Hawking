/-
# The rate of a `[[1152, 580]]` code against the two rate functions of depolarizing noise

Setting. A code stores `k` logical qubits in `n` physical qubits, and its rate is `k / n`. The
noise is depolarizing with the total error probability `p`: each of `X`, `Y`, `Z` with probability
`p/3`. `QuantumNetwork/HashingRates.lean` gives two functions of `p`, in bits:

* `hashing p = 1 - H₂(p) - p log₂ 3`, the hashing rate. Random codes reach every smaller rate
  (cited there, not proved).
* `ceiling p = 1 - H₂(p)`. For `p ≤ 1/2` no code exceeds it asymptotically. For
  generating entanglement this is `depolarizing_rate_le_ceiling` in
  `QuantumNetwork/EntanglementEntropyCeiling.lean`; the step from a code to entanglement is not
  formalized. Staying below it is a necessary condition and says nothing about success.

Results.

* `apmLdpc_quEraHarvard_rate_above_half`: `580/1152 > 1/2`.
* `exists_ceiling_level`: the rate `580/1152` is at most `ceiling p` exactly for `p ≤ p_c`, with
  `0.1088 < p_c < 0.1089`.
* `exists_hashing_level`: it is at most `hashing p` exactly for `p ≤ p_h`, with
  `0.0737 < p_h < 0.0738`.
* `hashing_lt_rate_lt_ceiling`: at `p = 0.10` the hashing rate is below `0.373` and hence below
  the rate of the code, which is below the ceiling. At this noise the hashing bound does not
  cover the rate, and the ceiling does not exclude it.

Limits. A rate is the only property of the code that enters. Nothing here says that this code, or
any decoder for it, works at any noise level. The distance of the code is not used. It is printed as
`≤ 12`, which is an upper bound on the distance and guarantees no corrected errors. The parameters
`[[1152, 580, ≤ 12]]` come from a strategy text of this project whose source has not been
identified. They are not in the parameter table of Komoto and Kasai. The rate of separate decoding
of the two error types and bounds on the fidelity of a finite code are not treated.

Reference for the hashing bound with this meaning of `p`: D. Komoto and K. Kasai, npj Quantum
Information 11, 154 (2025), arXiv:2412.21171, equation (32).
-/
import SKEFTHawking.FaultTolerance.Basic
import SKEFTHawking.QuantumNetwork.HashingRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace SKEFTHawking.FaultTolerance.APMLdpcHashingBound

open QuantumNetwork.HashingRates

/-! ## Codes and rates -/

/-- **The size of a quantum code**: `kLog` logical qubits in `nPhys` physical qubits. Only the two
numbers are recorded, neither the checks nor the distance. -/
structure ApmLdpcCode where
  /-- Number of physical qubits. -/
  nPhys : ℕ
  /-- Number of logical qubits. -/
  kLog : ℕ
  /-- There is a physical qubit. -/
  nPhys_pos : 0 < nPhys
  /-- There is a logical qubit. -/
  kLog_pos : 0 < kLog
  /-- There are at most as many logical as physical qubits. -/
  kLog_le_nPhys : kLog ≤ nPhys

/-- The rate `k / n`, as a rational number. -/
noncomputable def ApmLdpcCode.rate (c : ApmLdpcCode) : ℚ :=
  (c.kLog : ℚ) / (c.nPhys : ℚ)

/-- The code size `[[1152, 580]]`. The source of these numbers is open; see the header. -/
def quEraHarvardMITCode : ApmLdpcCode where
  nPhys := 1152
  kLog := 580
  nPhys_pos := by decide
  kLog_pos := by decide
  kLog_le_nPhys := by decide

/-- The rate `580/1152` in lowest terms. -/
theorem rate_quEraHarvard : ((quEraHarvardMITCode.rate : ℚ) : ℝ) = 145 / 288 := by
  norm_num [ApmLdpcCode.rate, quEraHarvardMITCode]

/-- The rate exceeds `1/2`. -/
def IsRateAboveHalf (c : ApmLdpcCode) : Prop :=
  (1 / 2 : ℚ) < c.rate

/-- The rate of the `[[1152, 580]]` code exceeds `1/2`. -/
theorem apmLdpc_quEraHarvard_rate_above_half :
    IsRateAboveHalf quEraHarvardMITCode := by
  unfold IsRateAboveHalf ApmLdpcCode.rate quEraHarvardMITCode
  norm_num

/-- The code size `[[2k, k]]`, of rate `1/2`. -/
def exactlyHalfRateCode (k : ℕ) (hk : 0 < k) : ApmLdpcCode where
  nPhys := 2 * k
  kLog := k
  nPhys_pos := by omega
  kLog_pos := hk
  kLog_le_nPhys := by omega

/-- A code of rate exactly `1/2` does not satisfy `IsRateAboveHalf`. -/
theorem exactlyHalfRateCode_not_above_half (k : ℕ) (hk : 0 < k) :
    ¬ IsRateAboveHalf (exactlyHalfRateCode k hk) := by
  unfold IsRateAboveHalf ApmLdpcCode.rate exactlyHalfRateCode
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have h_rate : (↑k : ℚ) / (↑(2 * k) : ℚ) = 1 / 2 := by
    push_cast
    field_simp
  rw [h_rate]
  exact lt_irrefl (1 / 2)

/-! ## The binary entropy in bits -/

/-- The binary entropy `H₂(p)` in bits. -/
noncomputable def H_2 (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- The ceiling of `HashingRates` is `1 - H₂(p)`. -/
theorem ceiling_eq_one_sub_H_2 (p : ℝ) : ceiling p = 1 - H_2 p := rfl

/-- `H₂(0) = 0`. -/
theorem H_2_zero : H_2 0 = 0 := by
  unfold H_2; simp [Real.binEntropy_zero]

/-- `H₂` is nonnegative on `[0, 1]`. -/
theorem H_2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ H_2 p := by
  unfold H_2
  have h1 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  exact div_nonneg (Real.binEntropy_nonneg hp0 hp1) h1.le

/-- `H₂(1/2) = 1`, the largest value. For depolarizing noise the entropy of the error is largest at
`p = 3/4`, not here. -/
theorem H_2_one_half : H_2 (1 / 2) = 1 := by
  unfold H_2
  have h1 : Real.binEntropy (1 / 2) = Real.log 2 := by
    have : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [this]; exact Real.binEntropy_two_inv
  rw [h1]
  exact div_self (Real.log_pos (by norm_num)).ne'

/-- `H₂(p) ≤ 1`. -/
theorem H_2_le_one (p : ℝ) : H_2 p ≤ 1 := by
  unfold H_2
  have h1 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_one h1]
  exact Real.binEntropy_le_log_two

/-! ## The ceiling: a necessary condition -/

/-- The rate of the code is at most `1 - H₂(p)`. By the converse cited in `HashingRates` this is
necessary for reliable storage by a family of codes of this rate when `p ≤ 1/2`. It is not
sufficient. -/
def RateLeCeiling (c : ApmLdpcCode) (p : ℝ) : Prop :=
  (c.rate : ℝ) ≤ ceiling p

/-- Without noise the ceiling is one and excludes no code. -/
theorem rateLeCeiling_zero (c : ApmLdpcCode) : RateLeCeiling c 0 := by
  rw [RateLeCeiling, ceiling_eq_one_sub_H_2, H_2_zero, sub_zero]
  unfold ApmLdpcCode.rate
  have h_pos : (0 : ℝ) < c.nPhys := by exact_mod_cast c.nPhys_pos
  push_cast
  rw [div_le_one h_pos]
  exact_mod_cast c.kLog_le_nPhys

/-- At `p = 1/2` the ceiling vanishes and excludes every code. -/
theorem not_rateLeCeiling_one_half (c : ApmLdpcCode) : ¬ RateLeCeiling c (1 / 2) := by
  have h1 : (0 : ℝ) < c.nPhys := by exact_mod_cast c.nPhys_pos
  have h2 : (0 : ℝ) < c.kLog := by exact_mod_cast c.kLog_pos
  rw [RateLeCeiling, ceiling_eq_zero_iff.2 rfl, not_le]
  unfold ApmLdpcCode.rate
  push_cast
  positivity

/-- **Where the ceiling excludes the rate `580/1152`.** On `[0, 1/2]` the rate is at most
`1 - H₂(p)` exactly up to one noise level, which lies between `0.1088` and `0.1089`. -/
theorem exists_ceiling_level : ∃ c ∈ Set.Ioo (1088 / 10000 : ℝ) (1089 / 10000),
    ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2), RateLeCeiling quEraHarvardMITCode p ↔ p ≤ c := by
  obtain ⟨⟨c, hc, -, h⟩, -⟩ := exists_crossings_at_rate
  refine ⟨c, hc, fun p hp => ?_⟩
  rw [RateLeCeiling, rate_quEraHarvard]
  exact h p hp

/-! ## The hashing rate -/

/-- **Up to where the hashing rate covers the rate `580/1152`.** On `[0, 1]` the rate is at most
`1 - H₂(p) - p log₂ 3` exactly up to one noise level, which lies between `0.0737` and `0.0738`.
This concerns random codes of this rate (see `HashingRates`), not the code itself. -/
theorem exists_hashing_level : ∃ c ∈ Set.Ioo (737 / 10000 : ℝ) (738 / 10000),
    ∀ p ∈ Set.Icc (0 : ℝ) 1, (quEraHarvardMITCode.rate : ℝ) ≤ hashing p ↔ p ≤ c := by
  obtain ⟨-, c, hc, -, h⟩ := exists_crossings_at_rate
  refine ⟨c, hc, fun p hp => ?_⟩
  rw [rate_quEraHarvard]
  exact h p hp

/-- **The noise level `p = 0.10`.** The hashing rate is below `0.373` and the rate of the code is
above it, so the code is not covered by the hashing bound. The ceiling, above `0.531`, does not
exclude the rate. -/
theorem hashing_lt_rate_lt_ceiling :
    hashing (1 / 10) < 373 / 1000 ∧ (373 / 1000 : ℝ) < quEraHarvardMITCode.rate ∧
      (quEraHarvardMITCode.rate : ℝ) < 531 / 1000 ∧ 531 / 1000 < ceiling (1 / 10) := by
  obtain ⟨⟨-, h1⟩, h2, -⟩ := rates_at_one_tenth
  rw [rate_quEraHarvard]
  refine ⟨by linarith, by norm_num, by norm_num, by linarith⟩

/-- **The noise level `p = 0.07`.** The rate `580/1152` is at most the hashing rate, so random codes
of this rate are covered by the hashing bound cited in `HashingRates`. -/
theorem quEraHarvard_rate_le_hashing : (quEraHarvardMITCode.rate : ℝ) ≤ hashing (7 / 100) := by
  obtain ⟨c, hc, h⟩ := exists_hashing_level
  exact (h _ ⟨by norm_num, by norm_num⟩).2 (by linarith [hc.1])

/-- The three comparisons of this file for the rate `580/1152`: it exceeds `1/2`, it is at most the
hashing rate at `p = 0.07`, and at `p = 0.10` it lies between the hashing rate and the ceiling. -/
theorem quEraHarvard_rate_comparisons :
    IsRateAboveHalf quEraHarvardMITCode ∧
    (quEraHarvardMITCode.rate : ℝ) ≤ hashing (7 / 100) ∧
    hashing (1 / 10) < quEraHarvardMITCode.rate ∧ RateLeCeiling quEraHarvardMITCode (1 / 10) := by
  obtain ⟨h1, h2, h3, h4⟩ := hashing_lt_rate_lt_ceiling
  exact ⟨apmLdpc_quEraHarvard_rate_above_half, quEraHarvard_rate_le_hashing, h1.trans h2,
    (h3.trans h4).le⟩

/-! ## Former names

Texts cite these names. `IsHashingBoundAchievableAt` and the two names about noise levels speak of
"achievable", but the condition is necessary only. `wave_6v_5_substantive_closure` is not a rename:
its statement has changed. It no longer contains the `[[2k, k]]` example, which is
`exactlyHalfRateCode_not_above_half`, or the comparison with `53/100`. -/

@[deprecated (since := "2027-01-01")] alias IsHashingBoundAchievableAt := RateLeCeiling

@[deprecated (since := "2027-01-01")]
alias apmLdpc_hashing_bound_at_zero_noise := rateLeCeiling_zero

@[deprecated (since := "2027-01-01")]
alias apmLdpc_quEraHarvard_not_achievable_at_one_half_noise := not_rateLeCeiling_one_half

@[deprecated (since := "2027-01-01")]
alias wave_6v_5_substantive_closure := quEraHarvard_rate_comparisons

end SKEFTHawking.FaultTolerance.APMLdpcHashingBound
