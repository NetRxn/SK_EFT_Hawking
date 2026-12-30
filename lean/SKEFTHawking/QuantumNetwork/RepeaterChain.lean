import Mathlib.Tactic
import SKEFTHawking.QuantumNetwork.Envelope

/-!
# Repeater-chain breadth: BDCZ nesting, usefulness threshold, QBER (Phase 6AB, Wave 4)

Builds on the Werner-iterated end-to-end fidelity (Phase 6AA `endToEndFidelity`):

- the **BDCZ nesting-doubling** identity (a length-`2m` chain = two length-`m`
  segments swapped — the doubling recursion of nested-purification repeaters);
- the **teleportation-usefulness threshold** `F_e2e > 1/2` (Horodecki: teleportation
  fidelity `> 2/3`), characterized exactly by the `k`-fold Werner parameter;
- the **per-basis Werner QBER** `2(1 − F_e2e)/3` and its monotone growth with chain length,
  the secret-key-rate-relevant degradation.

For a singlet target, equal raw outcomes are errors. Two triplets contribute in
each basis (see `endToEndQBER_eq_bell_errors` in BellNegativity). The threshold
`QBER < q` is equivalent to `F_e2e > 1 − 3q/2`.

Invariants (Phase 6AB): kernel-pure, zero sorry, no project-local axioms,
no `maxHeartbeats`.
-/

namespace SKEFTHawking.QuantumNetwork

/-- **BDCZ nesting-doubling:** a length-`2m` swap chain equals two length-`m`
segments swapped — the doubling recursion underlying nested-purification repeaters. -/
theorem endToEndFidelity_nest_double (F : ℝ) (m : ℕ) :
    endToEndFidelity F (2 * m)
      = wernerSwapFidelity (endToEndFidelity F m) (endToEndFidelity F m) := by
  apply wernerParam_injective
  rw [wernerParam_swap, endToEndFidelity_param, endToEndFidelity_param, two_mul, pow_add]

/-- **Teleportation-usefulness threshold.** The end-to-end chain beats the classical
fidelity bound (`F_e2e > 1/2`, i.e. average teleportation fidelity `> 2/3`, Horodecki)
iff the `k`-fold Werner parameter exceeds `1/3`. -/
theorem endToEnd_teleportation_useful (F : ℝ) (k : ℕ) :
    1 / 2 < endToEndFidelity F k ↔ 1 / 3 < (wernerParam F) ^ k := by
  unfold endToEndFidelity
  constructor <;> intro h <;> linarith

/-- Per-basis bit-error probability of the Werner state after `k` links. -/
noncomputable def endToEndQBER (F : ℝ) (k : ℕ) : ℝ :=
  2 * (1 - endToEndFidelity F k) / 3

/-- The empty chain has zero error, as does a chain of perfect links. -/
theorem endToEndQBER_param (F : ℝ) (k : ℕ) :
    endToEndQBER F k = (1 - (wernerParam F) ^ k) / 2 := by
  unfold endToEndQBER endToEndFidelity
  ring

/-- QBER stays in `[0, 1/2]` over the physical per-link range. -/
theorem endToEndQBER_mem (F : ℝ) (k : ℕ) (hlo : 1 / 4 ≤ F) (hhi : F ≤ 1) :
    0 ≤ endToEndQBER F k ∧ endToEndQBER F k ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := swapChain_fidelity_envelope F k hlo hhi
  unfold endToEndQBER
  constructor <;> linarith

/-- Per-basis error is nondecreasing in the number of identical links. -/
theorem endToEndQBER_monotone_length (F : ℝ) (hlo : 1 / 4 ≤ F) (hhi : F ≤ 1) {k k' : ℕ}
    (h : k ≤ k') : endToEndQBER F k ≤ endToEndQBER F k' := by
  have := endToEndFidelity_antitone_length F hlo hhi h
  unfold endToEndQBER
  linarith

end SKEFTHawking.QuantumNetwork
