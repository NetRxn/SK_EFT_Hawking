import Mathlib.Tactic
import SKEFTHawking.QuantumNetwork.RepeaterChain

/-!
# Algebra of the qubit teleportation fidelity (Phase 6AC, Wave 3)

This file holds the algebra of the qubit formula `f_avg = (2F + 1) / 3` for the average
teleportation fidelity (M. Horodecki, P. Horodecki and R. Horodecki, Phys. Rev. A 60, 1888
(1999)). Here `F` is a real number, and

`teleportAvgFidelity F = F + (1 - F) / 3`

is a definition: no state, measurement or channel occurs in this file.

Where the content is proved:

* `TeleportationChannel.lean` derives the formula from the protocol. For every two-qubit density
  matrix `ρ` the protocol has average fidelity `teleportAvgFidelity F` with `F = ⟨Φ|ρ|Φ⟩`
  (`teleportFidelity_qubit`), and `(d F + 1) / (d + 1)` in dimension `d` (`teleportFidelity_eq`).
* `HaarPauli.lean` proves that the average of `⟨ψ|σ_z|ψ⟩²` over the Bloch sphere is `1/3`, the
  weight of `1 - F` in the definition.

The fully entangled fraction is the maximum of `⟨Φ|ρ|Φ⟩` over all maximally entangled states `Φ`.
The theorems named above are about the overlap with one fixed `Φ` and about one fixed protocol;
optimality over protocols is not proved.

Invariants: kernel-pure, zero sorry, zero project-local axioms, no `maxHeartbeats`.
-/

namespace SKEFTHawking.QuantumNetwork

/-- The expression `F + (1 - F) / 3`. It is the average fidelity of a Pauli channel in which the
identity has weight `F`: each nontrivial Pauli matrix contributes the average `1/3` of `⟨ψ|σ_k|ψ⟩²`
over the Bloch sphere (`haarPauliZSqAverage_eq` in `HaarPauli.lean`). The definition is an algebraic
expression; that the teleportation protocol with shared state `ρ` has this average fidelity for
`F = ⟨Φ|ρ|Φ⟩` is `teleportFidelity_qubit` in `TeleportationChannel.lean`. -/
noncomputable def teleportAvgFidelity (F : ℝ) : ℝ := F + (1 - F) / 3

/-- The expression is `(2F + 1)/3`, the form of Horodecki et al. -/
theorem teleportAvgFidelity_horodecki (F : ℝ) : teleportAvgFidelity F = (2 * F + 1) / 3 := by
  unfold teleportAvgFidelity; ring

/-- At `F = 1` the expression is `1`. For the protocol, `teleportMap_eq_id_iff` in
`TeleportationChannel.lean` shows that only the maximally entangled state gives the identity
channel. -/
theorem teleportAvgFidelity_one : teleportAvgFidelity 1 = 1 := by
  norm_num [teleportAvgFidelity]

/-- At `F = 1/2` the expression is `2/3`, the best average fidelity without entanglement
(S. Massar and S. Popescu, Phys. Rev. Lett. 74, 1259 (1995)). For the protocol with a separable
shared state the bound is `teleportFidelity_le_of_isSeparableState` in
`TeleportationChannel.lean`. -/
theorem teleportAvgFidelity_classical_at_half : teleportAvgFidelity (1 / 2) = 2 / 3 := by
  norm_num [teleportAvgFidelity]

/-- The expression is strictly increasing in `F`. -/
theorem teleportAvgFidelity_strictMono : StrictMono teleportAvgFidelity := by
  intro a b hab
  simp only [teleportAvgFidelity]
  linarith

/-- The expression exceeds `2/3` iff `F > 1/2`. The statement about the protocol is
`teleportFidelity_qubit_gt_iff` in `TeleportationChannel.lean`. -/
theorem teleport_beats_classical_iff (F : ℝ) : 2 / 3 < teleportAvgFidelity F ↔ 1 / 2 < F := by
  rw [← teleportAvgFidelity_classical_at_half, teleportAvgFidelity_strictMono.lt_iff_lt]

/-- **Threshold for the repeater chain.** With `F` replaced by the end-to-end fidelity of `k` Werner
links, the expression exceeds `2/3` iff the `k`-th power of the Werner parameter exceeds `1/3`. The
statement about the protocol with the corresponding isotropic state is
`teleportFidelity_repeaterChain_gt_iff` in `TeleportationChannel.lean`. -/
theorem teleport_useful_over_chain (F : ℝ) (k : ℕ) :
    2 / 3 < teleportAvgFidelity (endToEndFidelity F k) ↔ 1 / 3 < (wernerParam F) ^ k := by
  rw [teleport_beats_classical_iff, endToEnd_teleportation_useful]

end SKEFTHawking.QuantumNetwork
