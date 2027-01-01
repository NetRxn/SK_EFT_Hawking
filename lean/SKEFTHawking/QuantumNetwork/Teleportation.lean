import Mathlib.Tactic
import SKEFTHawking.QuantumNetwork.RepeaterChain

/-!
# Horodecki teleportation fidelity over a shared resource (Phase 6AC, Wave 3)

This file holds the algebra of the qubit formula `f_avg = (2F + 1) / 3` for the average
teleportation fidelity (M. Horodecki, P. Horodecki and R. Horodecki, Phys. Rev. A 60, 1888
(1999)). Here `F` is a real number, and

`teleportAvgFidelity F c = F + (1 - F) c`

is a definition: no state, measurement or channel occurs in this file. The constant `c` enters
through the hypothesis `HaarPauliConstant c`, that is `c = 1/3`, in the theorems that use its value.

Where the content is proved:

* `TeleportationChannel.lean` derives the formula from the protocol. For every two-qubit density
  matrix `ρ` the protocol has average fidelity `teleportAvgFidelity F (1/3)` with `F = ⟨Φ|ρ|Φ⟩`
  (`teleportFidelity_qubit`), and `(d F + 1) / (d + 1)` in dimension `d` (`teleportFidelity_eq`).
* `HaarPauli.lean` proves that the average of `⟨ψ|σ_z|ψ⟩²` over the Bloch sphere is `1/3`.

The fully entangled fraction is the maximum of `⟨Φ|ρ|Φ⟩` over all maximally entangled states `Φ`.
The theorems named above are about the overlap with one fixed `Φ` and about one fixed protocol;
optimality over protocols is not proved.

Invariants: kernel-pure, zero sorry, zero project-local axioms, no `maxHeartbeats`.
-/

namespace SKEFTHawking.QuantumNetwork

/-- The statement `c = 1/3`, the value of the average of `⟨ψ|σ_k|ψ⟩²` over the Bloch sphere. That
the average has this value is proved in `HaarPauli.lean`
(`haarPauliConstant_haarPauliZSqAverage`). -/
def HaarPauliConstant (c : ℝ) : Prop := c = 1 / 3

/-- The expression `F + (1 - F) c`. It is the average fidelity of a Pauli channel in which the
identity has weight `F` and each nontrivial Pauli matrix contributes the average `c`. The definition
is an algebraic expression; that the teleportation protocol with shared state `ρ` has this average
fidelity for `F = ⟨Φ|ρ|Φ⟩` and `c = 1/3` is `teleportFidelity_qubit` in
`TeleportationChannel.lean`. -/
noncomputable def teleportAvgFidelity (F c : ℝ) : ℝ := F + (1 - F) * c

/-- For `c = 1/3` the expression is `(2F + 1)/3`, the form of Horodecki et al. -/
theorem teleportAvgFidelity_horodecki (F : ℝ) {c : ℝ} (hc : HaarPauliConstant c) :
    teleportAvgFidelity F c = (2 * F + 1) / 3 := by
  unfold teleportAvgFidelity HaarPauliConstant at *
  rw [hc]; ring

/-- At `F = 1` the expression is `1` for every `c`. For the protocol, `teleportMap_eq_id_iff` in
`TeleportationChannel.lean` shows that only the maximally entangled state gives the identity
channel. -/
theorem teleportAvgFidelity_one (c : ℝ) : teleportAvgFidelity 1 c = 1 := by
  unfold teleportAvgFidelity; ring

/-- At `F = 1/2` the expression is `2/3`, the best average fidelity without entanglement
(S. Massar and S. Popescu, Phys. Rev. Lett. 74, 1259 (1995)). For the protocol with a separable
shared state the bound is `teleportFidelity_le_of_isSeparableState` in
`TeleportationChannel.lean`. -/
theorem teleportAvgFidelity_classical_at_half {c : ℝ} (hc : HaarPauliConstant c) :
    teleportAvgFidelity (1 / 2) c = 2 / 3 := by
  unfold teleportAvgFidelity HaarPauliConstant at *
  rw [hc]; norm_num

/-- For `c = 1/3` the expression is strictly increasing in `F`. -/
theorem teleportAvgFidelity_strictMono {c : ℝ} (hc : HaarPauliConstant c) :
    StrictMono (fun F => teleportAvgFidelity F c) := by
  unfold HaarPauliConstant at hc
  intro a b hab
  simp only [teleportAvgFidelity]
  rw [hc]; linarith

/-- For `c = 1/3` the expression exceeds `2/3` iff `F > 1/2`. The statement about the protocol is
`teleportFidelity_qubit_gt_iff` in `TeleportationChannel.lean`. -/
theorem teleport_beats_classical_iff (F : ℝ) {c : ℝ} (hc : HaarPauliConstant c) :
    2 / 3 < teleportAvgFidelity F c ↔ 1 / 2 < F := by
  unfold teleportAvgFidelity HaarPauliConstant at *
  rw [hc]; constructor <;> intro h <;> linarith

/-- **Threshold for the repeater chain.** With `F` replaced by the end-to-end fidelity of `k` Werner
links, the expression exceeds `2/3` iff the `k`-th power of the Werner parameter exceeds `1/3`. That
the expression is the average fidelity of the protocol with the corresponding isotropic state is
`teleportFidelity_repeaterChain` in `TeleportationChannel.lean`. -/
theorem teleport_useful_over_chain (F : ℝ) (k : ℕ) {c : ℝ} (hc : HaarPauliConstant c) :
    2 / 3 < teleportAvgFidelity (endToEndFidelity F k) c ↔ 1 / 3 < (wernerParam F) ^ k := by
  rw [teleport_beats_classical_iff _ hc, endToEnd_teleportation_useful]

end SKEFTHawking.QuantumNetwork
