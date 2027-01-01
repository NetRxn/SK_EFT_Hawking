import SKEFTHawking.QuantumNetwork.LogNegativity

/-!
# Log-negativity of the Choi state of a Pauli channel (Phase 6AK, Wave FU-7)

The repeaterless rate-*ceiling* `E_N(output) ≤ E_N(Choi)` needs the simulation of a channel use by
teleportation and is not treated in this file (see the end of this header). What is computed here in
closed form, for the teleportation-covariant Pauli class, is the (log-)negativity of the
**normalised Choi state** `Ω_Φ = (id ⊗ Φ)|Φ⁺⟩⟨Φ⁺|`. The log-negativity of the Choi state is an
entanglement measure of the channel; it is not its capacity. For dephasing with probability `p` it
exceeds the ceiling `1 - H2(p)` of `EntanglementEntropyCeiling.lean` for `0 < p < 1/2` and for
`1/2 < p < 1`, and is equal to it at `p = 0`, `1/2` and `1` (a remark, not proved in this file).

The single-qubit Pauli channel `Φ_p(ρ) = ∑ᵢ pᵢ σᵢ ρ σᵢ` has the Bell-diagonal Choi matrix
`J(Φ_p) = ∑ᵢ pᵢ Bᵢ` (`pauli_choiMatrix`), with each `Bᵢ` of trace `2`. Its **normalised** Choi
state is therefore `Ω_Φ = ½ J(Φ_p) = ∑ᵢ (pᵢ/2) Bᵢ = bellDiagState p`, the Bell-diagonal density
matrix whose negativity and log-negativity are computed in closed form in `BellNegativity.lean` and
`LogNegativity.lean`. So:

- `pauliChannelChoiState p = bellDiagState p` (the normalised Choi state is Bell-diagonal);
- the channel's Choi-state **negativity** is `N(Ω_Φ) = ½(∑ⱼ|μⱼ(p)| − 1)` with
  `μⱼ(p) = pⱼ − ½ yⱼ ∑ᵢ yᵢ pᵢ` (`bellPTeig`);
- the channel's Choi-state **log-negativity** (an entanglement measure, not a capacity) is
  `E_N(Ω_Φ) = log₂(∑ⱼ |μⱼ(p)|)`;
- worked instance: the **dephasing** channel `(1−γ, 0, 0, γ)` has `N(Ω_Φ) = ½|2γ−1|`, vanishing
  (entanglement-breaking Choi) exactly at the fully-dephasing point `γ = ½`.

This file does not prove a rate ceiling. The ceiling of this kind for Pauli channels, with the
relative entropy of entanglement in place of the log-negativity and with classical communication in
both directions, is proved in `EntanglementEntropyCeiling.lean` (`relEntEntanglement_channelUse_le`,
`AdaptiveReach.depolarizing_le`, `AdaptiveReach.dephasing_le`). It uses the teleportation argument
named above.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder

/-- The **normalised Choi state** of the single-qubit Pauli channel `Φ_p`: `Ω_Φ = ½ J(Φ_p)`. (The
unnormalised Choi matrix `J(Φ_p) = ∑ᵢ pᵢ Bᵢ` has trace `2`, so the `½` makes it a density
matrix.) -/
noncomputable def pauliChannelChoiState (p : Fin 4 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (2⁻¹ : ℂ) • choiMatrix (krausMap (pauliKraus p))

/-- **The normalised Pauli-channel Choi state is Bell-diagonal:** `Ω_Φ = bellDiagState p`. -/
theorem pauliChannelChoiState_eq_bellDiagState {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i) :
    pauliChannelChoiState p = bellDiagState p := by
  rw [pauliChannelChoiState, pauli_choiMatrix h0, bellDiagState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

/-- **Negativity of the Pauli-channel Choi state** in terms of the actual normalised Choi density
matrix: `N(Ω_Φ) = ½(‖Ω_Φ^Γ‖₁ − 1) = negativityBellDiag p`. -/
theorem pauliChannelChoi_negativity {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i) :
    (traceNorm (pt2 (pauliChannelChoiState p)) - 1) / 2 = negativityBellDiag p := by
  rw [pauliChannelChoiState_eq_bellDiagState h0, negativityBellDiag]

/-- **Log-negativity of the Pauli-channel Choi state** in closed form:
`E_N(Ω_Φ) = log₂(∑ⱼ |μⱼ(p)|)`, where `μⱼ(p) = pⱼ − ½ yⱼ ∑ᵢ yᵢ pᵢ` are the partial-transpose
eigenvalues. The log-negativity of the Choi state is an entanglement measure of the channel; it is
not its capacity. For dephasing it exceeds the ceiling `1 - H2(p)` of
`EntanglementEntropyCeiling.lean` strictly between `0`, `1/2` and `1`, where the two are equal. -/
theorem pauliChannelChoi_logNegativity_eq {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i) :
    logNegativity (pauliChannelChoiState p) = Real.logb 2 (∑ j, |bellPTeig p j|) := by
  rw [pauliChannelChoiState_eq_bellDiagState h0, logNegativity, traceNorm_pt2_bellDiagState]

/-- **PPT / separability criterion for the Pauli-channel Choi state:** the Choi state has zero
negativity (is PPT, hence — by the 2-qubit Horodecki theorem, cited — separable / the channel is
entanglement-breaking) exactly when all partial-transpose eigenvalues are nonnegative. -/
theorem pauliChannelChoi_separable_iff {p : Fin 4 → ℝ} (hsum : ∑ i, p i = 1) :
    negativityBellDiag p = 0 ↔ ∀ j, 0 ≤ bellPTeig p j :=
  ppt_bellDiagState_iff p hsum

/-- **Worked instance — the dephasing channel `(1−γ, 0, 0, γ)`:** its Choi-state negativity is
`N(Ω_Φ) = ½|2γ − 1|`. It vanishes (the Choi state becomes PPT / the channel entanglement-breaking)
exactly at the fully-dephasing point `γ = ½`. The log-negativity of the Choi state is an
entanglement measure of the channel; it is not its capacity. It exceeds the ceiling `1 - H2(γ)` of
`EntanglementEntropyCeiling.lean` strictly between `0`, `1/2` and `1`, where the two are equal. -/
theorem dephasingChoi_negativity (γ : ℝ) :
    negativityBellDiag ![1 - γ, 0, 0, γ] = |2 * γ - 1| / 2 := by
  have e0 : bellPTeig ![1 - γ, 0, 0, γ] 0 = 1 / 2 := by
    simp [bellPTeig, bellY, Fin.sum_univ_four]; ring
  have e1 : bellPTeig ![1 - γ, 0, 0, γ] 1 = (1 - 2 * γ) / 2 := by
    simp [bellPTeig, bellY, Fin.sum_univ_four]; ring
  have e2 : bellPTeig ![1 - γ, 0, 0, γ] 2 = (2 * γ - 1) / 2 := by
    simp [bellPTeig, bellY, Fin.sum_univ_four]; ring
  have e3 : bellPTeig ![1 - γ, 0, 0, γ] 3 = 1 / 2 := by
    simp [bellPTeig, bellY, Fin.sum_univ_four]; ring
  rw [negativityBellDiag_eq, Fin.sum_univ_four, e0, e1, e2, e3]
  have hb1 : |(1 - 2 * γ) / 2| = |2 * γ - 1| / 2 := by
    rw [abs_div, abs_sub_comm]; norm_num
  have hb2 : |(2 * γ - 1) / 2| = |2 * γ - 1| / 2 := by rw [abs_div]; norm_num
  rw [hb1, hb2, show |(1 / 2 : ℝ)| = 1 / 2 from by norm_num]
  ring

end SKEFTHawking.QuantumNetwork
