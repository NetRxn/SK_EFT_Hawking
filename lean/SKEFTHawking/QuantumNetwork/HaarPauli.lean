import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import SKEFTHawking.QuantumNetwork.Teleportation

/-!
# The Haar–Pauli quadratic integral (Phase 6AD / Bucket 3.1)

This module proves the value

`∫_{S²} (⟨ψ|σ_z|ψ⟩)² dμ = 1/3`,

which is the weight `1/3` in the expression `teleportAvgFidelity F = F + (1 - F) / 3` of
`Teleportation.lean`. It is the integral that occurs in the derivation of the qubit teleportation
fidelity by M. Horodecki, P. Horodecki and R. Horodecki, Phys. Rev. A 60, 1888 (1999).

The last three theorems are algebra about the expression `F + (1 - F) c` with this integral as
`c`. No state or protocol occurs in them. The theorem about the teleportation protocol, for every
two-qubit density matrix, is `teleportFidelity_qubit` in `TeleportationChannel.lean`, which does
not use the Bloch integral of this file.

We work in the Bloch picture (consistent with the substrate's real-parameter
discipline — no density matrices). For the Bloch-parameterized pure qubit
`|ψ(θ,φ)⟩ = (cos(θ/2), e^{iφ} sin(θ/2))`, the Pauli-`z` expectation is the Bloch
`z`-coordinate `⟨ψ|σ_z|ψ⟩ = cos θ` (`pauliExpZ_blochKet`), so the Haar (uniform
solid-angle) average of its square is the normalized spherical integral
`(1/4π)∫₀^{2π}∫₀^π cos²θ · sin θ \,dθ\,dφ = 1/3` (`haarPauliBlochAverage_eq`).
By the isotropy of the sphere the same value holds for `σ_x` and `σ_y`; only `σ_z` is proved here.

Invariants: kernel-pure, zero sorry, zero project-local axioms, no `maxHeartbeats`.
-/

namespace SKEFTHawking.QuantumNetwork

open Real intervalIntegral

/-- `∫₀^π cos²θ · sin θ dθ = 2/3` (antiderivative `−cos³θ/3`, FTC). -/
theorem cosSq_mul_sin_integral :
    ∫ θ in (0:ℝ)..π, (Real.cos θ) ^ 2 * Real.sin θ = 2 / 3 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0:ℝ) π,
      HasDerivAt (fun θ => -(Real.cos θ ^ 3) / 3) ((Real.cos θ) ^ 2 * Real.sin θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ => Real.cos θ ^ 3)
        (3 * Real.cos θ ^ 2 * (-Real.sin θ)) θ := by
      exact ((Real.hasDerivAt_cos θ).pow 3).congr_deriv (by ring)
    have h2 := (h1.neg).div_const 3
    exact h2.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun θ => (Real.cos θ) ^ 2 * Real.sin θ)
      MeasureTheory.volume 0 π :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [Real.cos_pi, Real.cos_zero]

/-- Bloch-parameterized pure qubit `|ψ(θ,φ)⟩ = (cos(θ/2), e^{iφ} sin(θ/2))`. -/
noncomputable def blochKet (θ φ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (θ / 2) : ℂ), Complex.exp (φ * Complex.I) * (Real.sin (θ / 2) : ℂ)]

/-- The Pauli-`z` matrix `diag(1, -1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Pauli-`z` expectation value `⟨ψ|σ_z|ψ⟩`. -/
noncomputable def pauliExpZ (ψ : Fin 2 → ℂ) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (ψ i) * pauliZ i j * ψ j

/-- **`⟨ψ|σ_z|ψ⟩ = cos θ`** for the Bloch-parameterized pure qubit: the Pauli-`z`
expectation is exactly the Bloch `z`-coordinate. (Steps 1–3/5 of the Horodecki proof —
the elementary, non-analytic part.) -/
theorem pauliExpZ_blochKet (θ φ : ℝ) : pauliExpZ (blochKet θ φ) = (Real.cos θ : ℂ) := by
  have hexp : (starRingEnd ℂ) (Complex.exp (φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add,
      show (starRingEnd ℂ) (↑φ * Complex.I) + ↑φ * Complex.I = 0 by
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I]]
    exact Complex.exp_zero
  simp only [pauliExpZ, blochKet, pauliZ, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.of_apply, Matrix.empty_val', Complex.conj_ofReal]
  ring_nf
  rw [map_mul, Complex.conj_ofReal,
    show Complex.exp (↑φ * Complex.I) * ↑(Real.sin (θ * (1 / 2))) *
        ((starRingEnd ℂ) (Complex.exp (↑φ * Complex.I)) * ↑(Real.sin (θ * (1 / 2))))
      = ((starRingEnd ℂ) (Complex.exp (↑φ * Complex.I)) * Complex.exp (↑φ * Complex.I))
        * (↑(Real.sin (θ * (1 / 2))) ^ 2) by ring,
    hexp, one_mul]
  norm_cast
  rw [← Real.cos_two_mul']
  congr 1
  ring

/-- The Haar (uniform solid-angle) average over the Bloch sphere of the squared
Pauli-`z` expectation: `(1/4π)∫₀^{2π}∫₀^π cos²θ · sin θ dθ dφ`. -/
noncomputable def haarPauliBlochAverage : ℝ :=
  (1 / (4 * Real.pi)) * ∫ _φ in (0:ℝ)..(2 * Real.pi),
    ∫ θ in (0:ℝ)..π, (Real.cos θ) ^ 2 * Real.sin θ

/-- **The average of `cos² θ` over the sphere equals `1/3`.** -/
theorem haarPauliBlochAverage_eq : haarPauliBlochAverage = 1 / 3 := by
  unfold haarPauliBlochAverage
  rw [cosSq_mul_sin_integral, intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The genuine Haar–Pauli quadratic integral `∫_{S²}(⟨ψ|σ_z|ψ⟩)² dμ`, with
`⟨ψ|σ_z|ψ⟩` the spinor expectation, in Bloch `(θ,φ)` coordinates with solid-angle
weight `sin θ`. -/
noncomputable def haarPauliZSqAverage : ℝ :=
  (1 / (4 * Real.pi)) * ∫ φ in (0:ℝ)..(2 * Real.pi),
    ∫ θ in (0:ℝ)..π, ((pauliExpZ (blochKet θ φ)).re) ^ 2 * Real.sin θ

/-- **The Haar–Pauli quadratic integral `∫_{S²}(⟨ψ|σ_z|ψ⟩)² dμ = 1/3`.** The spinor
expectation reduces to the Bloch `z`-coordinate (`pauliExpZ_blochKet`) and the resulting
spherical integral is `1/3` (`haarPauliBlochAverage_eq`). -/
theorem haarPauliZSqAverage_eq : haarPauliZSqAverage = 1 / 3 := by
  have h : haarPauliZSqAverage = haarPauliBlochAverage := by
    unfold haarPauliZSqAverage haarPauliBlochAverage
    simp_rw [pauliExpZ_blochKet, Complex.ofReal_re]
  rw [h, haarPauliBlochAverage_eq]

/-- The weight `1/3` in `teleportAvgFidelity` is the Haar–Pauli integral. -/
theorem teleportAvgFidelity_eq_haarPauliZSqAverage (F : ℝ) :
    teleportAvgFidelity F = F + (1 - F) * haarPauliZSqAverage := by
  rw [haarPauliZSqAverage_eq, teleportAvgFidelity]; ring

/-- The expression `F + (1 - F) c` with the Haar–Pauli integral as `c` is `(2F + 1)/3`. This is
algebra for a real number `F`. That the average fidelity of the teleportation protocol has this
value for `F = ⟨Φ|ρ|Φ⟩` is `teleportFidelity_qubit` in `TeleportationChannel.lean`. -/
theorem teleportAvgFidelity_horodecki_unconditional (F : ℝ) :
    F + (1 - F) * haarPauliZSqAverage = (2 * F + 1) / 3 := by
  rw [← teleportAvgFidelity_eq_haarPauliZSqAverage, teleportAvgFidelity_horodecki]

/-- The expression with the Haar–Pauli integral exceeds `2/3` iff `F > 1/2`. The statement about the
protocol is `teleportFidelity_qubit_gt_iff` in `TeleportationChannel.lean`. -/
theorem teleport_beats_classical_iff_unconditional (F : ℝ) :
    2 / 3 < F + (1 - F) * haarPauliZSqAverage ↔ 1 / 2 < F := by
  rw [← teleportAvgFidelity_eq_haarPauliZSqAverage, teleport_beats_classical_iff]

/-- The expression with the Haar–Pauli integral, at the end-to-end fidelity of `k` Werner links,
exceeds `2/3` iff the `k`-th power of the Werner parameter exceeds `1/3`. The statement about the
protocol is `teleportFidelity_repeaterChain_gt_iff` in `TeleportationChannel.lean`. -/
theorem teleport_useful_over_chain_unconditional (F : ℝ) (k : ℕ) :
    2 / 3 < endToEndFidelity F k + (1 - endToEndFidelity F k) * haarPauliZSqAverage
      ↔ 1 / 3 < (wernerParam F) ^ k := by
  rw [← teleportAvgFidelity_eq_haarPauliZSqAverage, teleport_useful_over_chain]

end SKEFTHawking.QuantumNetwork
