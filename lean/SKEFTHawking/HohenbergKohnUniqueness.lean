import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hohenberg–Kohn I: the ground-state density determines the potential (Phase 6BB, Wave 2)

The first Hohenberg–Kohn theorem: the ground-state density of a many-electron system determines its
external potential **up to an additive constant**. This is what makes "a functional of the density"
well-defined — the conceptual core of density-functional theory, built on the Wave-1 self-adjoint
molecular Hamiltonian.

The proof is the classic **Rayleigh–Ritz variational reductio**. A ground state in potential `v` has
energy `E = F + ∫ v·n`, where `n` is its density and `F = ⟨ψ| T + W |ψ⟩` is the *universal*
(kinetic + electron–electron) part. Let `ψ'` be a ground state of a second potential `v'`. When `ψ'`
is not a ground state of `v`, the variational principle gives the **strict** inequality
`E < F' + ∫ v·n'`. Writing this for `(v₁, v₂)` and `(v₂, v₁)` and adding, the `∫`-terms cancel when
the two densities coincide, which forces `E₁ + E₂ < E₁ + E₂`, a contradiction. Hence two ground
states with the same density cannot both satisfy the strict inequalities.

Here the energy decomposition and the strict variational inequalities are hypotheses. The strict
inequalities need more than a non-degenerate ground state: the two potentials must have no common
ground state. `CoulombHohenbergKohn` proves both inputs for `N ≥ 1` electrons in the field of
finitely many nuclei, without assuming non-degeneracy
(`ElectronState.coulombGroundEnergy_lt_of_chargeMeasure_ne`), and concludes that the density fixes
the nuclear charges and their positions (`hohenberg_kohn_coulomb`). There the existence of the
ground states stays a hypothesis, except for one electron and one nucleus of positive charge, where
it is proved (`exists_isCoulombGroundState_one_electron`).

Invariants (Phase 6BB): kernel-pure `{propext, Classical.choice, Quot.sound}`; zero `sorry`; no new
project-local axiom; no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.DFT

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The density `n`, the energy `E` and the universal (kinetic + interaction) part `F` of a state in
the external potential `v`, with the energy decomposition `E = F + ∫ v·n`. Here `X` is the space on
which densities and potentials are functions, with the measure `μ`. No field says that the state
is a ground state or that a ground state is unique. -/
structure GroundStateData (v : X → ℝ) (μ : Measure X) where
  /-- The density of the state. -/
  n : X → ℝ
  /-- The energy of the state. -/
  E : ℝ
  /-- The universal part `⟨ψ| T + W |ψ⟩` of the energy. -/
  F : ℝ
  /-- Energy decomposition: `E = F + ∫ v·n`. -/
  decomp : E = F + ∫ x, v x * n x ∂μ

/-- **Hohenberg–Kohn I (uniqueness): the variational contradiction.** Two states with the **same
density** `n`, one for each of the potentials `v₁, v₂`, cannot both satisfy the strict Rayleigh–Ritz
inequality (each energy is strictly below the energy of the other state in the same potential). So
potentials with no common ground state have distinct ground-state densities.

`hvar₁`/`hvar₂` are the strict variational bounds, which hold when the two potentials have no common
ground state; `hn` is the shared density. `CoulombHohenbergKohn` proves the bounds for the
potentials of finitely many nuclei with different charge measures. -/
theorem hohenberg_kohn_uniqueness {v₁ v₂ : X → ℝ}
    (g₁ : GroundStateData v₁ μ) (g₂ : GroundStateData v₂ μ) (hn : g₁.n = g₂.n)
    (hvar₁ : g₁.E < g₂.F + ∫ x, v₁ x * g₂.n x ∂μ)
    (hvar₂ : g₂.E < g₁.F + ∫ x, v₂ x * g₁.n x ∂μ) : False := by
  have hd₁ := g₁.decomp
  have hd₂ := g₂.decomp
  -- normalise every density to `g₂.n`, so the four `∫`-atoms coincide and the cross terms cancel
  rw [hn] at hd₁ hvar₂
  -- hvar₁ : E₁ < F₂ + ∫v₁n₂ ; hvar₂ : E₂ < F₁ + ∫v₂n₂ ; hd₁ : E₁ = F₁ + ∫v₁n₂ ; hd₂ : E₂ = F₂ + ∫v₂n₂
  linarith

/-- **Hohenberg–Kohn I (positive form).** Two states whose strict Rayleigh–Ritz inequalities hold
have **distinct densities**. For ground states the inequalities hold when the two potentials have no
common ground state, so such potentials have distinct ground-state densities. That potentials with a
common ground state differ by a constant is not proved here. The contrapositive of
`hohenberg_kohn_uniqueness`. -/
theorem hohenberg_kohn_density_injective {v₁ v₂ : X → ℝ}
    (g₁ : GroundStateData v₁ μ) (g₂ : GroundStateData v₂ μ)
    (hvar₁ : g₁.E < g₂.F + ∫ x, v₁ x * g₂.n x ∂μ)
    (hvar₂ : g₂.E < g₁.F + ∫ x, v₂ x * g₁.n x ∂μ) : g₁.n ≠ g₂.n :=
  fun hn => hohenberg_kohn_uniqueness g₁ g₂ hn hvar₁ hvar₂