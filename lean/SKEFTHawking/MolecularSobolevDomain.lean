import SKEFTHawking.MolecularElectronSpace
import SKEFTHawking.KineticSobolevDomain

/-!
# The molecular Hamiltonian's domain is the Sobolev space H²

The self-adjoint molecular Hamiltonian, and its spin and antisymmetric versions, have the
second Sobolev space as domain: on `3N` position coordinates for the spinless operator, and
componentwise in the spin label for the other two.

## Inputs

* `QuantumMechanics.SpaceDQuantumSystem.kineticOperator_closure_domain`
  (`KineticSobolevDomain`, adapted from lean_dft): the closed kinetic operator has domain
  `SobolevSubmodule d 2`.
* `molecularHamiltonian_closure_domain`, `mem_spinHamiltonian_closure_domain_iff`,
  `mem_antisymmetricHamiltonian_closure_domain_iff`: the three closures have the closed
  kinetic operator's domain.

## Derived

* `molecularHamiltonian_closure_domain_eq_sobolev`
* `mem_spinHamiltonian_closure_domain_iff_sobolev`
* `mem_antisymmetricHamiltonian_closure_domain_iff_sobolev`

`SobolevSubmodule d 2` is PhysLib's `H²`: the square-integrable classes whose tempered
distribution satisfies Mathlib's `MemSobolev 2 2`.
-/

namespace SKEFTHawking.DFT

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace

variable (N : ℕ) (m : ℝ) (hm : 0 < m) (nuclei : Finset (Space 3 × ℝ))

/-- **Domain.** The self-adjoint molecular Hamiltonian has domain `H²(ℝ^{3N})`. -/
theorem molecularHamiltonian_closure_domain_eq_sobolev :
    (molecularSystem N m hm nuclei).hamiltonianOperator.closure.domain
      = SobolevSubmodule (3 * N) 2 := by
  rw [molecularHamiltonian_closure_domain]
  exact (molecularSystem N m hm nuclei).kineticOperator_closure_domain

/-- **Domain with spin.** A spin-position wavefunction is in the domain of the closed
Hamiltonian exactly when each spin component is in `H²(ℝ^{3N})`. -/
theorem mem_spinHamiltonian_closure_domain_iff_sobolev (Ψ : ElectronSpace N) :
    Ψ ∈ (spinHamiltonian N m hm nuclei).closure.domain
      ↔ ∀ s, Ψ s ∈ SobolevSubmodule (3 * N) 2 := by
  rw [mem_spinHamiltonian_closure_domain_iff,
    (molecularSystem N m hm nuclei).kineticOperator_closure_domain]

/-- **Domain on the antisymmetric subspace.** An antisymmetric wavefunction is in the domain
of the closed Hamiltonian exactly when each spin component is in `H²(ℝ^{3N})`. -/
theorem mem_antisymmetricHamiltonian_closure_domain_iff_sobolev (Ψ : antisymmetricSubspace N) :
    Ψ ∈ (antisymmetricHamiltonian N m hm nuclei).closure.domain
      ↔ ∀ s, (Ψ : ElectronSpace N) s ∈ SobolevSubmodule (3 * N) 2 := by
  rw [mem_antisymmetricHamiltonian_closure_domain_iff,
    (molecularSystem N m hm nuclei).kineticOperator_closure_domain]

end SKEFTHawking.DFT
