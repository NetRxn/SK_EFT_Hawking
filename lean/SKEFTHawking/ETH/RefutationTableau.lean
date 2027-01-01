import Mathlib
import SKEFTHawking.ETH.ConcreteWitness

/-!
# What the conditions on the matrix elements do not imply

One system with two levels, `H = diag(0, 1)` and `Q = diag(-1, 1)`, separates the conditions of
`Predicates.lean`.

* `twoLevel_conserved_charge`: the energy gaps are distinct and all off-diagonal elements of `Q`
  vanish, yet the states do not relax to a common value, since `Q` commutes with `H`. Small
  off-diagonal elements alone do not give relaxation to one value. This is the smallest case of
  `conserved_not_relaxed`.
* `twoLevel_diagonalETH_not_canonicalETH`: in the window of the ground state alone the diagonal
  condition holds with `ε = 0`, yet the value is not the canonical value at any inverse temperature.
  The diagonal condition gives a common value and does not say that it is thermal.
-/

noncomputable section

namespace SKEFTHawking.ETH

open Matrix

/-- The energies `0, 1`. -/
def twoLevelEnergy : Fin 2 → ℝ := ![0, 1]

/-- The Hamiltonian `diag(0, 1)`. -/
def twoLevelHamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => (twoLevelEnergy i : ℂ)

/-- The conserved charge `diag(-1, 1)`. -/
def twoLevelCharge : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, 1]

/-- The gaps of a two-level system with energies `0, 1` are distinct. -/
theorem twoLevel_distinctGaps : DistinctGaps twoLevelEnergy := by
  intro i j k l hij h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [twoLevelEnergy] at hij h ⊢ <;> norm_num at h

/-- **A conserved charge with zero off-diagonal elements that does not relax to one value.** For
every `a` some unit vector has a constant expectation value different from `a`. -/
theorem twoLevel_conserved_charge :
    OffDiagonalETH 1 twoLevelCharge Set.univ 0 ∧ Commute twoLevelCharge twoLevelHamiltonian ∧
      ∀ a : ℂ, ∃ ψ : Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
        ∃ b ≠ a, ∀ t, expVal twoLevelCharge (evolve twoLevelHamiltonian ψ t) = b := by
  have hc : Commute twoLevelCharge twoLevelHamiltonian := by
    rw [commute_iff_eq, twoLevelCharge, twoLevelHamiltonian, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  refine ⟨fun i _ j _ hij => ?_, hc, fun a => ?_⟩
  · rw [matrixElement_one, twoLevelCharge, Matrix.diagonal_apply_ne _ hij, norm_zero]
  · obtain ⟨ψ, h1, -, h2⟩ := conserved_not_relaxed (isEnergyBasis_diagonal twoLevelEnergy) hc
      (Set.mem_univ 0) (Set.mem_univ 1) (by
        rw [matrixElement_one]
        norm_num [twoLevelCharge]) a
    exact ⟨ψ, h1, h2⟩

/-- **The diagonal condition does not imply the canonical one.** In the window of the ground state
the diagonal element is `-1` exactly, and the canonical value differs from it for every real inverse
temperature. -/
theorem twoLevel_diagonalETH_not_canonicalETH :
    DiagonalETH 1 twoLevelCharge {0} (-1) 0 ∧
      ∀ β : ℝ, ¬ CanonicalETH 1 twoLevelEnergy twoLevelCharge {0} β 0 := by
  refine ⟨fun i hi => ?_, fun β h => ?_⟩
  · rw [Set.mem_singleton_iff.1 hi, matrixElement_one]
    simp [twoLevelCharge]
  · have h1 := sub_eq_zero.1 (norm_le_zero_iff.1 (h 0 rfl))
    have h2 : canonicalValue 1 twoLevelEnergy twoLevelCharge β =
        (((-1 + Real.exp (-β)) / (1 + Real.exp (-β)) : ℝ) : ℂ) := by
      rw [canonicalValue, matrixElement_one]
      simp [Fin.sum_univ_two, twoLevelEnergy, twoLevelCharge]
    rw [h2, matrixElement_one] at h1
    have h3 : ((-1 : ℝ) : ℂ) = (((-1 + Real.exp (-β)) / (1 + Real.exp (-β)) : ℝ) : ℂ) := by
      rw [← h1]
      simp [twoLevelCharge]
    have h4 := Complex.ofReal_injective h3
    have h5 := Real.exp_pos (-β)
    rw [eq_div_iff (by positivity)] at h4
    linarith

end SKEFTHawking.ETH
