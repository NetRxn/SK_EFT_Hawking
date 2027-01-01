import Mathlib
import SKEFTHawking.ETH.ConcreteWitness

/-!
# What the conditions on the matrix elements do not imply

Two small systems separate the conditions of `Predicates.lean`.

* `twoLevel_conserved_charge`, for `H = diag(0, 1)` and `Q = diag(-1, 1)`: the energy gaps are
  distinct and all off-diagonal elements of `Q` vanish, yet the states have no common time average,
  since `Q` commutes with `H`. Small off-diagonal elements alone do not give one value for all
  states. This is the smallest case of `conserved_not_relaxed`.
* `threeLevel_diagonalETH_not_canonicalETH`, for `H = diag(0, 1, 3)` and `O = diag(-1, -1, 1)`: in
  the window of the two lowest states the diagonal condition holds with `ε = 0` and the common value
  `-1`, yet the canonical value is larger than `-1` at every real inverse temperature. The diagonal
  condition gives a common value and does not say that it is thermal.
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

/-- The observable `diag(-1, -1, 1)` of the three-level system. -/
def threeLevelStep : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![-1, -1, 1]

/-- **The diagonal condition does not imply the canonical one.** In the window of the two lowest of
the levels `0, 1, 3` both diagonal elements of `diag(-1, -1, 1)` are `-1` exactly. The canonical
value is larger than `-1` at every real inverse temperature, since the third level has a positive
weight, so the canonical condition fails with `ε = 0`. -/
theorem threeLevel_diagonalETH_not_canonicalETH :
    DiagonalETH 1 threeLevelStep {0, 1} (-1) 0 ∧
      ∀ β : ℝ, -1 < (canonicalValue 1 threeLevelEnergy threeLevelStep β).re ∧
        ¬ CanonicalETH 1 threeLevelEnergy threeLevelStep {0, 1} β 0 := by
  refine ⟨fun i hi => ?_, fun β => ?_⟩
  · rw [matrixElement_one]
    rcases hi with rfl | rfl <;> simp [threeLevelStep]
  · obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, ∀ i, w i = Real.exp (-β * threeLevelEnergy i) :=
      ⟨_, fun _ => rfl⟩
    have h0 : ∀ i, 0 < w i := fun i => hw i ▸ Real.exp_pos _
    have h2 : canonicalValue 1 threeLevelEnergy threeLevelStep β =
        (((-w 0 - w 1 + w 2) / (w 0 + w 1 + w 2) : ℝ) : ℂ) := by
      rw [canonicalValue, matrixElement_one]
      simp only [← hw, Fin.sum_univ_three]
      push_cast
      congr 1
      simp [threeLevelStep]
      ring
    have h3 : -1 < (canonicalValue 1 threeLevelEnergy threeLevelStep β).re := by
      rw [h2, Complex.ofReal_re, lt_div_iff₀ (by linarith [h0 0, h0 1, h0 2])]
      linarith [h0 2]
    refine ⟨h3, fun h => ?_⟩
    have h1 := sub_eq_zero.1 (norm_le_zero_iff.1 (h 0 (Or.inl rfl)))
    rw [← h1, matrixElement_one] at h3
    simp [threeLevelStep] at h3

end SKEFTHawking.ETH
