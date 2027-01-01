import Mathlib
import SKEFTHawking.ETH.WindowThermalization

/-!
# An explicit system in which every state has the same time average

Three levels with energies `0, 1, 3` and the observable with diagonal elements `1/2` and
off-diagonal elements `1/10`. All energy gaps are distinct, all off-diagonal elements are nonzero,
and for every state the time average is `1/2` and the time variance is at most `1/100`
(`threeLevel_relaxation`). In the convention of `WindowThermalization.lean` every state relaxes to
`1/2`. The expectation value does not converge: for the state `(3/5, 4/5, 0)` it oscillates for
ever, with time variance `72/15625` (`threeLevel_variance`). This shows that the hypotheses of
`WindowThermalization.lean` can be satisfied together. It is not a model of a chaotic system.
-/

noncomputable section

namespace SKEFTHawking.ETH

open Matrix

/-- The energies `0, 1, 3`. -/
def threeLevelEnergy : Fin 3 → ℝ := ![0, 1, 3]

/-- The Hamiltonian `diag(0, 1, 3)`. -/
def threeLevelHamiltonian : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => (threeLevelEnergy i : ℂ)

/-- The observable with diagonal elements `1/2` and off-diagonal elements `1/10`. -/
def threeLevelObservable : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = j then 1 / 2 else 1 / 10

/-- A diagonal Hamiltonian has the standard basis as an energy basis. -/
theorem isEnergyBasis_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ℝ) :
    IsEnergyBasis (Matrix.diagonal fun i => (E i : ℂ)) 1 E :=
  ⟨by simp, by simp⟩

/-- In the standard basis the matrix elements are the entries. -/
theorem matrixElement_one {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ) :
    matrixElement 1 O = O := by
  funext i j
  simp [matrixElement]

/-- The gaps of `0, 1, 3` are distinct. -/
theorem threeLevel_distinctGaps : DistinctGaps threeLevelEnergy := by
  intro i j k l hij h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [threeLevelEnergy] at hij h ⊢ <;> norm_num at h

/-- The diagonal elements equal `1/2`, and the off-diagonal elements have modulus `1/10`. -/
theorem threeLevel_elements :
    DiagonalETH 1 threeLevelObservable Set.univ (1 / 2) 0 ∧
      OffDiagonalETH 1 threeLevelObservable Set.univ (1 / 10) ∧
      ∀ i j, i ≠ j → matrixElement 1 threeLevelObservable i j ≠ 0 := by
  rw [OffDiagonalETH, DiagonalETH, matrixElement_one]
  refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_, fun i j hij => ?_⟩
  · simp [threeLevelObservable]
  · simp [threeLevelObservable, hij]
  · simp [threeLevelObservable, hij]

/-- **Every state of the three-level system has the time average `1/2`,** and the time variance is
at most `1/100`. -/
theorem threeLevel_relaxation {ψ : Fin 3 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    HasTimeAverage (fun t => expVal threeLevelObservable (evolve threeLevelHamiltonian ψ t))
      (1 / 2) ∧
    ∃ v : ℝ, HasTimeAverage (fun t => ((‖expVal threeLevelObservable
      (evolve threeLevelHamiltonian ψ t) - 1 / 2‖ ^ 2 : ℝ) : ℂ)) v ∧ v ≤ 1 / 100 := by
  obtain ⟨hd, ho, -⟩ := threeLevel_elements
  obtain ⟨L, v, hL, hLa, hv, hv'⟩ := window_relaxation (isEnergyBasis_diagonal threeLevelEnergy)
    threeLevel_distinctGaps hd ho hψ fun i hi => absurd (Set.mem_univ i) hi
  obtain rfl : L = 1 / 2 := sub_eq_zero.1 (norm_le_zero_iff.1 hLa)
  exact ⟨hL, v, hv, hv'.trans (by norm_num)⟩

/-- **The fluctuations are not zero:** for the unit vector `(3/5, 4/5, 0)` the time variance is
`72/15625`. -/
theorem threeLevel_variance :
    star ![(3 / 5 : ℂ), 4 / 5, 0] ⬝ᵥ ![(3 / 5 : ℂ), 4 / 5, 0] = 1 ∧
      HasTimeAverage (fun t => ((‖expVal threeLevelObservable
        (evolve threeLevelHamiltonian ![(3 / 5 : ℂ), 4 / 5, 0] t) -
          diagonalAverage 1 threeLevelObservable ![(3 / 5 : ℂ), 4 / 5, 0]‖ ^ 2 : ℝ) : ℂ))
        ((72 / 15625 : ℝ) : ℂ) := by
  have h1 : offDiagonalVariance 1 threeLevelObservable ![(3 / 5 : ℂ), 4 / 5, 0] = 72 / 15625 := by
    rw [offDiagonalVariance, matrixElement_one]
    simp [amplitude, Fin.sum_univ_three, threeLevelObservable]
    norm_num
  refine ⟨?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three, map_ofNat]
    norm_num
  · rw [← h1]
    exact hasTimeAverage_variance (isEnergyBasis_diagonal threeLevelEnergy)
      threeLevel_distinctGaps _ _

end SKEFTHawking.ETH
