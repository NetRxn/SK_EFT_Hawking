import SKEFTHawking.LatticeCharacterGrowth
import SKEFTHawking.PolarContour

/-!
# Asymptotics of the coefficients of rank 24 lattice characters

`A` is the Gram matrix of a positive-definite even unimodular form of rank 24 and
`χ = Θ_A / η²⁴ = q⁻¹ ∑ₙ b(n) qⁿ` is its character, with coefficients `characterCoeff A n`. The
coefficient of `qⁿ` in `χ` is `b(n + 1)`. With `S = 4π √n`,

`b(n + 1) = 4√2 π^(3/2) exp S S^(-3/2) (1 - 3 / (8 S) + O(S⁻²))`.

In particular `log b(n + 1) = S - (3/2) log S + log (4√2 π^(3/2)) + o(1)`. This sharpens the upper
bound `LatticeCharacterGrowth.characterCoeff_succ_le`. The characters of two such forms differ by a
constant, which affects `b(1)` only, so the formula does not depend on `A`. For three copies of `E₈`
the character is `E₄³/Δ`, the modular `j`-function.

* `latticeCharacter_S_smul`: invariance under `τ ↦ -1/τ` on the upper half plane.
* `exists_characterCoeff_expansion`, `tendsto_characterCoeff_div`, `tendsto_log_characterCoeff`:
  the expansion, the ratio and the logarithm, for every such form.
* `exists_characterCoeff_e8Sum_three_expansion`, `tendsto_characterCoeff_e8Sum_three_div`,
  `tendsto_log_characterCoeff_e8Sum_three`: the same for three copies of `E₈`.

## Scope

Classical: Petersson (1932), Rademacher (1938) for the exact series. No novelty is claimed. These
are statements about coefficients of a character and not about the entropy of a black hole. The
coefficient `-3/2` of the logarithm comes from the weight of the character, which is zero.
-/

namespace SKEFTHawking.CharacterAsymptotics

open Matrix UpperHalfPlane EvenUnimodularRanks EvenUnimodularTheta Filter
open LatticeCharacterGrowth PolarContour
open scoped Real MatrixGroups Topology

local notation "𝕢" => Function.Periodic.qParam

variable {A : Matrix (Fin 24) (Fin 24) ℤ}

/-- The character of a positive-definite even unimodular form of rank 24 is invariant under the
action of `S`. -/
theorem latticeCharacter_S_smul (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    latticeCharacter A (ModularGroup.S • τ : ℍ) = latticeCharacter A τ := by
  rw [← latticeCharacter_S A hA.1 hA.2.1 hpd hA.2.2 τ τ.im_pos, UpperHalfPlane.modular_S_smul]
  congr 1
  change (-(τ : ℂ))⁻¹ = -1 / τ
  rw [inv_neg, neg_div, one_div]

private theorem hasSum_real (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    HasSum (fun k => (((characterCoeff A k : ℕ) : ℝ) : ℂ) * 𝕢 1 τ ^ k)
      (𝕢 1 τ * latticeCharacter A τ) := by
  simpa only [Complex.ofReal_natCast] using hasSum_characterCoeff hA hpd τ

/-- **Two terms of the expansion of the coefficients.** For every positive-definite even unimodular
form of rank 24, with `S = 4π √n` and uniformly in `n ≥ 4`,
`b(n + 1) = 4√2 π^(3/2) exp S S^(-3/2) (1 - 3 / (8 S) + O(S⁻²))`. -/
theorem exists_characterCoeff_expansion (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    ∃ C, ∀ n : ℕ, 4 ≤ n →
      |(characterCoeff A (n + 1) : ℝ) / leadingTerm (4 * π * √n) -
        (1 - 3 / (8 * (4 * π * √n)))| ≤ C / (4 * π * √n) ^ 2 :=
  exists_coefficient_expansion (b := fun k => (characterCoeff A k : ℝ))
    (J := fun τ => latticeCharacter A τ) (fun _ => Nat.cast_nonneg _)
    (by simp [characterCoeff_zero hpd]) (hasSum_real hA hpd) (latticeCharacter_S_smul hA hpd)

/-- **The asymptotic formula** `b(n + 1) ∼ 4√2 π^(3/2) exp S S^(-3/2)`, `S = 4π √n`, for every
positive-definite even unimodular form of rank 24. -/
theorem tendsto_characterCoeff_div (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    Tendsto (fun n : ℕ => (characterCoeff A (n + 1) : ℝ) /
      (4 * √2 * π ^ (3 / 2 : ℝ) * Real.exp (4 * π * √n) * (4 * π * √n) ^ (-(3 / 2) : ℝ)))
      atTop (𝓝 1) :=
  tendsto_coefficient_div (b := fun k => (characterCoeff A k : ℝ))
    (J := fun τ => latticeCharacter A τ) (fun _ => Nat.cast_nonneg _)
    (by simp [characterCoeff_zero hpd]) (hasSum_real hA hpd) (latticeCharacter_S_smul hA hpd)

/-- **The logarithm of the coefficients:** with `S = 4π √n`,
`log b(n + 1) = S - (3/2) log S + log (4√2 π^(3/2)) + o(1)`, for every positive-definite even
unimodular form of rank 24. -/
theorem tendsto_log_characterCoeff (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    Tendsto (fun n : ℕ => Real.log (characterCoeff A (n + 1)) - 4 * π * √n +
      3 / 2 * Real.log (4 * π * √n)) atTop (𝓝 (Real.log (4 * √2 * π ^ (3 / 2 : ℝ)))) :=
  tendsto_log_coefficient (b := fun k => (characterCoeff A k : ℝ))
    (J := fun τ => latticeCharacter A τ) (fun _ => Nat.cast_nonneg _)
    (by simp [characterCoeff_zero hpd]) (hasSum_real hA hpd) (latticeCharacter_S_smul hA hpd)

/-- The expansion for three copies of `E₈`, that is for the coefficients of `j = E₄³/Δ`. -/
theorem exists_characterCoeff_e8Sum_three_expansion :
    ∃ C, ∀ n : ℕ, 4 ≤ n →
      |(characterCoeff (e8Sum 3) (n + 1) : ℝ) / leadingTerm (4 * π * √n) -
        (1 - 3 / (8 * (4 * π * √n)))| ≤ C / (4 * π * √n) ^ 2 :=
  exists_characterCoeff_expansion (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3)

/-- The asymptotic formula for three copies of `E₈`, that is for the coefficients of
`j = E₄³/Δ`. -/
theorem tendsto_characterCoeff_e8Sum_three_div :
    Tendsto (fun n : ℕ => (characterCoeff (e8Sum 3) (n + 1) : ℝ) /
      (4 * √2 * π ^ (3 / 2 : ℝ) * Real.exp (4 * π * √n) * (4 * π * √n) ^ (-(3 / 2) : ℝ)))
      atTop (𝓝 1) :=
  tendsto_characterCoeff_div (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3)

/-- The logarithm of the coefficients for three copies of `E₈`, that is for the coefficients of
`j = E₄³/Δ`. -/
theorem tendsto_log_characterCoeff_e8Sum_three :
    Tendsto (fun n : ℕ => Real.log (characterCoeff (e8Sum 3) (n + 1)) - 4 * π * √n +
      3 / 2 * Real.log (4 * π * √n)) atTop (𝓝 (Real.log (4 * √2 * π ^ (3 / 2 : ℝ)))) :=
  tendsto_log_characterCoeff (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3)

end SKEFTHawking.CharacterAsymptotics
