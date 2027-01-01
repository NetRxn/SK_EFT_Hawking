import SKEFTHawking.PolarContour
import SKEFTHawking.LatticeCharacterGrowth

/-!
# Asymptotics of the coefficients of rank 24 lattice characters

`A` is the Gram matrix of a positive-definite even unimodular form of rank 24 and
`χ = Θ_A / η²⁴ = q⁻¹ ∑ₙ b(n) qⁿ` is its character, with coefficients `characterCoeff A n`. The
coefficient of `qⁿ` in `χ` is `b(n + 1)`. With `S = 4π √n`,

`b(n + 1) = 4√2 π^(3/2) exp S S^(-3/2) (1 - 3 / (8 S) + O(S⁻²))`.

In particular `log b(n + 1) = S - (3/2) log S + log (4√2 π^(3/2)) + o(1)`. This sharpens the upper
bound `LatticeCharacterGrowth.characterCoeff_succ_le`.

* `latticeCharacter_S_smul`: invariance under `τ ↦ -1/τ` on the upper half plane.
* `characterCoeff_succ_eq`: the characters of two such forms differ by a constant, so the
  coefficients `b(n + 1)` with `n ≥ 1` are the same for all of them.
* `exists_characterCoeff_expansion`, `tendsto_characterCoeff_div`, `tendsto_log_characterCoeff`:
  the expansion, with one constant for all forms, the ratio and the logarithm.
* `coeff_eq_of_hasSum_E4_cube_div`, `exists_coeff_E4_cube_div_expansion`,
  `tendsto_coeff_E4_cube_div`, `tendsto_log_coeff_E4_cube_div`: the same for the coefficients of
  `E₄³/Δ`, which is the modular `j`-function and the character of three copies of `E₈`.

The condition `4 ≤ n` in the expansion says that the height `1/√n` of the contour is at most `1/2`.

## Scope

By `characterCoeff_succ_eq` these are statements about one function, `E₄³/Δ`, up to a constant.
Classical, and no novelty is claimed: the exact series are due to Petersson (1932) and Rademacher
(1938); see `SKEFTHawking.PolarContour` for the references, which are not checked against the
source. These are statements about coefficients of a character and not about the entropy of a black
hole. The coefficient `-3/2` of the logarithm belongs to weight zero; see
`SKEFTHawking.WeightedContour` for negative weight.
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

/-- The character is `E₄³/Δ` plus the constant `N₂ - 720`. -/
private theorem latticeCharacter_eq_add_const (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    latticeCharacter A τ =
      latticeCharacter (e8Sum 3) τ + ((vectorCount A 2 : ℂ) - 720) := by
  have h : latticeCharacter A τ = latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ /
      ModularForm.discriminant τ := rfl
  rw [h, theta_rank_twentyfour hA hpd, latticeCharacter_e8Sum_three, add_div,
    mul_div_cancel_right₀ _ (ModularForm.discriminant_ne_zero τ)]

/-- **The coefficients do not depend on the form.** For every positive-definite even unimodular form
of rank 24 and `n ≥ 1`, the coefficient `b(n + 1)` is that of three copies of `E₈`. -/
theorem characterCoeff_succ_eq (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) {n : ℕ} (hn : 1 ≤ n) :
    characterCoeff A (n + 1) = characterCoeff (e8Sum 3) (n + 1) := by
  have h := coefficient_succ_eq_of_sub_const (b := fun k => (characterCoeff (e8Sum 3) k : ℝ))
    (b' := fun k => (characterCoeff A k : ℝ)) (J := fun τ => latticeCharacter (e8Sum 3) τ)
    (J' := fun τ => latticeCharacter A τ)
    (hasSum_real (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3)) (hasSum_real hA hpd)
    (latticeCharacter_eq_add_const hA hpd) hn
  exact_mod_cast h

/-- **Two terms of the expansion of the coefficients, uniformly in the form.** There is one constant
`C` such that for every positive-definite even unimodular form of rank 24 and every `n ≥ 4`, with
`S = 4π √n`, the coefficient `b(n + 1)` is `4√2 π^(3/2) exp S S^(-3/2) (1 - 3 / (8 S))` up to the
relative error `C / S²`. -/
theorem exists_characterCoeff_expansion :
    ∃ C, ∀ A : Matrix (Fin 24) (Fin 24) ℤ, IsEvenUnimodular A →
      (A.map (Int.cast : ℤ → ℝ)).PosDef → ∀ n : ℕ, 4 ≤ n →
        |(characterCoeff A (n + 1) : ℝ) / leadingTerm (4 * π * √n) -
          (1 - 3 / (8 * (4 * π * √n)))| ≤ C / (4 * π * √n) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_coefficient_expansion
    (b := fun k => (characterCoeff (e8Sum 3) k : ℝ)) (J := fun τ => latticeCharacter (e8Sum 3) τ)
    (by simp [characterCoeff_zero (A := e8Sum 3) (e8Sum_posDef 3)])
    (hasSum_real (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3))
    (latticeCharacter_S_smul (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3))
  refine ⟨C, fun A hA hpd n hn => ?_⟩
  rw [characterCoeff_succ_eq hA hpd (by omega)]
  exact hC n hn

/-- **The asymptotic formula** `b(n + 1) ∼ 4√2 π^(3/2) exp S S^(-3/2)`, `S = 4π √n`, for every
positive-definite even unimodular form of rank 24. -/
theorem tendsto_characterCoeff_div (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    Tendsto (fun n : ℕ => (characterCoeff A (n + 1) : ℝ) / leadingTerm (4 * π * √n))
      atTop (𝓝 1) :=
  tendsto_coefficient_div (b := fun k => (characterCoeff A k : ℝ))
    (J := fun τ => latticeCharacter A τ)
    (by simp [characterCoeff_zero hpd]) (hasSum_real hA hpd) (latticeCharacter_S_smul hA hpd)

/-- **The logarithm of the coefficients:** with `S = 4π √n`,
`log b(n + 1) = S - (3/2) log S + log (4√2 π^(3/2)) + o(1)`, for every positive-definite even
unimodular form of rank 24. -/
theorem tendsto_log_characterCoeff (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    Tendsto (fun n : ℕ => Real.log (characterCoeff A (n + 1)) - 4 * π * √n +
      3 / 2 * Real.log (4 * π * √n)) atTop (𝓝 (Real.log (4 * √2 * π ^ (3 / 2 : ℝ)))) :=
  tendsto_log_coefficient (b := fun k => (characterCoeff A k : ℝ))
    (J := fun τ => latticeCharacter A τ)
    (by simp [characterCoeff_zero hpd]) (hasSum_real hA hpd) (latticeCharacter_S_smul hA hpd)

/-! ## The function `E₄³/Δ` -/

section EisensteinCube

variable {b : ℕ → ℝ}

/-- **The coefficients of `E₄³/Δ`.** If `q⁻¹ ∑ₖ b(k) qᵏ` converges to `E₄³/Δ` on the upper half
plane, then `b(n + 1)`, the coefficient of `qⁿ`, is that of the character of three copies of `E₈`,
for every `n ≥ 0`. The hypothesis holds for `b = characterCoeff (e8Sum 3)`, by
`hasSum_characterCoeff` and `latticeCharacter_e8Sum_three`. -/
theorem coeff_eq_of_hasSum_E4_cube_div
    (hb : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k)
      (𝕢 1 τ * (ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ))) (n : ℕ) :
    b (n + 1) = characterCoeff (e8Sum 3) (n + 1) := by
  have h1 := (coefficient_eq_integral hb one_pos n).2
  have h2 := (coefficient_eq_integral (b := fun k => (characterCoeff (e8Sum 3) k : ℝ))
    (J := fun τ => latticeCharacter (e8Sum 3) τ)
    (hasSum_real (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3)) one_pos n).2
  simp only [latticeCharacter_e8Sum_three] at h2
  exact_mod_cast h1.symm.trans h2

/-- Two terms of the expansion of the coefficients of `E₄³/Δ`. -/
theorem exists_coeff_E4_cube_div_expansion
    (hb : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k)
      (𝕢 1 τ * (ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ))) :
    ∃ C, ∀ n : ℕ, 4 ≤ n → |b (n + 1) / leadingTerm (4 * π * √n) -
      (1 - 3 / (8 * (4 * π * √n)))| ≤ C / (4 * π * √n) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_characterCoeff_expansion
  refine ⟨C, fun n hn => ?_⟩
  rw [coeff_eq_of_hasSum_E4_cube_div hb]
  exact hC (e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3) n hn

/-- The asymptotic formula for the coefficients of `E₄³/Δ`. -/
theorem tendsto_coeff_E4_cube_div
    (hb : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k)
      (𝕢 1 τ * (ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ))) :
    Tendsto (fun n : ℕ => b (n + 1) / leadingTerm (4 * π * √n)) atTop (𝓝 1) := by
  simp only [coeff_eq_of_hasSum_E4_cube_div hb]
  exact tendsto_characterCoeff_div (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3)

/-- The logarithm of the coefficients of `E₄³/Δ`. -/
theorem tendsto_log_coeff_E4_cube_div
    (hb : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k)
      (𝕢 1 τ * (ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ))) :
    Tendsto (fun n : ℕ => Real.log (b (n + 1)) - 4 * π * √n + 3 / 2 * Real.log (4 * π * √n))
      atTop (𝓝 (Real.log (4 * √2 * π ^ (3 / 2 : ℝ)))) := by
  simp only [coeff_eq_of_hasSum_E4_cube_div hb]
  exact tendsto_log_characterCoeff (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3)

end EisensteinCube

end SKEFTHawking.CharacterAsymptotics
