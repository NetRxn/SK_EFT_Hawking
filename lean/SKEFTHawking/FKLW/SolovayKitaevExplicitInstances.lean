/-
Copyright (c) 2026 John Roehm. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Roehm

# Explicit Solovay-Kitaev bounds for the gate sets of the compilation papers

Instances of `SolovayKitaevExplicitDense` for four alphabets whose density is proved in this
repository:

* `trappedIonSU4_explicit`: the trapped-ion alphabet on `SU(4)` (even angle grid `N₀`);
* `cliffordCCZLiteralSU8_explicit`: Clifford and CCZ without `T` on `SU(8)`;
* `fibonacciBraidWord_explicit`: words in the two braid generators of `B₃`, through the Fibonacci
  representation, on `SU(2)`;
* `cliffordT_explicit`: words in `H` and `T` on `SU(2)`.

Each says that some length `N` covers the group at the base radius, and that for every such `N`
there is one compile function (an existence statement, not an algorithm) with error at most `ε` in
the spectral norm, for every `ε > 0`, and a length bound explicit in `N`. The length is that of the
reduced word in the free group, where a generator and its inverse count one each. The gates are the
determinant-normalized ones. The length grows as the power `log 5 / log (3/2)` (about 3.97) of
`log (1/ε)`. The least `N` is not computed here for any of the four alphabets, `SU(2)` included, so
no numerical word length is claimed.

The base radius is `1/500` for `SU(4)` and `SU(8)` and `1/75` for `SU(2)`; the general theorems allow
any value below `4/625` and `1/25`. A radius near those limits makes the logarithm in the
denominator small and the bound large, so the instances use radii at which that logarithm exceeds
`1`. For `SU(4)` and `SU(8)` a base net at this radius is far too large to list, so these are
statements about the existence of short words.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib
import SKEFTHawking.FKLW.SolovayKitaevExplicitDense
import SKEFTHawking.FKLW.FibonacciBraidWordLength
import SKEFTHawking.FKLW.TrappedIonSU4WitnessFull
import SKEFTHawking.FKLW.CliffordCCZSU8Density
import SKEFTHawking.FKLW.CliffordTV4WitnessUnconditional

set_option autoImplicit false

namespace SKEFTHawking.FKLW.SolovayKitaevExplicit

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The trapped-ion alphabet on `SU(4)`, base radius `1/500`. -/
theorem trappedIonSU4_explicit (N₀ : ℕ) (hN : 0 < N₀) (hN2 : 2 ∣ N₀) :
    (∃ N, Covers (TrappedIonSU4.trappedIonGeneratingSetSU4 N₀ hN).ρ_hom FreeGroup.norm (1 / 500) N) ∧
    ∀ N, Covers (TrappedIonSU4.trappedIonGeneratingSetSU4 N₀ hN).ρ_hom FreeGroup.norm (1 / 500) N →
      ∃ compile : specialUnitaryGroup (Fin 4) ℂ → ℝ →
        (TrappedIonSU4.trappedIonGeneratingSetSU4 N₀ hN).W,
      ∀ (U : specialUnitaryGroup (Fin 4) ℂ) (ε : ℝ), 0 < ε →
        ‖(((TrappedIonSU4.trappedIonGeneratingSetSU4 N₀ hN).ρ_hom (compile U ε) :
          specialUnitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) - U‖ ≤ ε ∧
        (FreeGroup.norm (compile U ε) : ℝ) ≤
          5 * N * (Real.log (4 / (625 * min ε (1 / 500))) / Real.log (16 / 5)) ^
            (Real.log 5 / Real.log (3 / 2)) := by
  obtain ⟨hex, h⟩ := solovayKitaev_explicit
    (denseRange_of_isDenseInSUd_gs (GenericSUd.densityFromWitness (by norm_num)
      (TrappedIonSU4.trappedIonSU4ClosureDenseWitness N₀ hN hN2)))
    (len := FreeGroup.norm) FreeGroup.norm_mul_le (fun _ => FreeGroup.norm_inv_eq)
    (ε₀ := 1 / 500) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hex, fun N hN' => ?_⟩
  obtain ⟨compile, hc⟩ := h N hN'
  refine ⟨compile, fun U ε hε => ?_⟩
  have := hc U ε hε
  rwa [show (4 : ℝ) / (625 * (1 / 500)) = 16 / 5 by norm_num] at this

/-- Clifford and CCZ without `T` on `SU(8)`, base radius `1/500`. -/
theorem cliffordCCZLiteralSU8_explicit :
    (∃ N, Covers CliffordCCZSU8.cliffordCCZLiteralGeneratingSetSU8.ρ_hom FreeGroup.norm (1 / 500) N) ∧
    ∀ N, Covers CliffordCCZSU8.cliffordCCZLiteralGeneratingSetSU8.ρ_hom FreeGroup.norm (1 / 500) N →
      ∃ compile : specialUnitaryGroup (Fin 8) ℂ → ℝ →
        CliffordCCZSU8.cliffordCCZLiteralGeneratingSetSU8.W,
      ∀ (U : specialUnitaryGroup (Fin 8) ℂ) (ε : ℝ), 0 < ε →
        ‖((CliffordCCZSU8.cliffordCCZLiteralGeneratingSetSU8.ρ_hom (compile U ε) :
          specialUnitaryGroup (Fin 8) ℂ) : Matrix (Fin 8) (Fin 8) ℂ) - U‖ ≤ ε ∧
        (FreeGroup.norm (compile U ε) : ℝ) ≤
          5 * N * (Real.log (4 / (625 * min ε (1 / 500))) / Real.log (16 / 5)) ^
            (Real.log 5 / Real.log (3 / 2)) := by
  obtain ⟨hex, h⟩ := solovayKitaev_explicit
    (denseRange_of_isDenseInSUd_gs CliffordCCZSU8.cliffordCCZLiteral_dense)
    (len := FreeGroup.norm) FreeGroup.norm_mul_le (fun _ => FreeGroup.norm_inv_eq)
    (ε₀ := 1 / 500) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hex, fun N hN' => ?_⟩
  obtain ⟨compile, hc⟩ := h N hN'
  refine ⟨compile, fun U ε hε => ?_⟩
  have := hc U ε hε
  rwa [show (4 : ℝ) / (625 * (1 / 500)) = 16 / 5 by norm_num] at this

/-- Words in the two braid generators of `B₃` through the Fibonacci representation on `SU(2)`, base
radius `1/75`. -/
theorem fibonacciBraidWord_explicit :
    (∃ N, Covers FibonacciBraidWordLength.fibWordRep FreeGroup.norm (1 / 75) N) ∧
    ∀ N, Covers FibonacciBraidWordLength.fibWordRep FreeGroup.norm (1 / 75) N →
      ∃ compile : specialUnitaryGroup (Fin 2) ℂ → ℝ → FibonacciBraidWordLength.BraidWord3,
      ∀ (U : specialUnitaryGroup (Fin 2) ℂ) (ε : ℝ), 0 < ε →
        ‖((ρ_Fib_SU2 (FibonacciBraidWordLength.braidOfWord (compile U ε)) :
          specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - U‖ ≤ ε ∧
        ((compile U ε).norm : ℝ) ≤
          5 * N * (Real.log (1 / (25 * min ε (1 / 75))) / Real.log 3) ^
            (Real.log 5 / Real.log (3 / 2)) := by
  obtain ⟨hex, h⟩ := solovayKitaev_explicit_two
    (denseRange_of_isDenseInSUd_gs FibonacciBraidWordLength.fibWordGeneratingSet_dense)
    (len := FreeGroup.norm) FreeGroup.norm_mul_le (fun _ => FreeGroup.norm_inv_eq)
    (ε₀ := 1 / 75) (by norm_num) (by norm_num)
  refine ⟨hex, fun N hN' => ?_⟩
  obtain ⟨compile, hc⟩ := h N hN'
  refine ⟨compile, fun U ε hε => ?_⟩
  have := hc U ε hε
  rwa [show (1 : ℝ) / (25 * (1 / 75)) = 3 by norm_num] at this

/-- Words in `H`, `T` and their inverses, each letter counted once, on `SU(2)`, base radius `1/75`.
The gates are `i·H` and `e^{-iπ/8}·T`, which have determinant `1`. -/
theorem cliffordT_explicit :
    (∃ N, Covers GenericSU2.cliffordTGeneratingSet.ρ_hom FreeGroup.norm (1 / 75) N) ∧
    ∀ N, Covers GenericSU2.cliffordTGeneratingSet.ρ_hom FreeGroup.norm (1 / 75) N →
      ∃ compile : specialUnitaryGroup (Fin 2) ℂ → ℝ → GenericSU2.cliffordTGeneratingSet.W,
      ∀ (U : specialUnitaryGroup (Fin 2) ℂ) (ε : ℝ), 0 < ε →
        ‖((GenericSU2.cliffordTGeneratingSet.ρ_hom (compile U ε) :
          specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - U‖ ≤ ε ∧
        (FreeGroup.norm (compile U ε) : ℝ) ≤
          5 * N * (Real.log (1 / (25 * min ε (1 / 75))) / Real.log 3) ^
            (Real.log 5 / Real.log (3 / 2)) := by
  obtain ⟨hex, h⟩ := solovayKitaev_explicit_two
    (denseRange_of_isDenseInSU2_gs GenericSU2.cliffordT_density_unconditional)
    (len := FreeGroup.norm) FreeGroup.norm_mul_le (fun _ => FreeGroup.norm_inv_eq)
    (ε₀ := 1 / 75) (by norm_num) (by norm_num)
  refine ⟨hex, fun N hN' => ?_⟩
  obtain ⟨compile, hc⟩ := h N hN'
  refine ⟨compile, fun U ε hε => ?_⟩
  have := hc U ε hε
  rwa [show (1 : ℝ) / (25 * (1 / 75)) = 3 by norm_num] at this

end SKEFTHawking.FKLW.SolovayKitaevExplicit
