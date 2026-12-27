/-
Copyright (c) 2026 John Roehm. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Roehm

# Length of the compiled Fibonacci braid word

The Fibonacci Solovay-Kitaev headline in `SolovayKitaevPathA` pairs an error bound on the compiled
braid with a bound on the recursion counter `skLength (skLevel_polylog ε)`. The counter depends on
`ε` alone, and the compiled object is an element of the quotient group `BraidGroup 3`, for
which no word length is defined here. This module states the bound on the word itself.

The alphabet is the free group on the two braid generators. A word is sent to its braid by the
presentation map and then to `SU(2)` by `ρ_Fib_SU2`. Density of that composite is the Fibonacci
density theorem, because every braid is the image of a word. The generic `SU(d)` headline at
`d = 2` then yields one compile function whose output satisfies both bounds:

  * `‖ρ_Fib_SU2 (braidOfWord (compile U ε)) - U‖ ≤ ε`, in the `ℓ∞` operator norm (maximum absolute
    row sum), and
  * `(compile U ε).toWord.length ≤ c · log(1/ε)^(log 5 / log (3/2))`,

where the length counts each generator and each inverse generator once. The constants `ε₀ < 1`
and `c` are existential: `c` is controlled by the longest word in a base net obtained from density,
which is not computed. The generator images are the determinant-normalized matrices
`ω • σ_Fib_i` with `ω = exp(πi/10)`, which agree with the Fibonacci braid matrices up to one global
phase per letter.

`fibonacci_braidWord_compile_all_precisions` extends the statement to every `ε > 0` by compiling at
`min ε ε₀`, so no precision range is left uncovered.

Pipeline invariants: no `maxHeartbeats`; no project-local axioms.
-/

import Mathlib
import SKEFTHawking.FKLW.GenericSUdQuantitative
import SKEFTHawking.FKLW.GenericClosureDenseWitness

set_option autoImplicit false

namespace SKEFTHawking.FKLW.FibonacciBraidWordLength

open Matrix

attribute [local instance] Matrix.linftyOpNormedAddCommGroup
  Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-- Words in the two braid generators and their inverses. -/
abbrev BraidWord3 : Type := FreeGroup (Fin (3 - 1))

/-- The braid represented by a word: the presentation map of `BraidGroup 3`. -/
def braidOfWord : BraidWord3 →* SKEFTHawking.BraidGroup 3 :=
  PresentedGroup.mk (SKEFTHawking.artinRelations 3)

/-- Every braid on three strands is represented by a word. -/
theorem braidOfWord_surjective : Function.Surjective braidOfWord :=
  PresentedGroup.mk_surjective _

/-- A generator letter is sent to the corresponding braid generator. -/
theorem braidOfWord_of (i : Fin (3 - 1)) :
    braidOfWord (FreeGroup.of i) = SKEFTHawking.BraidGroup.σ i :=
  rfl

/-- The Fibonacci representation read on words. -/
noncomputable def fibWordRep : BraidWord3 →* ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  SKEFTHawking.FKLW.ρ_Fib_SU2.comp braidOfWord

theorem fibWordRep_apply (w : BraidWord3) :
    fibWordRep w = SKEFTHawking.FKLW.ρ_Fib_SU2 (braidOfWord w) :=
  rfl

/-- The two generator letters. -/
def fibWordGens : Finset BraidWord3 :=
  Finset.univ.image FreeGroup.of

theorem fibWordGens_nonempty : fibWordGens.Nonempty :=
  ⟨FreeGroup.of ⟨0, by norm_num⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩

theorem fibWordGens_generate :
    Subgroup.closure (fibWordGens : Set BraidWord3) = (⊤ : Subgroup BraidWord3) := by
  have h : (fibWordGens : Set BraidWord3) = Set.range (FreeGroup.of : Fin (3 - 1) → BraidWord3) := by
    simp [fibWordGens]
  rw [h]
  exact FreeGroup.closure_range_of _

/-- The Fibonacci alphabet over the free group on the two braid generators. -/
noncomputable def fibWordGeneratingSet : SKEFTHawking.FKLW.GenericSUd.GeneratingSet (0 + 2) where
  W := BraidWord3
  Wgroup := inferInstance
  ρ_hom := fibWordRep
  gens := fibWordGens
  gens_nonempty := fibWordGens_nonempty
  gens_generate := fibWordGens_generate

/-- Density on words: every braid is the image of a word, so the Fibonacci density theorem
transfers. -/
theorem fibWordGeneratingSet_dense :
    SKEFTHawking.FKLW.GenericSUd.IsDenseInSUd_gs fibWordGeneratingSet := by
  intro U ε hε
  obtain ⟨b, hb⟩ := SKEFTHawking.FKLW.GenericSU2.fibonacci_density_via_generic U ε hε
  obtain ⟨w, rfl⟩ := braidOfWord_surjective b
  exact ⟨w, hb⟩

/-- Reduced word length is subadditive and invariant under inversion. -/
theorem fibWordGeneratingSet_wordLength :
    SKEFTHawking.FKLW.GenericSUd.WordLengthFreeGroupLike fibWordGeneratingSet
      (fun w : fibWordGeneratingSet.W => (w : BraidWord3).toWord.length) where
  mul_le := fun _ _ => FreeGroup.norm_mul_le _ _
  inv_eq := fun _ => FreeGroup.norm_inv_eq

/-- **Compiled Fibonacci braid words: error and length of the same word.**

There are `0 < ε₀ < 1`, `c > 0` and a compile function into words in the braid generators and
their inverses such that, for every target `U ∈ SU(2)` and every `0 < ε ≤ ε₀`, the braid
represented by the compiled word is within `ε` of `U` in the `ℓ∞` operator norm (maximum absolute
row sum) and the reduced length of that word is at most `c · log(1/ε)^(log 5 / log (3/2))`. -/
theorem fibonacci_braidWord_compile :
    ∃ (ε₀ c : ℝ) (compile : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℝ → BraidWord3),
      0 < ε₀ ∧ ε₀ < 1 ∧ 0 < c ∧
      ∀ (U : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ‖((SKEFTHawking.FKLW.ρ_Fib_SU2 (braidOfWord (compile U ε)) :
              ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) -
            (U : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ε ∧
        ((compile U ε).toWord.length : ℝ) ≤
          c * (Real.log (1 / ε)) ^ (Real.log 5 / Real.log (3 / 2)) := by
  obtain ⟨ε₀, c, compile, hε₀, hc, h⟩ :=
    SKEFTHawking.FKLW.GenericSUd.solovayKitaev_dawson_nielsen_quantitative_generic_sud_strict_constructive_tight
      (n := 0) (α := Fin (3 - 1)) fibWordGeneratingSet rfl
      fibWordGeneratingSet_dense fibWordGeneratingSet_wordLength
  refine ⟨min ε₀ (1 / 2), c, compile, lt_min hε₀ (by norm_num), ?_, hc, fun U ε hε hle => ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · exact h U ε hε (hle.trans (min_le_left _ _))

/-- **Every precision.** Compiling at `min ε ε₀` gives, for every `ε > 0`, a word whose braid is
within `ε` of the target and whose reduced length is at most
`c · log(1 / min ε ε₀)^(log 5 / log (3/2))`. The error is in the `ℓ∞` operator norm (maximum
absolute row sum). Since `ε₀ < 1` the logarithm is positive, and for `ε ≥ ε₀` the right-hand side
is the constant `c · log(1/ε₀)^(log 5 / log (3/2))`. -/
theorem fibonacci_braidWord_compile_all_precisions :
    ∃ (ε₀ c : ℝ) (compile : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℝ → BraidWord3),
      0 < ε₀ ∧ ε₀ < 1 ∧ 0 < c ∧
      ∀ (U : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)) (ε : ℝ), 0 < ε →
        ‖((SKEFTHawking.FKLW.ρ_Fib_SU2 (braidOfWord (compile U ε)) :
              ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) -
            (U : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ε ∧
        ((compile U ε).toWord.length : ℝ) ≤
          c * (Real.log (1 / min ε ε₀)) ^ (Real.log 5 / Real.log (3 / 2)) := by
  obtain ⟨ε₀, c, compile, hε₀, hε₀_lt, hc, h⟩ := fibonacci_braidWord_compile
  refine ⟨ε₀, c, fun U ε => compile U (min ε ε₀), hε₀, hε₀_lt, hc, fun U ε hε => ?_⟩
  obtain ⟨herr, hlen⟩ := h U (min ε ε₀) (lt_min hε hε₀) (min_le_right _ _)
  exact ⟨herr.trans (min_le_left _ _), hlen⟩

end SKEFTHawking.FKLW.FibonacciBraidWordLength
