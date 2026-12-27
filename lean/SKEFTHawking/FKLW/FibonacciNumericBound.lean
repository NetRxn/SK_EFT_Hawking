/-
Copyright (c) 2026 John Roehm. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Roehm

# A numerical length bound for Fibonacci braid words

* `fibonacci_cover`: every element of `SU(2)` is within `1/1000` (spectral norm) of the image of a
  braid word of at most 133 letters in `σ₁`, `σ₂` and their inverses.
* `fibonacci_word_length`: every element of `SU(2)` and every `0 < ε ≤ 1/1000` have a braid word
  within `ε` of at most `15/4 (log (1/(25 ε)))^(log 5 / log (3/2))` letters. The exponent is about
  3.97.

The words are in the two generators of `B₃`, each letter counted once (`FreeGroup.norm`), and act
through the standard Fibonacci representation `ρ_Fib_SU2`, normalised to determinant 1. Nothing in
either bound is left unevaluated.

The cover comes from two lists found by a search outside Lean: `netD`, 749 entries with words
of at most 45 letters whose matrices approximate diagonal ones within `1/4000`, and `netM`, 1611
words of at most 28 letters such that every pair `(cos η, sin η)` with `0 ≤ η ≤ π/2` is within
`1/2000` of the absolute values of the first column of one of them. Here `chkD` and
`chkM` multiply the words out exactly and test the intervals they serve, by kernel evaluation
(`decide +kernel`, no `native_decide`).

The bound is for the recursion of Solovay and Kitaev, whose exponent is far from optimal. An
algorithm of Kliuchnikov, Bocharov and Svore (arXiv:1310.4150), based on exact synthesis over
`ℤ[e^{iπ/5}]`, outputs braids of length linear in `log (1/ε)`, up to a global phase; its expected
running time rests on a number-theoretic conjecture. It is not formalized here. No claim is made
that 133 or 15/4 is optimal.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib
import SKEFTHawking.FKLW.CliffordTNumericBound
import SKEFTHawking.FKLW.FibonacciNetDiagonal
import SKEFTHawking.FKLW.FibonacciNetMiddle

set_option autoImplicit false

namespace SKEFTHawking.FKLW.FibonacciNet

open Matrix SolovayKitaevExplicit FibonacciBraidWordLength
open scoped Matrix.Norms.L2Operator

/-- Every element of `SU(2)` is within `1/1000` of a Fibonacci braid word of at most 133 letters. -/
theorem fibonacci_cover (U : specialUnitaryGroup (Fin 2) ℂ) : ∃ w : BraidWord3,
    ‖((ρ_Fib_SU2 (braidOfWord w) : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - U‖
      ≤ 1 / 1000 ∧ w.norm ≤ 133 := by
  obtain ⟨w, h1, h2⟩ := covers_of_chk (by norm_num) (by norm_num) chk_netD chk_netM U
  exact ⟨w, by norm_num at h1 ⊢; exact h1, h2⟩

/-- **Fibonacci braid length with a numerical constant.** There is a function (obtained by choice,
not an algorithm) that sends every `U ∈ SU(2)` and every `0 < ε ≤ 1/1000` to a braid word whose
image is within `ε` of `U` in the spectral norm, of at most
`15/4 (log (1/(25 ε)))^(log 5 / log (3/2))` letters. -/
theorem fibonacci_word_length :
    ∃ compile : specialUnitaryGroup (Fin 2) ℂ → ℝ → BraidWord3,
      ∀ (U : specialUnitaryGroup (Fin 2) ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 / 1000 →
        ‖((ρ_Fib_SU2 (braidOfWord (compile U ε)) : specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - U‖ ≤ ε ∧
        ((compile U ε).norm : ℝ) ≤
          15 / 4 * Real.log (1 / (25 * ε)) ^ (Real.log 5 / Real.log (3 / 2)) := by
  have key : ∀ (U : specialUnitaryGroup (Fin 2) ℂ) (ε : ℝ), ∃ w : BraidWord3,
      0 < ε → ε ≤ 1 / 1000 →
        ‖((ρ_Fib_SU2 (braidOfWord w) : specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - U‖ ≤ ε ∧
        (w.norm : ℝ) ≤
          15 / 4 * Real.log (1 / (25 * ε)) ^ (Real.log 5 / Real.log (3 / 2)) := by
    intro U ε
    by_cases h : 0 < ε ∧ ε ≤ 1 / 1000
    swap
    · exact ⟨1, fun h0 h1 => absurd ⟨h0, h1⟩ h⟩
    have hcov : Covers fibWordRep FreeGroup.norm (1 / 1000) 133 := fibonacci_cover
    obtain ⟨w, h1, h2⟩ := exists_word_of_covers_two FreeGroup.norm_mul_le
      (fun _ => FreeGroup.norm_inv_eq) hcov (by norm_num) (by norm_num) U h.1 h.2
    refine ⟨w, fun _ _ => ⟨h1, h2.trans ?_⟩⟩
    have h40 := CliffordTNet.log_forty_gt
    have hl : 0 ≤ Real.log (1 / (25 * ε)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ (by linarith [h.1])]
      linarith [h.2]
    have h3 := CliffordTNet.log_forty_rpow_gt
    rw [show (1 : ℝ) / (25 * (1 / 1000)) = 40 by norm_num,
      Real.div_rpow hl (by linarith), mul_div_assoc', div_le_iff₀ (by linarith)]
    have h4 : 0 ≤ Real.log (1 / (25 * ε)) ^ (Real.log 5 / Real.log (3 / 2)) :=
      Real.rpow_nonneg hl _
    push_cast
    nlinarith
  choose compile hc using key
  exact ⟨compile, hc⟩

end SKEFTHawking.FKLW.FibonacciNet
