/-
Copyright (c) 2026 John Roehm. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Roehm

# Explicit Solovay-Kitaev bound for a dense alphabet

`Covers.exists_of_denseRange`: a homomorphism onto a dense subset of `SU(n)` covers `SU(n)` at every
positive radius by elements of bounded length, by compactness. Combined with
`SolovayKitaevExplicit` this gives, for every dense `ρ` and every base radius `0 < ε₀ < 4/625`
with `n ε₀ ≤ 6` (`0 < ε₀ < 1/25` for `SU(2)`): a base length exists, and for every base length `N`
there is one compile function (an existence statement, not an algorithm) whose output satisfies the error bound and the length bound, for every `ε > 0`.

The bound holds for every `N` such that words of length at most `N` cover `SU(n)` at radius `ε₀`, in
particular for the least one. A statement that only asserted some `N` would carry no information
about the constants, since `N` could be enlarged. The least `N` depends on the alphabet and on `ε₀`
and is not computed here. The norm is the spectral norm.

`denseRange_of_isDenseInSUd_gs` connects the density statement used by the `GeneratingSet` alphabets,
which is phrased in the row-sum norm, to topological density.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib
import SKEFTHawking.FKLW.SolovayKitaevExplicit
import SKEFTHawking.FKLW.SpecialUnitaryTopology
import SKEFTHawking.FKLW.GenericSUdClosureDenseWitness
import SKEFTHawking.FKLW.GenericClosureDenseWitness

set_option autoImplicit false

namespace SKEFTHawking.FKLW.SolovayKitaevExplicit

open Matrix

section bridge
attribute [local instance] Matrix.linftyOpNormedAddCommGroup
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Density stated with the row-sum norm is topological density. -/
theorem denseRange_of_rowSum_dense {n : ℕ} {W : Type*} {ρ : W → specialUnitaryGroup (Fin n) ℂ}
    (h : ∀ (U : specialUnitaryGroup (Fin n) ℂ) (ε : ℝ), 0 < ε →
      ∃ w, ‖(ρ w : Matrix (Fin n) (Fin n) ℂ) - U‖ < ε) : DenseRange ρ := by
  refine fun U => Metric.mem_closure_range_iff.mpr fun ε hε => ?_
  obtain ⟨w, hw⟩ := h U ε hε
  refine ⟨w, ?_⟩
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
  exact hw

/-- Density of a `GeneratingSet` alphabet, stated in the row-sum norm, is topological density. -/
theorem denseRange_of_isDenseInSUd_gs {n : ℕ} {gs : GenericSUd.GeneratingSet n}
    (h : GenericSUd.IsDenseInSUd_gs gs) : DenseRange gs.ρ_hom :=
  denseRange_of_rowSum_dense h

/-- The same for the `SU(2)` alphabets. -/
theorem denseRange_of_isDenseInSU2_gs {gs : GenericSU2.GeneratingSet}
    (h : GenericSU2.IsDenseInSU2_gs gs) : DenseRange gs.ρ_hom :=
  denseRange_of_rowSum_dense h

end bridge

open scoped Matrix.Norms.L2Operator

/-- By compactness, a dense image covers `SU(n)` at every positive radius with bounded length. -/
theorem Covers.exists_of_denseRange {n : ℕ} {W : Type*} [Group W]
    {ρ : W →* specialUnitaryGroup (Fin n) ℂ} (hρ : DenseRange ρ) (len : W → ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N, Covers ρ len ε N := by
  obtain ⟨t, ht⟩ := (isCompact_univ (X := specialUnitaryGroup (Fin n) ℂ)).elim_finite_subcover
    (fun w : W => Metric.ball (ρ w) ε) (fun _ => Metric.isOpen_ball) (fun U _ => by
      obtain ⟨w, hw⟩ := Metric.mem_closure_range_iff.mp (hρ U) ε hε
      exact Set.mem_iUnion.mpr ⟨w, hw⟩)
  refine ⟨t.sup len, fun U => ?_⟩
  obtain ⟨w, hwt, hw⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ U))
  refine ⟨w, ?_, Finset.le_sup hwt⟩
  rw [Metric.mem_ball, dist_comm, Subtype.dist_eq, dist_eq_norm] at hw
  exact hw.le

/-- **Explicit Solovay-Kitaev bound, every dimension.** Let `ρ : W →* SU(n)` have dense range and
let `len` be subadditive and invariant under inversion. For every base radius `0 < ε₀ < 4/625` with
`n ε₀ ≤ 6` some length `N` covers `SU(n)` at radius `ε₀`, and for every such `N` there is one
compile function such that for every `U` and every `ε > 0` the compiled element is within `ε` of `U`
in the spectral norm, and for `ε ≤ ε₀` its length is at most
 `5 N (log (4/(625 ε)) / log (4/(625 ε₀)))^(log 5 / log (3/2))`. For `ε ≥ ε₀` the length
is at most `5 N`. -/
theorem solovayKitaev_explicit {n : ℕ} {W : Type*} [Group W]
    {ρ : W →* specialUnitaryGroup (Fin n) ℂ} (hρ : DenseRange ρ) {len : W → ℕ}
    (hmul : ∀ a b, len (a * b) ≤ len a + len b) (hinv : ∀ a, len a⁻¹ = len a) {ε₀ : ℝ}
    (h0 : 0 < ε₀) (hε₀ : ε₀ < 4 / 625) (hn : n * ε₀ ≤ 6) :
    (∃ N, Covers ρ len ε₀ N) ∧ ∀ N, Covers ρ len ε₀ N →
      ∃ compile : specialUnitaryGroup (Fin n) ℂ → ℝ → W,
      ∀ (U : specialUnitaryGroup (Fin n) ℂ) (ε : ℝ), 0 < ε →
        ‖((ρ (compile U ε) : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - U‖ ≤ ε ∧
        (len (compile U ε) : ℝ) ≤
          5 * N * (Real.log (4 / (625 * min ε ε₀)) / Real.log (4 / (625 * ε₀))) ^
            (Real.log 5 / Real.log (3 / 2)) := by
  refine ⟨Covers.exists_of_denseRange hρ len h0, fun N hN => ?_⟩
  have key : ∀ (U : specialUnitaryGroup (Fin n) ℂ) (ε : ℝ), ∃ w : W, 0 < ε → _ ∧ _ :=
    fun U ε => by
      by_cases hε : 0 < ε
      · obtain ⟨w, hw⟩ := exists_word_of_covers_uniform hmul hinv hN h0 hε₀ hn U
          (lt_min hε h0) (min_le_right ε ε₀)
        exact ⟨w, fun _ => ⟨hw.1.trans (min_le_left _ _), hw.2⟩⟩
      · exact ⟨1, fun h => absurd h hε⟩
  choose compile hc using key
  exact ⟨compile, fun U ε hε => hc U ε hε⟩

/-- **Explicit Solovay-Kitaev bound for `SU(2)`**: as `solovayKitaev_explicit`, for every base radius
`0 < ε₀ < 1/25`, with `1/(25 ε)` in place of `4/(625 ε)`. -/
theorem solovayKitaev_explicit_two {W : Type*} [Group W]
    {ρ : W →* specialUnitaryGroup (Fin 2) ℂ} (hρ : DenseRange ρ) {len : W → ℕ}
    (hmul : ∀ a b, len (a * b) ≤ len a + len b) (hinv : ∀ a, len a⁻¹ = len a) {ε₀ : ℝ}
    (h0 : 0 < ε₀) (hε₀ : ε₀ < 1 / 25) :
    (∃ N, Covers ρ len ε₀ N) ∧ ∀ N, Covers ρ len ε₀ N →
      ∃ compile : specialUnitaryGroup (Fin 2) ℂ → ℝ → W,
      ∀ (U : specialUnitaryGroup (Fin 2) ℂ) (ε : ℝ), 0 < ε →
        ‖((ρ (compile U ε) : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - U‖ ≤ ε ∧
        (len (compile U ε) : ℝ) ≤
          5 * N * (Real.log (1 / (25 * min ε ε₀)) / Real.log (1 / (25 * ε₀))) ^
            (Real.log 5 / Real.log (3 / 2)) := by
  refine ⟨Covers.exists_of_denseRange hρ len h0, fun N hN => ?_⟩
  have key : ∀ (U : specialUnitaryGroup (Fin 2) ℂ) (ε : ℝ), ∃ w : W, 0 < ε → _ ∧ _ :=
    fun U ε => by
      by_cases hε : 0 < ε
      · obtain ⟨w, hw⟩ := exists_word_of_covers_two hmul hinv hN h0 hε₀ U
          (lt_min hε h0) (min_le_right ε ε₀)
        exact ⟨w, fun _ => ⟨hw.1.trans (min_le_left _ _), hw.2⟩⟩
      · exact ⟨1, fun h => absurd h hε⟩
  choose compile hc using key
  exact ⟨compile, fun U ε hε => hc U ε hε⟩

end SKEFTHawking.FKLW.SolovayKitaevExplicit
