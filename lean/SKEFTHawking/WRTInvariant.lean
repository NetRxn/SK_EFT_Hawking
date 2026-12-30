/-
Phase 5k Wave 2: WRT Invariant from Surgery + MTC Data

The Witten-Reshetikhin-Turaev invariant Z(M) assigns a number to each
closed oriented 3-manifold M. For M presented by surgery on a framed link L:

  Z(M) = κ^{σ(L)} · Σ_{colorings λ} ∏_i d_{λ_i} · F_RT(L, λ)

where:
  κ = Gauss sum normalization (from S-matrix + twists)
  σ(L) = signature of linking matrix
  d_i = quantum dimensions
  F_RT = Reshetikhin-Turaev evaluation of colored link

This file evaluates a normalized Gauss sum and defines the sphere product
using the surface dimension formula. Identifying these numbers with a
topological theory requires the corresponding normalization and trace rules.

References:
  Reshetikhin-Turaev, Invent. Math. 103 (1991), 547-597
  Turaev, "Quantum Invariants" (de Gruyter, 2010)
  Lit-Search/Phase-5k-5l-5m-5n/Formalizing the WRT TQFT functor in Lean 4...
-/

import Mathlib
import SKEFTHawking.RibbonCategory
import SKEFTHawking.SurgeryPresentation
import SKEFTHawking.SelfDualModularData

universe u

noncomputable section

namespace SKEFTHawking

variable {R : Type u} [Field R]

/-! ## 1. MTC Data with Twist -/

/--
Modular tensor category data with twist factors (T-matrix).

Extends PreModularData with topological twists θ_i (eigenvalues of the
Dehn twist on the torus). The T-matrix is diagonal: T_{ij} = δ_{ij} θ_i.

This is the minimal data needed for the WRT surgery formula.
-/
structure MTCWithTwist (R : Type u) [Field R] extends PreModularData R where
  /-- Topological twist θ_i for each simple object. θ_0 = 1 (unit twist). -/
  twist : Fin n → R
  /-- Unit has trivial twist. -/
  twist_unit : twist ⟨0, hn⟩ = 1

/-- Global dimension squared: D² = Σ_i d_i². -/
def MTCWithTwist.globalDimSq (D : MTCWithTwist R) : R :=
  ∑ i : Fin D.n, D.d i ^ 2

/-- Gauss sum p₊ = Σ_i d_i² θ_i. -/
def MTCWithTwist.gaussPlus (D : MTCWithTwist R) : R :=
  ∑ i : Fin D.n, D.d i ^ 2 * D.twist i

-- Gauss sum p₋ = Σ_i d_i² θ_i⁻¹ (requires invertible twists, deferred)

/-! ## 2. WRT Invariant for Unlinks (0 linking) -/

/-- The phase-bearing Gauss ratio p₊/D². In modular conventions with
p₊ = exp(2πi c/8) D, it retains that phase. The positive normalization
for the empty surgery presentation is 1/D. -/
def wrtS3 (D : MTCWithTwist R) (hD : D.globalDimSq ≠ 0) : R :=
  D.gaussPlus * (D.globalDimSq)⁻¹

open SelfDualModularData

/-- The Verlinde dimension expression in the normalized vacuum row.
The vacuum entries are nonzero by `S_vacuum_ne`. Integrality in the two
examples below will follow by comparison with natural-number sequences. -/
def SelfDualModularData.surfaceDim (D : SelfDualModularData) (g : ℕ) : ℂ :=
  ∑ i, D.S D.vac i ^ (2 - 2 * (g : ℤ))

/-- The sphere has one state by vacuum row orthogonality. -/
theorem SelfDualModularData.surfaceDim_zero (D : SelfDualModularData) :
    D.surfaceDim 0 = 1 := by
  have h := D.row_orth D.vac D.vac
  rw [if_pos rfl] at h
  unfold surfaceDim
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_two]

/-- At genus one each summand is one, so the dimension is the rank. -/
theorem SelfDualModularData.surfaceDim_one (D : SelfDualModularData) :
    D.surfaceDim 1 = D.n := by
  simp [surfaceDim]

theorem SelfDualModularData.surfaceDim_succ (D : SelfDualModularData) (g : ℕ) :
    D.surfaceDim (g+1) = ∑ i, ((D.S D.vac i ^ 2)⁻¹) ^ g := by
  unfold surfaceDim
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show 2 - 2 * ((↑(g+1 : ℕ)) : ℤ) = -↑(2*g : ℕ) by omega,
    zpow_neg, zpow_natCast, pow_mul, inv_pow]

/-- Product convention Z(Σ × S¹) = dim V(Σ), specialized to the sphere.
This defines the product value from modular data. It does not build the TQFT functor. -/
def wrtS2xS1 (D : SelfDualModularData) : ℂ := D.surfaceDim 0

/-- The product value at genus zero follows from the normalized vacuum row. -/
theorem wrt_S2xS1_eq_one (D : SelfDualModularData) : wrtS2xS1 D = 1 :=
  D.surfaceDim_zero

/-- Unfold the Gauss-ratio convention used by `wrtS3`. -/
theorem wrt_S3_formula (D : MTCWithTwist R) (hD : D.globalDimSq ≠ 0) :
    wrtS3 D hD = D.gaussPlus * (D.globalDimSq)⁻¹ := rfl

end SKEFTHawking
