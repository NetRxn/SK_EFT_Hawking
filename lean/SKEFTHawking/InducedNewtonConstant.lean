import SKEFTHawking.LinearizedEFE
import SKEFTHawking.HeatKernelExpansion
import Mathlib

/-!
# The one-loop induced Newton constant, with the field count and the half explicit

## Overview

For free matter fields regulated by a proper-time cutoff `s ≥ 1/Λ²`, the
one-loop Euclidean effective action is `−½ ∫ ds/s Str e^{−sD}`, where `Str`
weights fermions by `−1` and a Dirac field enters through
`ln det(γ·D) = ½ ln det(Δ + R/4)`. Its curvature term is
`−(Λ²/32π²) · strK1 · ∫√g R`, with `strK1` the supertrace of the coefficient
of `R` in the first heat-kernel coefficient. Matching to
`−(1/16πG) ∫√g R` gives

  `1/G = strK1 · Λ² / (2π)`.

The supertrace is `1/6` for a real minimally coupled scalar,
`−(1/6 − 1/4) = 1/12` per fermion component, hence `1/6` for a two-component
(Weyl or Majorana) fermion and `1/3` for a four-component Dirac field. So

- `N` real scalars or two-component fermions: `G = 12π / (N Λ²)`;
- `N_f` Dirac fields: `G = 6π / (N_f Λ²)`.

The convention is that of M. Visser, Mod. Phys. Lett. A 17, 977 (2002),
Eqs. (7), (10), (21).

## Relation to the constants defined elsewhere

- `LinearizedEFE.G_N_sakharov Λ N` is `12π/(N Λ²)`: the two-component value.
  Read with `N` a Dirac count it is twice the induced constant
  (`G_N_sakharov_eq_two_mul_dirac`).
- `HeatKernelExpansion.G_N_from_a2 Λ N_f` is `3π/(N_f Λ²)`: half the Dirac
  value (`G_N_from_a2_eq_half_dirac`). It uses the traced coefficient without
  the factor one half of the squared operator.

## Scope

The heat-kernel coefficients and the form of the regulated effective action
are inputs. The numerical prefactor depends on the regulator; the ratio
between species in one regulator does not.
-/

namespace SKEFTHawking.InducedNewtonConstant

open Real

/-- Coefficient of `R` in the first heat-kernel coefficient of a minimally
    coupled real scalar. -/
noncomputable def kOneScalar : ℝ := 1 / 6

/-- Coefficient of `R` per component for the squared Dirac operator
    `Δ + R/4`. -/
noncomputable def kOneSpinorComponent : ℝ := 1 / 6 - 1 / 4

/-- Supertrace for `N` real scalars. -/
noncomputable def strK1Scalar (N : ℝ) : ℝ := N * kOneScalar

/-- Supertrace for `N_W` two-component fermions: two components each, the
    fermion sign, and the factor one half from squaring the operator. -/
noncomputable def strK1Weyl (N_W : ℝ) : ℝ := -(2 * N_W * kOneSpinorComponent)

/-- Supertrace for `N_f` Dirac fields: four components each. -/
noncomputable def strK1Dirac (N_f : ℝ) : ℝ := -(4 * N_f * kOneSpinorComponent)

/-- Induced Newton constant from the supertrace: `G = 2π / (strK1 · Λ²)`. -/
noncomputable def inducedG (strK1 Λ : ℝ) : ℝ := 2 * π / (strK1 * Λ ^ 2)

theorem strK1Scalar_eq (N : ℝ) : strK1Scalar N = N / 6 := by
  unfold strK1Scalar kOneScalar; ring

theorem strK1Weyl_eq (N_W : ℝ) : strK1Weyl N_W = N_W / 6 := by
  unfold strK1Weyl kOneSpinorComponent; ring

theorem strK1Dirac_eq (N_f : ℝ) : strK1Dirac N_f = N_f / 3 := by
  unfold strK1Dirac kOneSpinorComponent; ring

/-- A Dirac field is two two-component fermions. -/
theorem strK1Dirac_eq_weyl (N_f : ℝ) : strK1Dirac N_f = strK1Weyl (2 * N_f) := by
  rw [strK1Dirac_eq, strK1Weyl_eq]; ring

/-- A two-component fermion induces the same constant as a real scalar. -/
theorem strK1Weyl_eq_scalar (N : ℝ) : strK1Weyl N = strK1Scalar N := by
  rw [strK1Weyl_eq, strK1Scalar_eq]

/-- `N` real scalars: `G = 12π / (N Λ²)`. -/
theorem inducedG_scalar {N Λ : ℝ} (hN : N ≠ 0) (hΛ : Λ ≠ 0) :
    inducedG (strK1Scalar N) Λ = 12 * π / (N * Λ ^ 2) := by
  rw [strK1Scalar_eq]; unfold inducedG; field_simp; ring

/-- `N_W` two-component fermions: `G = 12π / (N_W Λ²)`. -/
theorem inducedG_weyl {N_W Λ : ℝ} (hN : N_W ≠ 0) (hΛ : Λ ≠ 0) :
    inducedG (strK1Weyl N_W) Λ = 12 * π / (N_W * Λ ^ 2) := by
  rw [strK1Weyl_eq]; unfold inducedG; field_simp; ring

/-- `N_f` Dirac fields: `G = 6π / (N_f Λ²)`. -/
theorem inducedG_dirac {N_f Λ : ℝ} (hN : N_f ≠ 0) (hΛ : Λ ≠ 0) :
    inducedG (strK1Dirac N_f) Λ = 6 * π / (N_f * Λ ^ 2) := by
  rw [strK1Dirac_eq]; unfold inducedG; field_simp; ring

/-- The induced constant is positive for a positive supertrace: minimally
    coupled scalars and fermions both induce attraction. -/
theorem inducedG_pos {strK1 Λ : ℝ} (hs : 0 < strK1) (hΛ : 0 < Λ) :
    0 < inducedG strK1 Λ := by
  unfold inducedG; positivity

theorem strK1Dirac_pos {N_f : ℝ} (h : 0 < N_f) : 0 < strK1Dirac N_f := by
  rw [strK1Dirac_eq]; positivity

/-- `G_N_sakharov` is the two-component (or real-scalar) value. -/
theorem G_N_sakharov_eq_weyl {N Λ : ℝ} (hN : N ≠ 0) (hΛ : Λ ≠ 0) :
    LinearizedEFE.G_N_sakharov Λ N = inducedG (strK1Weyl N) Λ := by
  rw [inducedG_weyl hN hΛ]; rfl

/-- Read with a Dirac count, `G_N_sakharov` is twice the induced constant. -/
theorem G_N_sakharov_eq_two_mul_dirac {N_f Λ : ℝ} (hN : N_f ≠ 0) (hΛ : Λ ≠ 0) :
    LinearizedEFE.G_N_sakharov Λ N_f = 2 * inducedG (strK1Dirac N_f) Λ := by
  rw [inducedG_dirac hN hΛ]; unfold LinearizedEFE.G_N_sakharov; field_simp; ring

/-- `G_N_from_a2` is half the induced constant of `N_f` Dirac fields. -/
theorem G_N_from_a2_eq_half_dirac {N_f Λ : ℝ} (hN : N_f ≠ 0) (hΛ : Λ ≠ 0) :
    HeatKernelExpansion.G_N_from_a2 Λ N_f = inducedG (strK1Dirac N_f) Λ / 2 := by
  rw [inducedG_dirac hN hΛ]; unfold HeatKernelExpansion.G_N_from_a2; field_simp; ring

/-- The induced constant of `N_f` Dirac fields is that of `2 N_f`
    two-component fermions. -/
theorem inducedG_dirac_eq_weyl (N_f Λ : ℝ) :
    inducedG (strK1Dirac N_f) Λ = inducedG (strK1Weyl (2 * N_f)) Λ := by
  rw [strK1Dirac_eq_weyl]

end SKEFTHawking.InducedNewtonConstant
