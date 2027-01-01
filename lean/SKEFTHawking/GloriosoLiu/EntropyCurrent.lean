/-
# Phase 6n.γ Wave (Glorioso–Liu axiomatic) — Module: EntropyCurrent

Functions of the field values at one point, named after the entropy current of
Glorioso and Liu. `EntropyCurrent` has a density and no flux, no derivative of
it appears, and nothing here uses an equation of motion.
`noetherEntropyDensity c β` is `β` times the imaginary part of the quadratic
first-order Lagrangian. It is not derived by a Noether argument, and it is not
the density of a current whose divergence is known.

An entropy current with a density and a flux, and the sign of its divergence on
solutions, is in `GloriosoLiu/PhononEntropyCurrent.lean` for the damped phonon.
There the imaginary part of the Lagrangian at the field `ψ_a = β ∂_t ψ_r` is the
entropy production and not the entropy density. That file uses damping terms with
an odd number of derivatives, which the condition `FirstOrderKMS` used here does
not have.

References:
- Glorioso–Liu §III, for the general construction: arXiv:1612.07705
- Crossley–Glorioso–Liu II Theorem 3: arXiv:1701.07817
- Liu–Glorioso TASI §5: arXiv:1805.09331
- KMS framework finding: `temporary/working-docs/phase6n/6n_gamma_kms_framework_finding.md` §6
-/
import SKEFTHawking.GloriosoLiu.Axioms
import SKEFTHawking.GloriosoLiu.DynamicalKMS
import SKEFTHawking.SKDoubling
import Mathlib.Tactic.Basic

namespace SKEFTHawking.GloriosoLiu

open SKEFTHawking.SKDoubling

/--
**A real-valued function of the field values.**

It has the density only, and the action does not restrict it. There is no flux,
so no divergence can be formed and no second law can be stated with this
structure. For a current with both components see
`GloriosoLiu/PhononEntropyCurrent.lean`.
-/
structure EntropyCurrent (action : SKAction) where
  /-- The local entropy density as a function of SKFields. -/
  density : SKFields → ℝ

/-- The function zero, as an `EntropyCurrent` of any action. -/
def zeroEntropyCurrent (action : SKAction) : EntropyCurrent action where
  density := fun _ => 0

/-- The zero entropy current's density vanishes pointwise on `SKFields`. -/
@[simp]
theorem zeroEntropyCurrent_density (action : SKAction) (f : SKFields) :
    (zeroEntropyCurrent action).density f = 0 := rfl

/--
**`β` times the noise part of the Lagrangian.**

  s(f; c, β) = β · (i₁ · ψ_a² + i₂ · (∂_t ψ_a)² + i₃ · (∂_x ψ_a)²)

This is a definition. No conservation law or Noether argument is behind it in
this library. It depends on the noise field and not on `ψ_r`, so it is not an
entropy density of the classical field.
-/
noncomputable def noetherEntropyDensity (c : FirstOrderCoeffs) (β : ℝ) (f : SKFields) : ℝ :=
  β * (c.i1 * f.psi_a ^ 2 + c.i2 * f.dt_psi_a ^ 2 + c.i3 * f.dx_psi_a ^ 2)

/-- `noetherEntropyDensity` vanishes for the zero coefficients. -/
@[simp]
theorem noetherEntropyDensity_zero_coeffs (β : ℝ) (f : SKFields) :
    noetherEntropyDensity ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ β f = 0 := by
  simp [noetherEntropyDensity]

/-- The `EntropyCurrent` with the density `noetherEntropyDensity c β`, for the
    coefficients `c` and the inverse temperature `β`. -/
noncomputable def noetherEntropyCurrent {action : SKAction} (c : FirstOrderCoeffs) (β : ℝ) :
    EntropyCurrent action where
  density := noetherEntropyDensity c β

/--
**The coefficients of the action, and the function built from them.**

The axiom `A.dynamical_KMS` gives coefficients `c` with `FirstOrderKMS c β` that
reproduce the Lagrangian. The theorem returns them together with the
`EntropyCurrent` whose density is defined as `noetherEntropyDensity c β`. The
third part of the conclusion holds by definition. The theorem says nothing about
a flux or a divergence, so it is not the existence of an entropy current in the
sense of Glorioso and Liu.
-/
theorem entropy_current_exists
    (action : SKAction) (β : ℝ) (A : SKEFTAxioms action β) :
    ∃ J : EntropyCurrent action, ∃ c : FirstOrderCoeffs,
      (∀ f : SKFields, action.lagrangian f = (firstOrderAction c).lagrangian f) ∧
      FirstOrderKMS c β ∧
      J.density = noetherEntropyDensity c β := by
  obtain ⟨c, hL, hKMS⟩ := A.dynamical_KMS
  refine ⟨noetherEntropyCurrent c β, c, hL, hKMS, ?_⟩
  rfl

end SKEFTHawking.GloriosoLiu
