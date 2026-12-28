import Mathlib
import SKEFTHawking.Basic
import SKEFTHawking.HeatKernelExpansion
import SKEFTHawking.HigherCurvatureStructure

/-!
# The Dirac `a₄` coefficients in Stelle's basis

The `a₄` density of `N_f` Dirac fields can be written with `R²`, `R_μν²` and `R_μνρσ²`, or with `R²`, the
squared Weyl tensor and the Gauss-Bonnet density. This module checks that the two forms agree.

## What `DiffInvariantAt` says

`DiffInvariantAt L N_f 4` says that the density of `L` equals the Dirac density in Stelle's basis. It is
a test for the Dirac coefficients. It is not diffeomorphism invariance. Each of `R²`, `R_μν²` and
`R_μνρσ²` is a scalar, so `√g` times any constant combination of them is invariant up to a total
derivative.

* `exists_stelle_coefficients`: every choice of the three coefficients can be written in Stelle's
  basis.
* `scalar_not_diffInvariantAt_four`: a minimally coupled scalar field fails the predicate for every
  `N_f`, although its effective Lagrangian is a sum of the same scalars.

The name of the predicate and the names of the theorems about it are kept because papers and code
refer to them.
-/

noncomputable section

open Real

namespace SKEFTHawking.NonlinearDiffInvariance

open SKEFTHawking.HeatKernelExpansion
open SKEFTHawking.HigherCurvatureStructure

/-! ## §1. Effective Lagrangian coefficient bundle -/

/-- Coefficient bundle for the Seeley-DeWitt effective Lagrangian
through order `a_4`.  Five coefficients:

  - `a0` — constant scalar piece (cosmological-constant-scale density)
  - `a2_R` — coefficient of the Ricci scalar `R`
  - `a4_R_sq` — coefficient of `R²`
  - `a4_Ricci_sq` — coefficient of `R_μν R^μν`
  - `a4_Riemann_sq` — coefficient of `R_μνρσ R^μνρσ`

This is the "natural" `{1, R, R², R_μν², R_μνρσ²}` basis; the Stelle
`{R², C², 𝒢}` reduction at order 4 is provided through the basis-change
of Wave 2. -/
structure EffectiveLagrangianCoefs where
  a0 : ℝ
  a2_R : ℝ
  a4_R_sq : ℝ
  a4_Ricci_sq : ℝ
  a4_Riemann_sq : ℝ

/-- Evaluate the order-by-order density of an effective Lagrangian
bundle at given curvature-invariant data
`(R, R_sq, Ricci_sq, Riemann_sq)`.

  `density L (R, R², R_μν², R_μνρσ²) :=`
    `L.a0 + L.a2_R · R + L.a4_R_sq · R² + L.a4_Ricci_sq · R_μν²`
    `       + L.a4_Riemann_sq · R_μνρσ²`. -/
def EffectiveLagrangianCoefs.density
    (L : EffectiveLagrangianCoefs)
    (R R_sq Ricci_sq Riemann_sq : ℝ) : ℝ :=
  L.a0 + L.a2_R * R
       + L.a4_R_sq * R_sq
       + L.a4_Ricci_sq * Ricci_sq
       + L.a4_Riemann_sq * Riemann_sq

/-- Density of an effective Lagrangian bundle at order `a_4` only —
the higher-curvature piece without `a_0` or `a_2 R` contributions.
This is the part affected by the Wave 2 Stelle basis change. -/
def EffectiveLagrangianCoefs.density_a4
    (L : EffectiveLagrangianCoefs)
    (R_sq Ricci_sq Riemann_sq : ℝ) : ℝ :=
  L.a4_R_sq * R_sq
    + L.a4_Ricci_sq * Ricci_sq
    + L.a4_Riemann_sq * Riemann_sq

/-! ## §2. Wave 1 canonical Dirac coefficient bundle -/

/-- The coefficients of `N_f` Dirac fields through order `a₄`, from `HeatKernelExpansion`. -/
def diracCoefBundle (N_f : ℝ) : EffectiveLagrangianCoefs where
  a0            := a0_dirac N_f
  a2_R          := a2_R_coefficient N_f
  a4_R_sq       := a4_R_sq_coef N_f
  a4_Ricci_sq   := a4_Ricci_sq_coef N_f
  a4_Riemann_sq := a4_Riemann_sq_coef N_f

/-- The order-`a_4` density of the Dirac bundle, written through Wave
1 named coefficients, equals the Wave 2 `a4_density` evaluator.
Substantive bridge: ties the Wave 3 bundle abstraction to the Wave 2
basis-change apparatus (proof unfolds both definitions, then `rfl`). -/
theorem diracCoefBundle_density_a4_eq_wave2_a4_density
    (N_f R_sq Ricci_sq Riemann_sq : ℝ) :
    (diracCoefBundle N_f).density_a4 R_sq Ricci_sq Riemann_sq =
      a4_density N_f R_sq Ricci_sq Riemann_sq := by
  unfold EffectiveLagrangianCoefs.density_a4 diracCoefBundle a4_density
  rfl

/-! ## §3. The comparison with the Dirac density -/

/-- The density of `L` at order `a₄` minus the Dirac density of `N_f` fields in Stelle's basis. The second
term does not depend on `L`. -/
def pathB_residual_a4
    (L : EffectiveLagrangianCoefs) (N_f R_sq Ricci_sq Riemann_sq : ℝ) : ℝ :=
  L.density_a4 R_sq Ricci_sq Riemann_sq -
    a4_density_in_RC2GB_basis N_f R_sq Ricci_sq Riemann_sq

/-- The constant 0. No comparison is made at this order. -/
def pathB_residual_a2 (_L : EffectiveLagrangianCoefs) (_R : ℝ) : ℝ := 0

/-- The constant 0. No comparison is made at this order. -/
def pathB_residual_a0 (_L : EffectiveLagrangianCoefs) : ℝ := 0

/-- At `n = 4`: the density of `L` equals the Dirac density of `N_f` fields for all values of the three
invariants. At every other `n` the statement is trivially true. This does not express diffeomorphism
invariance, which holds for every `L`; see the module header. -/
def DiffInvariantAt
    (L : EffectiveLagrangianCoefs) (N_f : ℝ) (n : ℕ) : Prop :=
  if n = 0 then pathB_residual_a0 L = 0
  else if n = 2 then ∀ R : ℝ, pathB_residual_a2 L R = 0
  else if n = 4 then ∀ R_sq Ricci_sq Riemann_sq : ℝ,
    pathB_residual_a4 L N_f R_sq Ricci_sq Riemann_sq = 0
  else True  -- orders outside {0, 2, 4} are out-of-scope here

/-! ## §4. The Dirac coefficients at order `a₄` -/

/-- The Dirac coefficients pass the check: the change to Stelle's basis is consistent. -/
theorem pathB_residual_a4_dirac_eq_zero
    (N_f R_sq Ricci_sq Riemann_sq : ℝ) :
    pathB_residual_a4 (diracCoefBundle N_f) N_f R_sq Ricci_sq Riemann_sq = 0 := by
  unfold pathB_residual_a4
  rw [diracCoefBundle_density_a4_eq_wave2_a4_density]
  -- Goal: a4_density - a4_density_in_RC2GB_basis = 0
  rw [a4_density_eq_a4_density_in_RC2GB_basis]
  ring

/-! ## §5. The predicate for the Dirac coefficients -/

/-- Trivially true: the residual at order `a₀` is the constant 0. -/
theorem dirac_diffInvariantAt_zero (N_f : ℝ) :
    DiffInvariantAt (diracCoefBundle N_f) N_f 0 := by
  unfold DiffInvariantAt pathB_residual_a0
  simp

/-- Trivially true: the residual at order `a₂` is the constant 0. -/
theorem dirac_diffInvariantAt_two (N_f : ℝ) :
    DiffInvariantAt (diracCoefBundle N_f) N_f 2 := by
  unfold DiffInvariantAt pathB_residual_a2
  intro _R; rfl

/-- The Dirac coefficients agree with their form in Stelle's basis. -/
theorem dirac_diffInvariantAt_four (N_f : ℝ) :
    DiffInvariantAt (diracCoefBundle N_f) N_f 4 := by
  unfold DiffInvariantAt
  intro R_sq Ricci_sq Riemann_sq
  exact pathB_residual_a4_dirac_eq_zero N_f R_sq Ricci_sq Riemann_sq

/-! ## §6. What the predicate unfolds to -/

/-- Unfolds `DiffInvariantAt` at order 4. -/
theorem diff_invariance_a4_iff_basis_consistent
    (L : EffectiveLagrangianCoefs) (N_f : ℝ) :
    DiffInvariantAt L N_f 4 ↔
      ∀ R_sq Ricci_sq Riemann_sq : ℝ,
        L.density_a4 R_sq Ricci_sq Riemann_sq =
          a4_density_in_RC2GB_basis N_f R_sq Ricci_sq Riemann_sq := by
  unfold DiffInvariantAt
  simp only [if_neg (by decide : (4 : ℕ) ≠ 0),
              if_neg (by decide : (4 : ℕ) ≠ 2)]
  constructor
  · intro h R_sq Ricci_sq Riemann_sq
    have := h R_sq Ricci_sq Riemann_sq
    unfold pathB_residual_a4 at this
    linarith
  · intro h R_sq Ricci_sq Riemann_sq
    unfold pathB_residual_a4
    rw [h]; ring

/-- `DiffInvariantAt` at order 4 for the Dirac coefficients is the change-of-basis identity of `HigherCurvatureStructure`. -/
theorem diff_invariance_a4_iff_dirac_basis_consistent (N_f : ℝ) :
    DiffInvariantAt (diracCoefBundle N_f) N_f 4 ↔
      ∀ R_sq Ricci_sq Riemann_sq : ℝ,
        a4_density N_f R_sq Ricci_sq Riemann_sq =
          a4_density_in_RC2GB_basis N_f R_sq Ricci_sq Riemann_sq := by
  rw [diff_invariance_a4_iff_basis_consistent]
  constructor
  · intro h R_sq Ricci_sq Riemann_sq
    have hbridge := diracCoefBundle_density_a4_eq_wave2_a4_density
                      N_f R_sq Ricci_sq Riemann_sq
    rw [← hbridge]
    exact h R_sq Ricci_sq Riemann_sq
  · intro h R_sq Ricci_sq Riemann_sq
    rw [diracCoefBundle_density_a4_eq_wave2_a4_density]
    exact h R_sq Ricci_sq Riemann_sq

/-! ## §7. Shifted coefficients -/

/-- The Dirac coefficients with `δ` added to the coefficient of `R²`. -/
def perturbedCoefBundle (N_f δ : ℝ) : EffectiveLagrangianCoefs where
  a0            := a0_dirac N_f
  a2_R          := a2_R_coefficient N_f
  a4_R_sq       := a4_R_sq_coef N_f + δ
  a4_Ricci_sq   := a4_Ricci_sq_coef N_f
  a4_Riemann_sq := a4_Riemann_sq_coef N_f

/-- The shifted coefficients differ from the Dirac density by `δ R²`. -/
theorem perturbed_pathB_residual_a4_eq_delta_R_sq
    (N_f δ R_sq Ricci_sq Riemann_sq : ℝ) :
    pathB_residual_a4 (perturbedCoefBundle N_f δ) N_f
        R_sq Ricci_sq Riemann_sq = δ * R_sq := by
  unfold pathB_residual_a4 perturbedCoefBundle
       EffectiveLagrangianCoefs.density_a4
  rw [show a4_density_in_RC2GB_basis N_f R_sq Ricci_sq Riemann_sq
        = a4_density N_f R_sq Ricci_sq Riemann_sq from
        (a4_density_eq_a4_density_in_RC2GB_basis
            N_f R_sq Ricci_sq Riemann_sq).symm]
  unfold a4_density
  ring

/-- The difference at `R² = 1` and `R_μν² = R_μνρσ² = 0` is `δ`. -/
theorem perturbed_pathB_residual_a4_at_unit_R_sq (N_f δ : ℝ) :
    pathB_residual_a4 (perturbedCoefBundle N_f δ) N_f 1 0 0 = δ := by
  rw [perturbed_pathB_residual_a4_eq_delta_R_sq]; ring

/-- Shifted coefficients are not the Dirac coefficients. The Lagrangian with the shifted coefficients is
still diffeomorphism invariant. -/
theorem perturbed_not_diffInvariantAt_four
    {N_f δ : ℝ} (hδ : δ ≠ 0) :
    ¬ DiffInvariantAt (perturbedCoefBundle N_f δ) N_f 4 := by
  unfold DiffInvariantAt
  simp only [if_neg (by decide : (4 : ℕ) ≠ 0),
              if_neg (by decide : (4 : ℕ) ≠ 2)]
  intro h_all
  have h := h_all 1 0 0
  rw [perturbed_pathB_residual_a4_at_unit_R_sq] at h
  exact hδ h

/-- A shift larger than `10⁻¹²` gives a difference larger than `10⁻¹²` at `R² = 1`. -/
theorem perturbed_residual_exceeds_path_b_tolerance
    {N_f δ : ℝ} (hδ : (1 : ℝ) / 10 ^ (12 : ℕ) < |δ|) :
    (1 : ℝ) / 10 ^ (12 : ℕ) <
      |pathB_residual_a4 (perturbedCoefBundle N_f δ) N_f 1 0 0| := by
  rw [perturbed_pathB_residual_a4_at_unit_R_sq]
  exact hδ

/-! ## §8. The three orders together -/

/-- `DiffInvariantAt` at the orders 0, 2 and 4. Only order 4 has content. -/
def H_NonlinearDiffInvariance
    (L : EffectiveLagrangianCoefs) (N_f : ℝ) : Prop :=
  DiffInvariantAt L N_f 0 ∧
  DiffInvariantAt L N_f 2 ∧
  DiffInvariantAt L N_f 4

/-- The Dirac coefficients satisfy `H_NonlinearDiffInvariance`. -/
theorem dirac_H_NonlinearDiffInvariance (N_f : ℝ) :
    H_NonlinearDiffInvariance (diracCoefBundle N_f) N_f := by
  refine ⟨?_, ?_, ?_⟩
  · exact dirac_diffInvariantAt_zero N_f
  · exact dirac_diffInvariantAt_two N_f
  · exact dirac_diffInvariantAt_four N_f

/-- Shifted coefficients do not satisfy `H_NonlinearDiffInvariance`, because they are not the Dirac values. -/
theorem perturbed_not_H_NonlinearDiffInvariance
    {N_f δ : ℝ} (hδ : δ ≠ 0) :
    ¬ H_NonlinearDiffInvariance (perturbedCoefBundle N_f δ) N_f := by
  intro ⟨_, _, h4⟩
  exact perturbed_not_diffInvariantAt_four hδ h4

/-! ## §9. Every choice of coefficients is a Lagrangian in Stelle's basis -/

/-- Every density in `R²`, `R_μν²` and `R_μνρσ²` is a combination of `R²`, the squared Weyl tensor and the
Gauss-Bonnet density. The change of basis does not select the Dirac coefficients. -/
theorem exists_stelle_coefficients (L : EffectiveLagrangianCoefs) :
    ∃ α β γ : ℝ, ∀ R_sq Ricci_sq Riemann_sq : ℝ,
      L.density_a4 R_sq Ricci_sq Riemann_sq
        = α * R_sq + β * weylSquared4D R_sq Ricci_sq Riemann_sq
          + γ * gaussBonnet4D R_sq Ricci_sq Riemann_sq := by
  refine ⟨L.a4_R_sq - (4 * L.a4_Riemann_sq + L.a4_Ricci_sq) / 2 / 3
      + (2 * L.a4_Riemann_sq + L.a4_Ricci_sq) / 2, (4 * L.a4_Riemann_sq + L.a4_Ricci_sq) / 2,
      -(2 * L.a4_Riemann_sq + L.a4_Ricci_sq) / 2, fun a b c => ?_⟩
  unfold EffectiveLagrangianCoefs.density_a4 weylSquared4D gaussBonnet4D
  ring

/-- The coefficients of one minimally coupled massless real scalar field, with `a₄` proportional to
`(5, -2, 2)/360`. -/
def scalarCoefBundle : EffectiveLagrangianCoefs where
  a0            := fourPiSqInv
  a2_R          := fourPiSqInv / 6
  a4_R_sq       := fourPiSqInv * (5 / 360)
  a4_Ricci_sq   := fourPiSqInv * (-2 / 360)
  a4_Riemann_sq := fourPiSqInv * (2 / 360)

/-- **A scalar field fails the predicate for every `N_f`.** Its `R²` and `R_μνρσ²` coefficients have the
same sign, and the Dirac ones have opposite signs. Its effective Lagrangian is diffeomorphism
invariant, so `DiffInvariantAt` does not express diffeomorphism invariance. -/
theorem scalar_not_diffInvariantAt_four (N_f : ℝ) : ¬ DiffInvariantAt scalarCoefBundle N_f 4 := by
  rw [diff_invariance_a4_iff_basis_consistent]
  intro h
  have h1 := h 1 0 0
  have h2 := h 0 0 1
  rw [← a4_density_eq_a4_density_in_RC2GB_basis] at h1 h2
  simp only [EffectiveLagrangianCoefs.density_a4, scalarCoefBundle, a4_density,
    a4_R_sq_coef, a4_Riemann_sq_coef] at h1 h2
  have hc : fourPiSqInv * (7 / 72 + 1 / 72) = 0 := by linarith
  have : fourPiSqInv ≠ 0 := by
    have := fourPiSqInv_pos
    positivity
  simp [this] at hc
  norm_num at hc

end SKEFTHawking.NonlinearDiffInvariance

end
