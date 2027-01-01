/-
Copyright (c) 2026 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.

A monotone function with equal end values is constant, and a consequence
for two functions of one variable.

**This module is superseded** by `MazurRobinsonIdentity.lean`. It does not
prove the Mazur rigidity theorem, not even in one variable: the sign it
needs is a hypothesis here, and the classical argument does not give that
sign, see the docstring of `ernst_potential_coincidence`. What is proved is
`mazur_monotone_rigidity`, a function that does not decrease on an interval
and has equal end values is constant there, and its application to
`(σ_1 - σ_2)²`.

**The classical argument, for orientation** (P. O. Mazur, J. Phys. A 15,
3173 (1982), reference from memory; Bunting 1983 PhD thesis; Robinson 1975
Phys. Rev. Lett. 34, 905): the Mazur identity for two Ernst potentials
`σ_1, σ_2` of vacuum stationary axisymmetric solutions:

    ∇·J = ‖∂Σ‖²  ≥  0,

where `Σ` is the Hermitian-matrix-valued σ-model invariant constructed
from `σ_1, σ_2`. Integrating over the spacetime exterior + applying
divergence theorem, the boundary integral (asymptotic flatness +
horizon + axis) vanishes, hence `‖∂Σ‖² ≡ 0`, hence `Σ` is constant,
hence `σ_1, σ_2` differ by a gauge transformation that is the identity
under the shared boundary data. None of this is proved here. The
statement of this module is only

    f' ≥ 0  ∧  f(0) = f(L)  ⟹  f ≡ f(0)  on [0, L],

used with `f := (σ_1 - σ_2)²`.

**Pointer:** the divergence identity itself, and uniqueness derived from
the field equations in one and two variables with the Kerr pair as an
instance, are in `MazurRobinsonIdentity.lean`. The monotonicity assumed
in this file is not what the identity gives, see the docstring of
`ernst_potential_coincidence`.

**Bundle-target alignment:** lifts as **D3 §27** (the no-hair section
of the correctness-push bundle) per `PAPER_DRAFT_MAPPING.md` Phase 6g
addendum. Cross-bridge to the existing 6g.6 algebraic-precedent
`NoHairTheorem.KerrFamilyParams` infrastructure.
-/
import SKEFTHawking.NoHairTheorem
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace SKEFTHawking.MazurSigmaModelRigidity

open Set
open SKEFTHawking.NoHairTheorem

/-! ## §1 The monotonicity hypothesis

A real-valued function on `[0, L]` with a non-negative derivative in the
interior. Equal end values force it to be constant (§2).
-/

/--
**`IsMazurMonotone f L`:** the curve-level Mazur monotonicity
hypothesis on the parametric interval `[0, L]`. The function
`f : ℝ → ℝ` has explicit derivative `f' : ℝ → ℝ` on the open interior
`(0, L)` with:
- `domain_nonneg` — `0 ≤ L` (the interval is non-degenerate);
- `continuous_on_param` — `f` is continuous on `[0, L]`;
- `hasDerivAt_interior` — `f` has derivative `f'(λ)` at every
  `λ ∈ (0, L)`;
- `deriv_nonneg` — `f'(λ) ≥ 0` on `(0, L)`.

The name recalls the identity `∇·J = ‖∂Σ‖² ≥ 0`. That identity gives a sign
for a divergence, a second-order expression, and not for a first derivative
along a curve, so `deriv_nonneg` does not follow from it.
-/
structure IsMazurMonotone (f f' : ℝ → ℝ) (L : ℝ) : Prop where
  /-- The parametric interval `[0, L]` is non-degenerate. -/
  domain_nonneg : (0 : ℝ) ≤ L
  /-- Continuity on the closed parametric interval. -/
  continuous_on_param : ContinuousOn f (Set.Icc (0 : ℝ) L)
  /-- Differentiability + explicit derivative on the open interior. -/
  hasDerivAt_interior : ∀ lam ∈ Set.Ioo (0 : ℝ) L, HasDerivAt f (f' lam) lam
  /-- The sign hypothesis: `f'(λ) ≥ 0` on `(0, L)`. -/
  deriv_nonneg : ∀ lam ∈ Set.Ioo (0 : ℝ) L, 0 ≤ f' lam

/-! ## §2 A monotone function with equal end values is constant

Under `IsMazurMonotone f f' L` and `f(0) = f(L)`, `f` is constant on
`[0, L]`.
-/

/--
**A monotone function with equal end values is constant.** Under
`IsMazurMonotone f f' L` and `f(0) = f(L)`, the function `f` is constant
on `[0, L]`. This is elementary analysis and holds no part of the σ-model
argument.

**Proof:** apply `monotoneOn_of_deriv_nonneg` on the convex set
`Icc 0 L` to obtain `MonotoneOn f (Icc 0 L)`. Then for `λ ∈ Icc 0 L`,
sandwich `f(0) ≤ f(λ) ≤ f(L) = f(0)` gives `f(λ) = f(0)`.
-/
theorem mazur_monotone_rigidity
    {f f' : ℝ → ℝ} {L : ℝ}
    (h : IsMazurMonotone f f' L) (h_boundary : f 0 = f L) :
    ∀ lam ∈ Set.Icc (0 : ℝ) L, f lam = f 0 := by
  -- Step 1: deriv (using the explicit derivative) is non-negative on interior
  have h_int_eq : interior (Icc (0 : ℝ) L) = Ioo 0 L := by
    by_cases hL_pos : 0 < L
    · exact interior_Icc
    · rw [not_lt] at hL_pos
      have hL_eq : L = 0 := le_antisymm hL_pos h.domain_nonneg
      simp [hL_eq]
  -- Step 2: DifferentiableOn on the interior
  have h_diff_on : DifferentiableOn ℝ f (interior (Icc (0 : ℝ) L)) := by
    rw [h_int_eq]
    intro x hx
    exact (h.hasDerivAt_interior x hx).differentiableAt.differentiableWithinAt
  -- Step 3: deriv f x ≥ 0 on interior
  have h_deriv_nonneg : ∀ x ∈ interior (Icc (0 : ℝ) L), 0 ≤ deriv f x := by
    intro x hx
    rw [h_int_eq] at hx
    rw [(h.hasDerivAt_interior x hx).deriv]
    exact h.deriv_nonneg x hx
  -- Step 4: MonotoneOn f (Icc 0 L)
  have h_mono : MonotoneOn f (Icc (0 : ℝ) L) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 L) h.continuous_on_param h_diff_on h_deriv_nonneg
  -- Step 5: sandwich
  intro lam hlam
  have h_zero_in : (0 : ℝ) ∈ Icc 0 L := ⟨le_refl _, h.domain_nonneg⟩
  have h_L_in : L ∈ Icc (0 : ℝ) L := ⟨h.domain_nonneg, le_refl _⟩
  have h_low : f 0 ≤ f lam := h_mono h_zero_in hlam hlam.1
  have h_high : f lam ≤ f L := h_mono hlam h_L_in hlam.2
  linarith [h_boundary ▸ h_high, h_low]

/-! ## §3 Ernst-potential coincidence corollary

Two functions with equal end values whose squared difference does not
decrease are equal. Superseded, see `ernst_potential_coincidence`.
-/

/--
**`IsErnstPotentialPair σ_1 σ_2 e' L`:** two functions
`σ_1, σ_2 : ℝ → ℝ` with
- the energy `e := (σ_1 − σ_2)²` is `IsMazurMonotone` with the explicit
  derivative `e' : ℝ → ℝ`;
- the boundary values match: `σ_1(0) = σ_2(0)` and `σ_1(L) = σ_2(L)`.

No field equation enters, and the hypotheses already force `σ_1 = σ_2` on
`[0, L]`, see `ernst_potential_coincidence`.
-/
structure IsErnstPotentialPair (σ_1 σ_2 e' : ℝ → ℝ) (L : ℝ) : Prop where
  /-- The Mazur energy `e := (σ_1 − σ_2)²` satisfies
  `IsMazurMonotone`. -/
  energy_mazur : IsMazurMonotone (fun lam => (σ_1 lam - σ_2 lam)^2) e' L
  /-- Boundary matching at `λ = 0`. -/
  match_zero : σ_1 0 = σ_2 0
  /-- Boundary matching at `λ = L`. -/
  match_L : σ_1 L = σ_2 L

/--
**Coincidence of the two functions.** Under `IsErnstPotentialPair σ_1 σ_2 e' L`
the functions `σ_1` and `σ_2` coincide on `[0, L]`.

**Proof:** `(σ_1 − σ_2)²` vanishes at both ends and is `IsMazurMonotone`,
so by `mazur_monotone_rigidity` it is constant on `[0, L]` and equal to its
end value `0`.

**Superseded** by `MazurRobinson.axialCurve_unique` (one variable) and
`MazurRobinson.axialSolution_unique_of_bounded` (two variables) in
`MazurRobinsonIdentity.lean`. The hypotheses here already force the
conclusion: `(σ_1 − σ_2)²` is non-negative, vanishes at both ends and is
assumed not to decrease, so it is zero, and no pair with `σ_1 ≠ σ_2` on
`[0, L]` satisfies `IsErnstPotentialPair`. No field equation enters. The
classical argument gives a sign for a second-order operator applied to
Robinson's function `S`, not for the first derivative of the squared
difference; the theorems named above prove that sign from the field
equations.
-/
theorem ernst_potential_coincidence
    {σ_1 σ_2 e' : ℝ → ℝ} {L : ℝ}
    (h : IsErnstPotentialPair σ_1 σ_2 e' L) :
    ∀ lam ∈ Set.Icc (0 : ℝ) L, σ_1 lam = σ_2 lam := by
  -- The Mazur energy at the boundary vanishes:
  have h_e_zero : (σ_1 0 - σ_2 0)^2 = 0 := by
    rw [h.match_zero]; ring
  have h_e_L : (σ_1 L - σ_2 L)^2 = 0 := by
    rw [h.match_L]; ring
  -- Boundary matching of the energy: e(0) = 0 = e(L), so e(0) = e(L)
  have h_e_boundary : (σ_1 0 - σ_2 0)^2 = (σ_1 L - σ_2 L)^2 := by
    rw [h_e_zero, h_e_L]
  -- Apply Mazur monotone-rigidity to the energy
  have h_e_const :=
    mazur_monotone_rigidity h.energy_mazur h_e_boundary
  -- For any λ ∈ Icc 0 L, e(λ) = e(0) = 0
  intro lam hlam
  have h_e_lam : (σ_1 lam - σ_2 lam)^2 = (σ_1 0 - σ_2 0)^2 := h_e_const lam hlam
  rw [h_e_zero] at h_e_lam
  -- (σ_1 lam - σ_2 lam)^2 = 0 ⟹ σ_1 lam - σ_2 lam = 0 ⟹ σ_1 lam = σ_2 lam
  have h_diff_zero : σ_1 lam - σ_2 lam = 0 := by
    have := sq_eq_zero_iff.mp h_e_lam
    exact this
  linarith

/-! ## §4 The parameters of the Kerr family -/

/--
**A member of `KerrFamilyParams` is determined by `(M, J)`.** This is
extensionality of the structure, whose other two fields are propositions.
It says nothing about solutions of the field equations.
-/
theorem kerrFamilyParams_unique_from_M_J
    {k_1 k_2 : KerrFamilyParams}
    (h_M : k_1.M = k_2.M) (h_J : k_1.J = k_2.J) :
    k_1 = k_2 := by
  cases k_1
  cases k_2
  congr 1

/-! ## §5 Trivial instances

Constant functions satisfy `IsMazurMonotone`, and a pair of identical
functions satisfies `IsErnstPotentialPair`. By
`ernst_potential_coincidence` a pair in `IsErnstPotentialPair` is always
identical on `[0, L]`.
-/

/--
The constant function `fun _ => c` satisfies `IsMazurMonotone` on `[0, L]`
(for `0 ≤ L`) with the zero derivative.
-/
theorem const_isMazurMonotone (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IsMazurMonotone (fun _ => c) (fun _ => 0) L where
  domain_nonneg := hL
  continuous_on_param := continuous_const.continuousOn
  hasDerivAt_interior := fun _ _ => hasDerivAt_const _ _
  deriv_nonneg := fun _ _ => le_refl _

/--
Identical functions `σ_1 = σ_2 = σ` satisfy `IsErnstPotentialPair`, with
energy zero.
-/
theorem identical_isErnstPotentialPair
    (σ : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IsErnstPotentialPair σ σ (fun _ => 0) L where
  energy_mazur := by
    have h_zero : (fun lam => (σ lam - σ lam)^2) = (fun _ => (0 : ℝ)) := by
      funext lam
      ring
    rw [h_zero]
    exact const_isMazurMonotone 0 hL
  match_zero := rfl
  match_L := rfl


/-! ## §6 Module summary marker

Superseded by `MazurRobinsonIdentity.lean`. Declarations:

- `IsMazurMonotone`, `mazur_monotone_rigidity`: a function with
  non-negative derivative and equal end values is constant.
- `IsErnstPotentialPair`, `ernst_potential_coincidence`: two functions with
  equal end values whose squared difference does not decrease are equal.
- `kerrFamilyParams_unique_from_M_J`: extensionality of
  `KerrFamilyParams`.
- `const_isMazurMonotone`, `identical_isErnstPotentialPair`: trivial
  instances.

**Bundle-target alignment:** D3 §27 (the no-hair section) per
`PAPER_DRAFT_MAPPING.md` Phase 6g addendum.
-/
theorem _phase6g_w9_session2_module_summary_marker : True := trivial

end SKEFTHawking.MazurSigmaModelRigidity
