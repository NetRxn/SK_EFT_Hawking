import SKEFTHawking.Basic
import SKEFTHawking.BundleRiemannAux
import Mathlib

/-!
# Cyclic Jacobi identity for `mlieBracket` and the first Bianchi identity

For a torsion-free covariant derivative on the tangent bundle, the curvature
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z` of `BundleRiemannAux` satisfies
`R(X, Y) Z + R(Y, Z) X + R(Z, X) Y = 0`. The proof reduces it to the cyclic Jacobi identity for the
Lie bracket of vector fields, which follows from Mathlib's `leibniz_identity_mlieBracket`.

## Main results

* `mlieBracket_neg_right_apply`, `mlieBracket_neg_left_apply`: the bracket with a negated field.
* `mlieBracket_cyclic_jacobi_apply`: the cyclic Jacobi identity at a point.
* `bundleRiemannAux_first_bianchi_torsionfree_apply`: the first Bianchi identity, for an operator that
  is additive on the three differences that occur.
* `IsCovariantDerivativeOn.neg`, `IsCovariantDerivativeOn.sub`: a covariant derivative respects
  negation and subtraction of differentiable sections.
* `bundleRiemannAux_first_bianchi_torsionfree_of_isCovariantDerivativeOn`: the first Bianchi identity
  for a covariant derivative.

## References

- P. Massot, M. Rothgang, H. Macbeth, `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative`.
- S. Gouëzel et al., `Mathlib.Geometry.Manifold.VectorField.LieBracket`.
- S. Kobayashi & K. Nomizu, *Foundations of Differential Geometry* Vol. I (1963), Theorem III.5.1.
- W. Klingenberg, *Riemannian Geometry* (2nd ed., 1995), §1.3.
-/

@[expose] public section

namespace SKEFTHawking.BundleRiemann

open Bundle NormedSpace
open VectorField
open scoped Manifold ContDiff Topology

/-! ## Variable section

We follow Bonn's `CovariantDerivative.Basic` setup. Note the
`[IsManifold I (minSmoothness 𝕜 3) M] [CompleteSpace E]` instances —
Mathlib's Leibniz section requires these.
-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (minSmoothness 𝕜 3) M] [CompleteSpace E]

/-! ## §1 Negation lemmas for `mlieBracket`

Mathlib ships `mlieBracket_const_smul_right` /
`mlieBracket_const_smul_left` (scalar multiplication in either argument
under a smoothness hypothesis), `mlieBracket_swap` / `_swap_apply`
(antisymmetry), but no direct pointwise negation-distribute lemma.

We derive the negation lemmas via `c := (-1 : 𝕜) • _ = -_` plus
`mlieBracket_const_smul_*`. The pointwise version requires `MDiffAt
(T% W) x` (resp. V); the section-level version needs section-level
differentiability.
-/

/-- Pointwise negation distribution in the second argument:
`[V, -W]_x = -[V, W]_x`. Derived from `mlieBracket_const_smul_right`
with `c := (-1 : 𝕜)` and `neg_one_smul`. -/
lemma mlieBracket_neg_right_apply
    {V W : Π x : M, TangentSpace I x} {x : M}
    (hW : MDiffAt (T% W) x) :
    mlieBracket I V (-W) x = -mlieBracket I V W x := by
  have h := mlieBracket_const_smul_right (V := V) (c := (-1 : 𝕜)) hW
  -- h : mlieBracket I V ((-1 : 𝕜) • W) x = (-1 : 𝕜) • mlieBracket I V W x
  -- (-1 : 𝕜) • W = -W and (-1 : 𝕜) • mlieBracket I V W x = -mlieBracket I V W x
  have eW : ((-1 : 𝕜) • W : Π x : M, TangentSpace I x) = -W := by
    funext y; exact neg_one_smul 𝕜 (W y)
  rw [eW] at h
  rw [h, neg_one_smul]

/-- Pointwise negation distribution in the first argument:
`[-V, W]_x = -[V, W]_x`. Derived from `mlieBracket_const_smul_left`
with `c := (-1 : 𝕜)` and `neg_one_smul`. -/
lemma mlieBracket_neg_left_apply
    {V W : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) :
    mlieBracket I (-V) W x = -mlieBracket I V W x := by
  have h := mlieBracket_const_smul_left (W := W) (c := (-1 : 𝕜)) hV
  have eV : ((-1 : 𝕜) • V : Π x : M, TangentSpace I x) = -V := by
    funext y; exact neg_one_smul 𝕜 (V y)
  rw [eV] at h
  rw [h, neg_one_smul]

/-! ## §2 Cyclic Jacobi for `mlieBracket`

Mathlib4 ships the Leibniz form `[U, [V, W]] = [[U, V], W] + [V, [U, W]]`
as `leibniz_identity_mlieBracket_apply`. The cyclic form
`[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0` is equivalent to Leibniz
via one application + outer-swap + inner-neg-distribute.

**Derivation.** From Leibniz:
  `[X, [Y, Z]] = [[X, Y], Z] + [Y, [X, Z]]`.
Apply `mlieBracket_swap_apply` to the first RHS term:
  `[[X, Y], Z] = -[Z, [X, Y]]`.
Apply `mlieBracket_swap` to the inner of the second RHS term, then
distribute via `mlieBracket_neg_right_apply`:
  `[Y, [X, Z]] = [Y, -[Z, X]] = -[Y, [Z, X]]`.
Substituting:
  `[X, [Y, Z]] = -[Z, [X, Y]] - [Y, [Z, X]]`,
i.e., `[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0`. □
-/

/-- Pointwise cyclic Jacobi identity for the manifold Lie bracket:
`[X, [Y, Z]]_x + [Y, [Z, X]]_x + [Z, [X, Y]]_x = 0`.

Requires `CMDiffAt (minSmoothness 𝕜 2)` for X, Y, Z (matching the Leibniz
hypothesis) and `MDiffAt` for the inner brackets `[Z, X]` (used to
apply `mlieBracket_neg_right_apply` after the inner outer-swap). -/
theorem mlieBracket_cyclic_jacobi_apply
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : CMDiffAt (minSmoothness 𝕜 2) (T% X) x)
    (hY : CMDiffAt (minSmoothness 𝕜 2) (T% Y) x)
    (hZ : CMDiffAt (minSmoothness 𝕜 2) (T% Z) x)
    (hZX_diff : MDiffAt (T% (mlieBracket I Z X)) x) :
    mlieBracket I X (mlieBracket I Y Z) x +
      mlieBracket I Y (mlieBracket I Z X) x +
      mlieBracket I Z (mlieBracket I X Y) x = 0 := by
  -- Leibniz at (X, Y, Z): [X,[Y,Z]] = [[X,Y],Z] + [Y,[X,Z]]
  have hLeib : mlieBracket I X (mlieBracket I Y Z) x =
      mlieBracket I (mlieBracket I X Y) Z x +
        mlieBracket I Y (mlieBracket I X Z) x :=
    leibniz_identity_mlieBracket_apply hX hY hZ
  -- Outer swap: [[X,Y],Z]_x = -[Z,[X,Y]]_x
  have hOuter : mlieBracket I (mlieBracket I X Y) Z x =
      -mlieBracket I Z (mlieBracket I X Y) x :=
    mlieBracket_swap_apply
  -- Inner swap (section-level, no smoothness): [X,Z] = -[Z,X]
  have hInner : mlieBracket I X Z = -mlieBracket I Z X := mlieBracket_swap
  -- Distribute negation through outer Y-bracket: [Y,-[Z,X]]_x = -[Y,[Z,X]]_x
  have hDist : mlieBracket I Y (mlieBracket I X Z) x =
      -mlieBracket I Y (mlieBracket I Z X) x := by
    rw [hInner]
    exact mlieBracket_neg_right_apply hZX_diff
  -- Combine: [X,[Y,Z]]_x = -[Z,[X,Y]]_x - [Y,[Z,X]]_x
  rw [hLeib, hOuter, hDist]
  abel

/-! ## §3 Abstract bundle-level first Bianchi (V := TangentSpace I)

For `cov` a covariant derivative on the tangent bundle, the cyclic
Bianchi sum `R(X, Y) Z + R(Y, Z) X + R(Z, X) Y = 0` follows from
torsion-freeness via three regroupings:

```
   R(X,Y)Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_{[X,Y]} Z
   R(Y,Z)X = ∇_Y ∇_Z X − ∇_Z ∇_Y X − ∇_{[Y,Z]} X
   R(Z,X)Y = ∇_Z ∇_X Y − ∇_X ∇_Z Y − ∇_{[Z,X]} Y
```
Sum and regroup by `∇_X, ∇_Y, ∇_Z`:
```
   (∇_X(∇_Y Z − ∇_Z Y)) − ∇_{[Y,Z]} X
 + (∇_Y(∇_Z X − ∇_X Z)) − ∇_{[Z,X]} Y
 + (∇_Z(∇_X Y − ∇_Y X)) − ∇_{[X,Y]} Z
```
Apply torsion-free (`∇_Y Z − ∇_Z Y = [Y,Z]` etc.) at each section
argument, where `X`, `Y`, `Z` are differentiable at every point:
```
 = ∇_X[Y,Z] − ∇_{[Y,Z]} X + ∇_Y[Z,X] − ∇_{[Z,X]} Y + ∇_Z[X,Y] − ∇_{[X,Y]} Z
```
Apply torsion-free again pairwise:
```
 = [X,[Y,Z]] + [Y,[Z,X]] + [Z,[X,Y]] = 0
```
by cyclic Jacobi.

**Additivity.** The regrouping uses `cov (σ - τ) x = cov σ x - cov τ x` for three pairs of fields
only: the two derivatives of each inner difference. The theorem asks for these three equations.
Additivity for all fields is a stronger demand that a covariant derivative need not meet on fields
that are not differentiable.
-/

/-- **First Bianchi identity for a torsion-free connection on the tangent bundle.** Suppose
`cov W y (V y) − cov V y (W y) = mlieBracket I V W y` whenever `V` and `W` are differentiable at `y`,
the fields `X`, `Y`, `Z` are differentiable and of class `C^(minSmoothness 𝕜 2)` at `x`, which is `C²`
over `ℝ`, their brackets are differentiable at `x`, and `cov` is additive at `x` on the three pairs of
fields that occur. Then `R(X,Y)Z + R(Y,Z)X + R(Z,X)Y = 0` at
`x`. Torsion-freeness is asked of differentiable fields only, as in Mathlib's `torsion_eq_zero_iff`. -/
theorem bundleRiemannAux_first_bianchi_torsionfree_apply
    (cov : (Π x : M, TangentSpace I x) →
            (Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x))
    (htf : ∀ (V W : Π x : M, TangentSpace I x) (x : M), MDiffAt (T% V) x → MDiffAt (T% W) x →
            cov W x (V x) - cov V x (W x) = mlieBracket I V W x)
    (X Y Z : Π x : M, TangentSpace I x) (x : M)
    (dX : MDiff (T% X)) (dY : MDiff (T% Y)) (dZ : MDiff (T% Z))
    (hX : CMDiffAt (minSmoothness 𝕜 2) (T% X) x)
    (hY : CMDiffAt (minSmoothness 𝕜 2) (T% Y) x)
    (hZ : CMDiffAt (minSmoothness 𝕜 2) (T% Z) x)
    (hYZ_diff : MDiffAt (T% (mlieBracket I Y Z)) x)
    (hZX_diff : MDiffAt (T% (mlieBracket I Z X)) x)
    (hXY_diff : MDiffAt (T% (mlieBracket I X Y)) x)
    (hYZ : cov ((fun y => cov Z y (Y y)) - fun y => cov Y y (Z y)) x
      = cov (fun y => cov Z y (Y y)) x - cov (fun y => cov Y y (Z y)) x)
    (hZX : cov ((fun y => cov X y (Z y)) - fun y => cov Z y (X y)) x
      = cov (fun y => cov X y (Z y)) x - cov (fun y => cov Z y (X y)) x)
    (hXY : cov ((fun y => cov Y y (X y)) - fun y => cov X y (Y y)) x
      = cov (fun y => cov Y y (X y)) x - cov (fun y => cov X y (Y y)) x) :
    BundleRiemannAux.bundleRiemannAux cov X Y Z x +
      BundleRiemannAux.bundleRiemannAux cov Y Z X x +
      BundleRiemannAux.bundleRiemannAux cov Z X Y x = 0 := by
  unfold BundleRiemannAux.bundleRiemannAux
  -- Inner-section equalities from torsion-free (3 instances):
  have hYZ_sec :
      ((fun y => cov Z y (Y y)) - (fun y => cov Y y (Z y))
          : Π x : M, TangentSpace I x) = mlieBracket I Y Z := by
    funext y; exact htf Y Z y (dY y) (dZ y)
  have hZX_sec :
      ((fun y => cov X y (Z y)) - (fun y => cov Z y (X y))
          : Π x : M, TangentSpace I x) = mlieBracket I Z X := by
    funext y; exact htf Z X y (dZ y) (dX y)
  have hXY_sec :
      ((fun y => cov Y y (X y)) - (fun y => cov X y (Y y))
          : Π x : M, TangentSpace I x) = mlieBracket I X Y := by
    funext y; exact htf X Y y (dX y) (dY y)
  -- Per-axis "group" equality: pairing the two double-derivative terms
  -- with the matching connection-on-bracket term collapses to a
  -- bracket-of-brackets via two htf applications.
  have hX_grp :
      cov (fun y => cov Z y (Y y)) x (X x) - cov (fun y => cov Y y (Z y)) x (X x)
        - cov X x (mlieBracket I Y Z x) = mlieBracket I X (mlieBracket I Y Z) x := by
    have h1 : cov (fun y => cov Z y (Y y)) x (X x) - cov (fun y => cov Y y (Z y)) x (X x)
            = cov (mlieBracket I Y Z) x (X x) := by
      rw [← sub_apply, ← hYZ, hYZ_sec]
    rw [h1]
    exact htf X (mlieBracket I Y Z) x (dX x) hYZ_diff
  have hY_grp :
      cov (fun y => cov X y (Z y)) x (Y x) - cov (fun y => cov Z y (X y)) x (Y x)
        - cov Y x (mlieBracket I Z X x) = mlieBracket I Y (mlieBracket I Z X) x := by
    have h1 : cov (fun y => cov X y (Z y)) x (Y x) - cov (fun y => cov Z y (X y)) x (Y x)
            = cov (mlieBracket I Z X) x (Y x) := by
      rw [← sub_apply, ← hZX, hZX_sec]
    rw [h1]
    exact htf Y (mlieBracket I Z X) x (dY x) hZX_diff
  have hZ_grp :
      cov (fun y => cov Y y (X y)) x (Z x) - cov (fun y => cov X y (Y y)) x (Z x)
        - cov Z x (mlieBracket I X Y x) = mlieBracket I Z (mlieBracket I X Y) x := by
    have h1 : cov (fun y => cov Y y (X y)) x (Z x) - cov (fun y => cov X y (Y y)) x (Z x)
            = cov (mlieBracket I X Y) x (Z x) := by
      rw [← sub_apply, ← hXY, hXY_sec]
    rw [h1]
    exact htf Z (mlieBracket I X Y) x (dZ x) hXY_diff
  -- Cyclic Jacobi for mlieBracket:
  have hCJ := mlieBracket_cyclic_jacobi_apply hX hY hZ hZX_diff
  -- Rearrange the cyclic-bundleRiemann sum into the three groups, then
  -- substitute the group equalities, then close via cyclic Jacobi.
  linear_combination (norm := abel)
    hX_grp + hY_grp + hZ_grp + hCJ

/-! ## §4 The identity for a covariant derivative

`IsCovariantDerivativeOn` gives additivity on differentiable sections, and the Leibniz rule gives
`cov (-σ) x = -cov σ x`. Together they supply the additivity that §3 assumes.
-/

omit [IsManifold I (minSmoothness 𝕜 3) M] [CompleteSpace E] in
/-- Negation in the section argument: for a covariant derivative `cov` on
a vector bundle (Bonn's `IsCovariantDerivativeOn`), and a differentiable
section `σ`, we have `cov (-σ) x = -cov σ x`.

Derived from `IsCovariantDerivativeOn.smul_const` (Bonn API at
`Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean:210`)
applied with scalar `a := -1`, plus `neg_one_smul`. -/
lemma _root_.IsCovariantDerivativeOn.neg
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
    [∀ x : M, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V]
    {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}
    (hcov : IsCovariantDerivativeOn F cov Set.univ)
    {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) :
    cov (-σ) x = -cov σ x := by
  have h := hcov.smul_const (-1 : 𝕜) hσ
  -- h : cov ((-1 : 𝕜) • σ) x = (-1 : 𝕜) • cov σ x
  -- Convert (-1 : 𝕜) • σ = -σ (Pi level) and (-1 : 𝕜) • _ = -_ (codomain).
  have eσ : ((-1 : 𝕜) • σ : Π y : M, V y) = -σ := by
    funext y; exact neg_one_smul 𝕜 (σ y)
  rw [eσ] at h
  rw [h, neg_one_smul]

omit [IsManifold I (minSmoothness 𝕜 3) M] [CompleteSpace E] in
/-- Subtraction in the section argument: for a covariant derivative `cov`
and differentiable sections `σ, τ`, `cov (σ - τ) x = cov σ x - cov τ x`.

Follows from `IsCovariantDerivativeOn.add` and `IsCovariantDerivativeOn.neg`. -/
lemma _root_.IsCovariantDerivativeOn.sub
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
    [∀ x : M, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V]
    {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}
    (hcov : IsCovariantDerivativeOn F cov Set.univ)
    {σ τ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    cov (σ - τ) x = cov σ x - cov τ x := by
  -- σ - τ = σ + (-τ); -τ is differentiable when τ is.
  rw [sub_eq_add_neg]
  have hnegτ : MDiffAt (T% (-τ)) x := mdifferentiableAt_neg_section hτ
  rw [hcov.add hσ hnegτ, hcov.neg hτ, sub_eq_add_neg]

/-! ## §4.1 First Bianchi identity for `IsCovariantDerivativeOn` -/

/-- The first Bianchi identity for a torsion-free covariant derivative. The three additivity
equations of `bundleRiemannAux_first_bianchi_torsionfree_apply` follow from the covariant derivative
rules when the six fields `cov · (·)` are differentiable at `x`, and so does differentiability of the
three brackets, each of which is a difference of two of these fields. -/
theorem bundleRiemannAux_first_bianchi_torsionfree_of_isCovariantDerivativeOn
    (cov : (Π x : M, TangentSpace I x) →
            (Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x))
    (hcov : IsCovariantDerivativeOn E cov Set.univ)
    (htf : ∀ (V W : Π x : M, TangentSpace I x) (x : M), MDiffAt (T% V) x → MDiffAt (T% W) x →
            cov W x (V x) - cov V x (W x) = mlieBracket I V W x)
    (X Y Z : Π x : M, TangentSpace I x) (x : M)
    (dX : MDiff (T% X)) (dY : MDiff (T% Y)) (dZ : MDiff (T% Z))
    (hX : CMDiffAt (minSmoothness 𝕜 2) (T% X) x)
    (hY : CMDiffAt (minSmoothness 𝕜 2) (T% Y) x)
    (hZ : CMDiffAt (minSmoothness 𝕜 2) (T% Z) x)
    (h_YZ_sec : MDiffAt (T% (fun y => cov Z y (Y y))) x)
    (h_ZY_sec : MDiffAt (T% (fun y => cov Y y (Z y))) x)
    (h_XZ_sec : MDiffAt (T% (fun y => cov Z y (X y))) x)
    (h_ZX_sec : MDiffAt (T% (fun y => cov X y (Z y))) x)
    (h_YX_sec : MDiffAt (T% (fun y => cov X y (Y y))) x)
    (h_XY_sec : MDiffAt (T% (fun y => cov Y y (X y))) x) :
    BundleRiemannAux.bundleRiemannAux cov X Y Z x +
      BundleRiemannAux.bundleRiemannAux cov Y Z X x +
      BundleRiemannAux.bundleRiemannAux cov Z X Y x = 0 := by
  have bracket : ∀ V W : Π x : M, TangentSpace I x, MDiff (T% V) → MDiff (T% W) →
      MDiffAt (T% (fun y => cov W y (V y))) x → MDiffAt (T% (fun y => cov V y (W y))) x →
      MDiffAt (T% (mlieBracket I V W)) x := by
    intro V W dV dW h₁ h₂
    have e : mlieBracket I V W = (fun y => cov W y (V y)) + -(fun y => cov V y (W y)) := by
      funext y
      rw [← htf V W y (dV y) (dW y), sub_eq_add_neg]
      rfl
    rw [e]
    exact mdifferentiableAt_add_section h₁ (mdifferentiableAt_neg_section h₂)
  exact bundleRiemannAux_first_bianchi_torsionfree_apply cov htf X Y Z x dX dY dZ hX hY hZ
    (bracket Y Z dY dZ h_YZ_sec h_ZY_sec) (bracket Z X dZ dX h_ZX_sec h_XZ_sec)
    (bracket X Y dX dY h_XY_sec h_YX_sec)
    (hcov.sub h_YZ_sec h_ZY_sec) (hcov.sub h_ZX_sec h_XZ_sec) (hcov.sub h_XY_sec h_YX_sec)

/-! ## §5 Module marker -/

/-- Module marker. -/
theorem _phase6f_w8_session4_module_summary_marker : True := trivial

end SKEFTHawking.BundleRiemann

end
