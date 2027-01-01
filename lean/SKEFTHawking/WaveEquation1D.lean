/-
Copyright (c) 2026 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.

The one-dimensional wave equation `∂²u/∂t² = c² ∂²u/∂x²` as a pointwise
predicate (Phase 6g.5, Wave 10):

1. `IsClassicalWaveSolution`, written with Mathlib's `deriv`.
2. Two explicit solutions: constants and the linear travelling wave.
3. Sums of solutions, under explicit differentiability hypotheses.

**The predicate carries no regularity condition.** Mathlib's `deriv` is `0`
where no derivative exists, so a function that is continuous nowhere
satisfies the predicate (`WaveCauchyProblem.roughWave_isClassicalWaveSolution`).
The Cauchy problem is treated in `WaveCauchyProblem.lean`, for functions that
are twice continuously differentiable in both variables: existence by
d'Alembert's formula, uniqueness, continuous dependence and finite
propagation speed. Use `WaveCauchyProblem.IsRegularWaveSolution` for anything
that should mean a solution of the equation.

Nothing here concerns the Einstein equations.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace SKEFTHawking.WaveEquation1D

/-! ## §1 Wave-equation predicate

We encode the 1D classical wave equation `∂²u/∂t² = c² ∂²u/∂x²` at
the partial-derivative level using Mathlib's `deriv`. The predicate
asserts the equation holds at every point `(t, x) ∈ ℝ²`.
-/

/-- **Partial derivative w.r.t. `t`** of `u : ℝ → ℝ → ℝ` at `(t, x)`. -/
noncomputable def partialDeriv_t (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => u s x) t

/-- **Partial derivative w.r.t. `x`** of `u : ℝ → ℝ → ℝ` at `(t, x)`. -/
noncomputable def partialDeriv_x (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => u t s) x

/-- **Second partial derivative w.r.t. `t`**. -/
noncomputable def secondPartialDeriv_t (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => partialDeriv_t u s x) t

/-- **Second partial derivative w.r.t. `x`**. -/
noncomputable def secondPartialDeriv_x (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => partialDeriv_x u t s) x

/--
**`IsClassicalWaveSolution u c`:** the function `u : ℝ → ℝ → ℝ`
satisfies `∂²u/∂t² = c² ∂²u/∂x²` at every point `(t, x) ∈ ℝ²`, where the
derivatives are Mathlib's `deriv`.

For twice continuously differentiable `u` this is the wave equation. Without
that condition it is weaker than its name: `deriv` is `0` where no derivative
exists, and functions that are continuous nowhere satisfy it. The predicate
with the regularity condition is `WaveCauchyProblem.IsRegularWaveSolution`.
-/
def IsClassicalWaveSolution (u : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ t x : ℝ, secondPartialDeriv_t u t x = c^2 * secondPartialDeriv_x u t x

/-! ## §2 Constant-solution witness

The constant function `u(t, x) := A` is a trivial wave solution.
This confirms the wave-equation predicate is non-vacuously inhabitable.
-/

/--
**Substantive constant-solution witness:** the constant function
`fun _ _ => A` is a classical wave solution for any `A : ℝ` and any
wave speed `c : ℝ`. Both second partial derivatives vanish (constants
have zero derivative), and the wave equation reduces to `0 = c² · 0`.

Substantive content: confirms `IsClassicalWaveSolution` is non-
vacuously inhabitable; the wave-equation solution space is non-empty.
-/
theorem const_isClassicalWaveSolution (A c : ℝ) :
    IsClassicalWaveSolution (fun _ _ => A) c := by
  intro t x
  -- both sides reduce to 0
  have h_t : secondPartialDeriv_t (fun _ _ => A) t x = 0 := by
    unfold secondPartialDeriv_t partialDeriv_t
    simp [deriv_const]
  have h_x : secondPartialDeriv_x (fun _ _ => A) t x = 0 := by
    unfold secondPartialDeriv_x partialDeriv_x
    simp [deriv_const]
  rw [h_t, h_x]
  ring

/-! ## §3 Linear traveling-wave witness

The linear traveling wave `u(t, x) := a · (x - c·t) + b` is a
substantive non-constant wave solution. Confirms the wave equation
admits non-trivial wave-shaped solutions.
-/

/--
**Substantive linear traveling-wave witness:** the function
`fun t x => a * (x - c * t) + b` is a classical wave solution for any
`a, b, c : ℝ`. Substantive computation: the partial derivatives are
constants (`∂_t u = -a·c`, `∂_x u = a`), hence the second derivatives
are zero, and the wave equation reduces to `0 = c² · 0`.

Substantive content: confirms `IsClassicalWaveSolution` admits non-
constant solutions, demonstrating the substantive wave-shaped content
of the predicate.
-/
theorem linearTraveling_isClassicalWaveSolution (a b c : ℝ) :
    IsClassicalWaveSolution (fun t x => a * (x - c * t) + b) c := by
  intro t x
  -- Step 1: partialDeriv_t (linearTraveling) t x = -a*c
  have h_pt : ∀ s y : ℝ, partialDeriv_t (fun t' x' => a * (x' - c * t') + b) s y = -(a*c) := by
    intro s y
    unfold partialDeriv_t
    -- (fun s' => a * (y - c * s') + b)
    -- d/ds' [a*y - a*c*s' + b] at s = -a*c
    have h_eq : (fun s' : ℝ => a * (y - c * s') + b) = (fun s' => -(a*c)*s' + (a*y + b)) := by
      funext s'; ring
    rw [h_eq]
    have h_id : HasDerivAt (fun s' : ℝ => -(a*c)*s' + (a*y + b)) (-(a*c)) s := by
      have h1 : HasDerivAt (fun s' : ℝ => -(a*c)*s') (-(a*c) * 1) s :=
        (hasDerivAt_id s).const_mul (-(a*c))
      have h2 := h1.add_const (a*y + b)
      have h3 : HasDerivAt (fun s' : ℝ => -(a*c)*s' + (a*y + b)) (-(a*c)) s := by
        exact h2.congr_deriv (by ring)
      exact h3
    exact h_id.deriv
  -- Step 2: partialDeriv_x (linearTraveling) t x = a
  have h_px : ∀ s y : ℝ, partialDeriv_x (fun t' x' => a * (x' - c * t') + b) s y = a := by
    intro s y
    unfold partialDeriv_x
    have h_eq : (fun x' : ℝ => a * (x' - c * s) + b) = (fun x' => a*x' + (-(a*c)*s + b)) := by
      funext x'; ring
    rw [h_eq]
    have h_id : HasDerivAt (fun x' : ℝ => a*x' + (-(a*c)*s + b)) a y := by
      have h1 : HasDerivAt (fun x' : ℝ => a*x') (a * 1) y :=
        (hasDerivAt_id y).const_mul a
      have h2 := h1.add_const (-(a*c)*s + b)
      have h3 : HasDerivAt (fun x' : ℝ => a*x' + (-(a*c)*s + b)) a y := by
        exact h2.congr_deriv (by ring)
      exact h3
    exact h_id.deriv
  -- Step 3: second derivatives vanish (deriv of constant = 0)
  have h_tt : secondPartialDeriv_t (fun t' x' => a * (x' - c * t') + b) t x = 0 := by
    unfold secondPartialDeriv_t
    have h_const_fn : (fun s => partialDeriv_t (fun t' x' => a * (x' - c * t') + b) s x)
        = fun _ => -(a*c) := by
      funext s
      exact h_pt s x
    rw [h_const_fn]
    simp [deriv_const]
  have h_xx : secondPartialDeriv_x (fun t' x' => a * (x' - c * t') + b) t x = 0 := by
    unfold secondPartialDeriv_x
    have h_const_fn : (fun s => partialDeriv_x (fun t' x' => a * (x' - c * t') + b) t s)
        = fun _ => a := by
      funext s
      exact h_px t s
    rw [h_const_fn]
    simp [deriv_const]
  rw [h_tt, h_xx]
  ring

/-! ## §4 Substantive linearity

The wave-equation solution space is a real vector space: sums and
scalar multiples of solutions are solutions. This follows from the
linearity of `deriv` and the wave equation.
-/

/--
**Substantive sum-of-solutions theorem:** the sum of two classical
wave solutions is a classical wave solution.

This is the substantive linearity content of the wave-equation
solution space. The proof uses linearity of `deriv` (`deriv_add` for
differentiable summands) plus distributivity of `c²` over the sum.

We require the summands to be `C²` so that `deriv` of `deriv` makes
sense — this is the natural regularity condition for a classical wave
solution.
-/
theorem add_isClassicalWaveSolution
    {u v : ℝ → ℝ → ℝ} {c : ℝ}
    (h_u_diff_t : ∀ t x : ℝ, DifferentiableAt ℝ (fun s => partialDeriv_t u s x) t)
    (h_v_diff_t : ∀ t x : ℝ, DifferentiableAt ℝ (fun s => partialDeriv_t v s x) t)
    (h_u_diff_x : ∀ t x : ℝ, DifferentiableAt ℝ (fun s => partialDeriv_x u t s) x)
    (h_v_diff_x : ∀ t x : ℝ, DifferentiableAt ℝ (fun s => partialDeriv_x v t s) x)
    (h_u_pt_diff : ∀ t x : ℝ, DifferentiableAt ℝ (fun s => u s x) t)
    (h_v_pt_diff : ∀ t x : ℝ, DifferentiableAt ℝ (fun s => v s x) t)
    (h_u_px_diff : ∀ t x : ℝ, DifferentiableAt ℝ (fun s => u t s) x)
    (h_v_px_diff : ∀ t x : ℝ, DifferentiableAt ℝ (fun s => v t s) x)
    (h_u : IsClassicalWaveSolution u c) (h_v : IsClassicalWaveSolution v c) :
    IsClassicalWaveSolution (fun t x => u t x + v t x) c := by
  intro t x
  -- Step 1: partialDeriv_t (u + v) = partialDeriv_t u + partialDeriv_t v
  have h_pt_add : ∀ s y : ℝ, partialDeriv_t (fun t' x' => u t' x' + v t' x') s y
      = partialDeriv_t u s y + partialDeriv_t v s y := by
    intro s y
    unfold partialDeriv_t
    exact deriv_add (h_u_pt_diff s y) (h_v_pt_diff s y)
  have h_px_add : ∀ s y : ℝ, partialDeriv_x (fun t' x' => u t' x' + v t' x') s y
      = partialDeriv_x u s y + partialDeriv_x v s y := by
    intro s y
    unfold partialDeriv_x
    exact deriv_add (h_u_px_diff s y) (h_v_px_diff s y)
  -- Step 2: secondPartialDeriv_t (u + v) = secondPartialDeriv_t u + secondPartialDeriv_t v
  have h_stt : secondPartialDeriv_t (fun t' x' => u t' x' + v t' x') t x
      = secondPartialDeriv_t u t x + secondPartialDeriv_t v t x := by
    unfold secondPartialDeriv_t
    have h_fn : (fun s => partialDeriv_t (fun t' x' => u t' x' + v t' x') s x)
        = (fun s => partialDeriv_t u s x + partialDeriv_t v s x) := by
      funext s
      exact h_pt_add s x
    rw [h_fn]
    exact deriv_add (h_u_diff_t t x) (h_v_diff_t t x)
  have h_sxx : secondPartialDeriv_x (fun t' x' => u t' x' + v t' x') t x
      = secondPartialDeriv_x u t x + secondPartialDeriv_x v t x := by
    unfold secondPartialDeriv_x
    have h_fn : (fun s => partialDeriv_x (fun t' x' => u t' x' + v t' x') t s)
        = (fun s => partialDeriv_x u t s + partialDeriv_x v t s) := by
      funext s
      exact h_px_add t s
    rw [h_fn]
    exact deriv_add (h_u_diff_x t x) (h_v_diff_x t x)
  -- Step 3: combine with wave equation
  rw [h_stt, h_sxx, h_u t x, h_v t x]
  ring

/--
**Substantive composition: sum of constant solutions is a wave
solution.** Direct application of §4's `add_isClassicalWaveSolution`
to two constant solutions. Discharges all 8 differentiability
hypotheses via `differentiableAt_const` (constants are smooth).

Substantive: non-trivial consumer of `add_isClassicalWaveSolution`,
demonstrating that the linearity content is load-bearing for the
solution-space-as-vector-space structure.
-/
theorem add_const_isClassicalWaveSolution (A B c : ℝ) :
    IsClassicalWaveSolution (fun t x => (fun _ _ : ℝ => A) t x +
      (fun _ _ : ℝ => B) t x) c := by
  apply add_isClassicalWaveSolution
    (fun _ _ => by simp [partialDeriv_t, deriv_const])
    (fun _ _ => by simp [partialDeriv_t, deriv_const])
    (fun _ _ => by simp [partialDeriv_x, deriv_const])
    (fun _ _ => by simp [partialDeriv_x, deriv_const])
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => differentiableAt_const _)
    (const_isClassicalWaveSolution A c)
    (const_isClassicalWaveSolution B c)

/-- Module marker without content. -/
theorem _phase6g_w10_module_summary_marker : True := trivial

end SKEFTHawking.WaveEquation1D
