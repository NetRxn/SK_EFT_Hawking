import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Closed coframe-aligned Maxwell ansatz in the draining-bathtub chart

The chart has coordinate order `(t, r, θ, z)`, with real constants `c, A, B`
and positive `c, r`. We expand the specified complex two-form in the acoustic
coframe and check its coordinate exterior derivative. Closedness on local
radial and axial slices, together with a shared mixed derivative, forces the
amplitude to vanish when `B ≠ 0`. When `B = 0` the amplitude `1/r` gives a
nonzero closed form for every positive radius.

The results assume the displayed ansatz. Curvature, principal-direction
alignment, the Hodge-star identity, and the mixed-partial regularity
of a general chart field are separate prerequisites.
-/

noncomputable section

namespace SKEFTHawking.DoubleCopy.AcousticMaxwell

open Filter
open scoped Topology

/-- Labels for the coordinate basis `(dt, dr, dθ, dz)`. -/
inductive Coordinate where
  | time
  | radial
  | angular
  | axial

open Coordinate

private def e₀ (c : ℝ) : Coordinate → ℂ
  | time => c
  | _ => 0

private def e₁ (A r : ℝ) : Coordinate → ℂ
  | time => -(A : ℂ) / r
  | radial => 1
  | _ => 0

private def e₂ (B r : ℝ) : Coordinate → ℂ
  | time => -(B : ℂ) / r
  | angular => r
  | _ => 0

private def e₃ : Coordinate → ℂ
  | axial => 1
  | _ => 0

private def wedge (a b : Coordinate → ℂ) (i j : Coordinate) : ℂ :=
  a i * b j - a j * b i

/-- Coordinate components of `f (e₀ ∧ e₁ + i e₂ ∧ e₃)` in the given coframe. -/
def alignedComponent (c A B r : ℝ) (f : ℂ) (i j : Coordinate) : ℂ :=
  f * (wedge (e₀ c) (e₁ A r) i j + Complex.I * wedge (e₂ B r) e₃ i j)

theorem aligned_components (c A B r : ℝ) (f : ℂ) :
    alignedComponent c A B r f time radial = (c : ℂ) * f ∧
    alignedComponent c A B r f time angular = 0 ∧
    alignedComponent c A B r f time axial = -Complex.I * B * f / r ∧
    alignedComponent c A B r f radial angular = 0 ∧
    alignedComponent c A B r f radial axial = 0 ∧
    alignedComponent c A B r f angular axial = Complex.I * r * f := by
  simp [alignedComponent, wedge, e₀, e₁, e₂, e₃]
  exact ⟨mul_comm _ _, by ring, by ring⟩

/-- A complex amplitude as a function of `(t, r, θ, z)`. -/
abbrev Amplitude := ℝ → ℝ → ℝ → ℝ → ℂ

/-- Differentiability on the four coordinate lines through the given point. -/
structure HasCoordinateDerivativesAt (f : Amplitude) (t r θ z : ℝ) : Prop where
  time : DifferentiableAt ℝ (fun x => f x r θ z) t
  radial : DifferentiableAt ℝ (fun x => f t x θ z) r
  angular : DifferentiableAt ℝ (fun x => f t r x z) θ
  axial : DifferentiableAt ℝ (fun x => f t r θ x) z

/-- Vanishing of the four ordered components of `dF` at `(t, r, θ, z)`.
Each component uses `∂ᵢ Fⱼₖ − ∂ⱼ Fᵢₖ + ∂ₖ Fᵢⱼ`. -/
def ClosedAt (c A B : ℝ) (f : Amplitude) (t r θ z : ℝ) : Prop :=
  let F (i j : Coordinate) (t r θ z : ℝ) := alignedComponent c A B r (f t r θ z) i j
  (deriv (fun x => F radial angular x r θ z) t -
    deriv (fun x => F time angular t x θ z) r +
    deriv (fun x => F time radial t r x z) θ = 0) ∧
  (deriv (fun x => F radial axial x r θ z) t -
    deriv (fun x => F time axial t x θ z) r +
    deriv (fun x => F time radial t r θ x) z = 0) ∧
  (deriv (fun x => F angular axial x r θ z) t -
    deriv (fun x => F time axial t r x z) θ +
    deriv (fun x => F time angular t r θ x) z = 0) ∧
  (deriv (fun x => F angular axial t x θ z) r -
    deriv (fun x => F radial axial t r x z) θ +
    deriv (fun x => F radial angular t r θ x) z = 0)

private theorem hasDerivAt_cast (r : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
  change HasDerivAt (⇑Complex.ofRealCLM) 1 r
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
    (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt

private theorem hasDerivAt_div_const {g : ℝ → ℂ} {x : ℝ} {g' : ℂ}
    (hg : HasDerivAt g g' x) (a b : ℂ) :
    HasDerivAt (fun s => a * g s / b) (a * g' / b) x := by
  simpa only [div_eq_mul_inv] using (hg.const_mul a).mul_const b⁻¹

/-- Coordinate closedness is equivalent to the four scalar amplitude equations. -/
theorem closedAt_iff (c A B : ℝ) (f : Amplitude) (t r θ z : ℝ) (hc : 0 < c) (hr : 0 < r)
    (hf : HasCoordinateDerivativesAt f t r θ z) :
    ClosedAt c A B f t r θ z ↔
      deriv (fun x => f t r x z) θ = 0 ∧
      deriv (fun x => f x r θ z) t = 0 ∧
      (r : ℂ) * deriv (fun x => f t x θ z) r + f t r θ z = 0 ∧
      (c : ℂ) * deriv (fun x => f t r θ x) z - 2 * Complex.I * B * f t r θ z / r ^ 2 = 0 := by
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hc₀ : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have ht := hf.time.hasDerivAt
  have hθ := hf.angular.hasDerivAt
  have hz := hf.axial.hasDerivAt
  have hrad := hf.radial.hasDerivAt
  have hradTz : deriv (fun x : ℝ => -Complex.I * B * f t x θ z / x) r =
      ((-Complex.I * B) * deriv (fun x => f t x θ z) r * r -
        (-Complex.I * B) * f t r θ z) / (r : ℂ)^2 := by
    simpa only [mul_one] using
      ((hrad.const_mul (-Complex.I * B)).fun_div (hasDerivAt_cast r) hr₀).deriv
  have hradΘz := (hasDerivAt_cast r).mul hrad
  have components := aligned_components c A B
  simp only [ClosedAt, (components _ _).1, (components _ _).2.1, (components _ _).2.2.1,
    (components _ _).2.2.2.1, (components _ _).2.2.2.2.1, (components _ _).2.2.2.2.2]
  simp only [deriv_const, sub_zero, zero_add, add_zero, (hθ.const_mul (c : ℂ)).deriv,
    hradTz, (hz.const_mul (c : ℂ)).deriv, (ht.const_mul (Complex.I * r)).deriv,
    (hasDerivAt_div_const hθ (-Complex.I * B) r).deriv]
  rw [show deriv (fun x : ℝ => Complex.I * (x : ℂ) * f t x θ z) r =
      Complex.I * (f t r θ z + (r : ℂ) * deriv (fun x => f t x θ z) r) by
    convert (hradΘz.const_mul Complex.I).deriv using 1 <;> simp [Pi.mul_apply, mul_assoc]]
  simp only [mul_eq_zero, hc₀, Complex.I_ne_zero, false_or]
  constructor
  · rintro ⟨hθ₀, htz, ht₀, hr₀'⟩
    have hrEq : (r : ℂ) * deriv (fun x => f t x θ z) r = -f t r θ z := by
      linear_combination hr₀'
    refine ⟨hθ₀, ?_, by rw [hrEq, neg_add_cancel], ?_⟩
    · simpa [hθ₀, mul_eq_zero, Complex.I_ne_zero, hr₀] using ht₀
    · linear_combination htz - Complex.I * B / (r : ℂ)^2 * hr₀'
  · rintro ⟨hθ₀, ht₀, hrEq, hzEq⟩
    refine ⟨hθ₀, ?_, by simp [hθ₀, ht₀], ?_⟩
    · linear_combination hzEq + Complex.I * B / (r : ℂ)^2 * hrEq
    · rwa [add_comm]

/-- A nonzero circulation forces the amplitude to vanish at a point where
the form is closed on both coordinate slices and the radial/axial mixed
partials exist with the same value. The slice hypotheses capture the local
information used to differentiate the two closure equations. -/
theorem rotating_eq_zero_at (c A B : ℝ) (f : Amplitude) (t r θ z : ℝ)
    (hc : 0 < c) (hr : 0 < r) (hB : B ≠ 0)
    (hRadial : ∀ᶠ x in 𝓝 r, HasCoordinateDerivativesAt f t x θ z ∧ ClosedAt c A B f t x θ z)
    (hAxial : ∀ᶠ x in 𝓝 z, HasCoordinateDerivativesAt f t r θ x ∧ ClosedAt c A B f t r θ x)
    {mixed : ℂ}
    (hRZ : HasDerivAt (fun x => deriv (fun y => f t y θ x) r) mixed z)
    (hZR : HasDerivAt (fun x => deriv (fun y => f t x θ y) z) mixed r) :
    f t r θ z = 0 := by
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hz := hAxial.self_of_nhds.1.axial.hasDerivAt
  have hrad := hRadial.self_of_nhds.1.radial.hasDerivAt
  have hRadialEq :
      (fun x : ℝ => (c : ℂ) * deriv (fun y => f t x θ y) z -
        2 * Complex.I * B * f t x θ z / (x : ℂ)^2) =ᶠ[𝓝 r] 0 := by
    filter_upwards [hRadial, eventually_gt_nhds hr] with x hx hxpos
    exact ((closedAt_iff c A B f t x θ z hc hxpos hx.1).mp hx.2).2.2.2
  have hAxialEq :
      (fun x => (r : ℂ) * deriv (fun y => f t y θ x) r + f t r θ x) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hAxial] with x hx
    exact ((closedAt_iff c A B f t r θ x hc hr hx.1).mp hx.2).2.2.1
  have hAxialDiff : (r : ℂ) * mixed + deriv (fun x => f t r θ x) z = 0 := by
    have hd := HasDerivAt.add (hRZ.const_mul (r : ℂ)) hz
    have heq : deriv (fun x => (r : ℂ) * deriv (fun y => f t y θ x) r + f t r θ x) z = _ :=
      hd.deriv
    rw [← heq, hAxialEq.deriv_eq]
    exact deriv_const z 0
  have hSquaredRadius : HasDerivAt (fun x : ℝ => (x : ℂ)^2) (2 * (r : ℂ)) r := by
    simpa [Pi.pow_def] using (hasDerivAt_cast r).pow 2
  have hRadialDiff :
      (c : ℂ) * mixed -
        ((2 * Complex.I * B) * deriv (fun x => f t x θ z) r * (r : ℂ)^2 -
          (2 * Complex.I * B) * f t r θ z * (2 * (r : ℂ))) / ((r : ℂ)^2)^2 = 0 := by
    have hDiff := HasDerivAt.sub (hZR.const_mul (c : ℂ))
      ((hrad.const_mul (2 * Complex.I * B)).fun_div hSquaredRadius (pow_ne_zero 2 hr₀))
    have hZero : HasDerivAt (0 : ℝ → ℂ) _ r :=
      hDiff.congr_of_eventuallyEq (by simpa only [Pi.sub_def] using hRadialEq.symm)
    simpa using hZero.deriv.symm
  have ⟨_, _, hAtRadial, hAtAxial⟩ :=
    (closedAt_iff c A B f t r θ z hc hr hRadial.self_of_nhds.1).mp hRadial.self_of_nhds.2
  have hProduct : 4 * Complex.I * B * f t r θ z = 0 := by
    field_simp [hr₀] at hAtAxial hRadialDiff
    linear_combination hRadialDiff - (c : ℂ) * (r : ℂ)^2 * hAxialDiff +
      hAtAxial + 2 * Complex.I * B * hAtRadial
  simpa [mul_eq_zero, Complex.I_ne_zero, hB] using hProduct

/-- The slice obstruction applies at each point of an open coordinate patch
with positive radius, coordinate differentiability, and commuting radial and
axial mixed derivatives. -/
theorem rotating_eq_zero_on_open (c A B : ℝ) (f : Amplitude) (U : Set (ℝ × ℝ × ℝ × ℝ))
    (hc : 0 < c) (hB : B ≠ 0) (hU : IsOpen U)
    (hClosed : ∀ {t r θ z : ℝ}, (t, r, θ, z) ∈ U →
      0 < r ∧ HasCoordinateDerivativesAt f t r θ z ∧ ClosedAt c A B f t r θ z)
    (hMixed : ∀ {t r θ z : ℝ}, (t, r, θ, z) ∈ U →
      ∃ mixed : ℂ, HasDerivAt (fun x => deriv (fun y => f t y θ x) r) mixed z ∧
        HasDerivAt (fun x => deriv (fun y => f t x θ y) z) mixed r) :
    ∀ {t r θ z : ℝ}, (t, r, θ, z) ∈ U → f t r θ z = 0 := by
  intro t r θ z hp
  have hContR : Continuous (fun x : ℝ => (t, x, θ, z)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hContZ : Continuous (fun x : ℝ => (t, r, θ, x)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hRadial : ∀ᶠ x in 𝓝 r, (t, x, θ, z) ∈ U :=
    hContR.continuousAt (hU.mem_nhds hp)
  have hAxial : ∀ᶠ x in 𝓝 z, (t, r, θ, x) ∈ U :=
    hContZ.continuousAt (hU.mem_nhds hp)
  obtain ⟨mixed, hRZ, hZR⟩ := hMixed hp
  exact rotating_eq_zero_at c A B f t r θ z hc (hClosed hp).1 hB
    (hRadial.mono fun _ hx => (hClosed hx).2) (hAxial.mono fun _ hx => (hClosed hx).2) hRZ hZR

/-- The explicit amplitude `1/r` is closed in the nonrotating geometry
and its `(t,r)` component is nonzero at every positive radius. -/
theorem nonrotating_inverse_radius (c A : ℝ) (t r θ z : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ClosedAt c A 0 (fun _ x _ _ => 1 / (x : ℂ)) t r θ z ∧
      alignedComponent c A 0 r (1 / (r : ℂ)) time radial ≠ 0 := by
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hInv : HasDerivAt (fun x : ℝ => 1 / (x : ℂ)) (-1 / (r : ℂ)^2) r := by
    simpa only [one_div] using (hasDerivAt_cast r).fun_inv hr₀
  have hf : HasCoordinateDerivativesAt (fun _ x _ _ => 1 / (x : ℂ)) t r θ z :=
    ⟨differentiableAt_const _, hInv.differentiableAt,
      differentiableAt_const _, differentiableAt_const _⟩
  constructor
  · apply (closedAt_iff c A 0 _ t r θ z hc hr hf).mpr
    simp only [deriv_const, hInv.deriv, Complex.ofReal_zero, mul_zero, zero_mul, zero_div,
      sub_zero, true_and]
    field_simp [hr₀]
    simp
  · rw [(aligned_components c A 0 r _).1]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (one_div_ne_zero hr₀)

end SKEFTHawking.DoubleCopy.AcousticMaxwell
