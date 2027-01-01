import SKEFTHawking.NoHairTheorem
import Mathlib

/-!
# The Mazur-Robinson identity and uniqueness for the axial Killing system

A stationary axisymmetric vacuum black hole is described outside the horizon by two functions on a
plane region: `X > 0`, the squared norm of the axial Killing vector, and `Y`, its twist potential.
With a weight `ρ` they solve

* `div(ρ ∇X) = ρ (|∇X|² - |∇Y|²) / X`,
* `div(ρ ∇Y) = 2 ρ ∇X · ∇Y / X`.

For two solutions put `S = ((X₁ - X₂)² + (Y₁ - Y₂)²) / (2 X₁ X₂)` (`sigmaDist`), which is zero
exactly where they agree. Then `div(ρ ∇S)` is `ρ` times a sum of four squares in each direction,
divided by `2 X₁³ X₂³`, so `S` obeys a maximum principle.

**Results.**

* `four_square_identity`: the identity over the reals. `hasDerivAt_flux_sigmaDist` is the same for
  functions along one direction and holds without the field equations: what is left over is
  linear in their residuals.
* `axialCurve_unique`: in one variable, two solutions with the same values at both ends of `[0, L]`
  coincide. `axialCurve_second_endpoint_needed` shows that one end is not enough.
* `weak_maximum_principle`: if `∂ᵤ(p ∂ᵤS) + ∂ᵥ(q ∂ᵥS) ≥ 0` with positive weights on an open set of
  the plane and `S` is at most `ε` outside a compact subset for every `ε > 0`, then `S ≤ 0`.
* `axialSolution_unique_of_bounded`: on a bounded open set, two solutions that are continuous up to
  the boundary and agree there coincide. `axialSolution_unique` replaces the boundary values by
  "`S` tends to zero at the edge" and needs no bounded region.
* `kerr_isAxialSolution`: the Kerr pair solves the system for every mass and rotation parameter
  below extremality. `kerrX_eq_metric`, `kerr_twist_r` and `kerr_twist_c` tie the pair to the metric
  components in Boyer-Lindquist coordinates. `kerr_unique_of_bounded` is the uniqueness theorem with
  Kerr as one solution, and `kerr_members_differ` has two Kerr members that solve the same system on
  the same region and differ, so the boundary condition cannot be dropped.
* `exteriorSolution_unique`: on the whole exterior two solutions coincide if `S` is bounded and
  tends to zero at infinity. No limit of `S` at the axis or the horizon is assumed.
  `schwarzschild_pair_decay_needed` shows that a bound alone is not enough, and
  `schwarzschild_pair_bound_needed` that decay at infinity alone is not enough.

**Two weights.** In the coordinates `x = (r - M)/σ`, `c = cos θ` with `σ² = M² - a²` the system has
weight `x² - 1` in the `x` direction and `1 - c²` in the `c` direction, and these do not depend on
the black hole. `IsAxialSolution` therefore carries a weight for each direction. The one-weight form
above is the case `p = q = ρ`; `IsAxialSolution.isotropic` passes to it with `x = cosh μ`,
`c = cos θ` and `ρ = sinh μ sin θ`.

**What is not covered.** This is the core step of the Carter-Robinson theorem and not the no-hair
theorem. The reduction of the vacuum Einstein equations to this system is not derived. That `S` is
bounded near the axis and the horizon and tends to zero at infinity are hypotheses of
`exteriorSolution_unique`. They are expected for two regular, asymptotically flat solutions with the
same mass and angular momentum, and this is not proved here. With different angular momenta the
values of `Y` on the axis differ, and `S` is unbounded there.

**Credit.** The mathematics is classical: B. Carter, Phys. Rev. Lett. 26, 331 (1971);
D. C. Robinson, Phys. Rev. Lett. 34, 905 (1975); P. O. Mazur, J. Phys. A 15, 3173 (1982). These
references are the ones given in `NoHairTheorem.lean`; the closed form of the Kerr twist potential
is from memory and is checked here against the metric.
-/

namespace SKEFTHawking.MazurRobinson

open Set Filter Topology

noncomputable section

/-! ## The function `S` and the four squares -/

/-- Robinson's function `S = ((x₁ - x₂)² + (y₁ - y₂)²) / (2 x₁ x₂)`. It is `cosh d - 1` for the
distance `d` of the two points in the hyperbolic half plane, see `sigmaDist_eq_cosh_dist`. -/
def sigmaDist (x₁ y₁ x₂ y₂ : ℝ) : ℝ := ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) / (2 * x₁ * x₂)

/-- `S = cosh d - 1` with the hyperbolic distance `d` of the upper half plane, where `X` is the
imaginary part and `Y` the real part of a point. -/
theorem sigmaDist_eq_cosh_dist (z w : UpperHalfPlane) :
    sigmaDist z.im z.re w.im w.re = Real.cosh (dist z w) - 1 := by
  rw [UpperHalfPlane.cosh_dist, add_sub_cancel_left, sigmaDist, Complex.dist_eq,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-- The derivative of `sigmaDist` along velocities `(a₁, b₁)` and `(a₂, b₂)`, see
`hasDerivAt_sigmaDist`. -/
def sigmaDistDeriv (x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  (x₁ ^ 2 - x₂ ^ 2 - (y₁ - y₂) ^ 2) / (2 * x₁ ^ 2 * x₂) * a₁ +
    (x₂ ^ 2 - x₁ ^ 2 - (y₁ - y₂) ^ 2) / (2 * x₁ * x₂ ^ 2) * a₂ +
    (y₁ - y₂) / (x₁ * x₂) * (b₁ - b₂)

/-- The four squares of the identity, for derivatives `(a₁, b₁)` and `(a₂, b₂)` of the two solutions
in one direction. -/
def fourSquares (x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  (x₂ ^ 2 * a₁ - x₁ * x₂ * a₂ + x₁ * (y₁ - y₂) * b₂) ^ 2 +
    (x₁ * x₂ * (b₂ - b₁) + (y₁ - y₂) * (x₁ * a₂ + x₂ * a₁)) ^ 2 +
    (x₂ ^ 2 * b₁ - x₁ ^ 2 * b₂) ^ 2 +
    (x₁ * x₂ * a₁ - x₁ ^ 2 * a₂ + x₂ * (y₁ - y₂) * b₁) ^ 2

/-- A sum of squares is not negative. -/
theorem fourSquares_nonneg (x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ : ℝ) :
    0 ≤ fourSquares x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ := by
  unfold fourSquares; positivity

/-- `S ≥ 0` in the half plane `x > 0`. -/
theorem sigmaDist_nonneg {x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 < x₂) (y₁ y₂ : ℝ) :
    0 ≤ sigmaDist x₁ y₁ x₂ y₂ := by
  unfold sigmaDist; positivity

/-- `S` vanishes exactly where the two solutions agree. -/
theorem sigmaDist_eq_zero_iff {x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 < x₂) (y₁ y₂ : ℝ) :
    sigmaDist x₁ y₁ x₂ y₂ = 0 ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  have h : 2 * x₁ * x₂ ≠ 0 := by positivity
  rw [sigmaDist, div_eq_zero_iff, or_iff_left h]
  constructor
  · intro h0
    have hx : (x₁ - x₂) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂)]
    have hy : (y₁ - y₂) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂)]
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hy)⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- **The four-square identity** (Robinson 1975, Mazur 1982). The left side is the second derivative
of `S` along two curves with velocities `(a₁, b₁)`, `(a₂, b₂)`: the second-order part of `S` on the
velocities, plus the gradient of `S` on the accelerations `x'' = (x'² - y'²)/x`, `y'' = 2 x' y'/x`
of the one-variable field equations. `hasDerivAt_flux_sigmaDist` is the statement for functions. -/
theorem four_square_identity {x₁ x₂ : ℝ} (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0)
    (y₁ y₂ a₁ b₁ a₂ b₂ : ℝ) :
    (x₂ ^ 2 + (y₁ - y₂) ^ 2) / (x₁ ^ 3 * x₂) * a₁ ^ 2 +
        (x₁ ^ 2 + (y₁ - y₂) ^ 2) / (x₁ * x₂ ^ 3) * a₂ ^ 2 +
        ((y₁ - y₂) ^ 2 - x₁ ^ 2 - x₂ ^ 2) / (x₁ ^ 2 * x₂ ^ 2) * (a₁ * a₂) +
        (b₁ - b₂) ^ 2 / (x₁ * x₂) -
        2 * (y₁ - y₂) * (b₁ - b₂) / (x₁ * x₂) * (a₁ / x₁ + a₂ / x₂) +
      sigmaDistDeriv x₁ y₁ x₂ y₂ ((a₁ ^ 2 - b₁ ^ 2) / x₁) (2 * a₁ * b₁ / x₁)
        ((a₂ ^ 2 - b₂ ^ 2) / x₂) (2 * a₂ * b₂ / x₂) =
      fourSquares x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ / (2 * x₁ ^ 3 * x₂ ^ 3) := by
  unfold sigmaDistDeriv fourSquares
  field_simp
  ring

/-! ## Along a curve -/

section Curve

variable {X₁ Y₁ X₂ Y₂ a₁ b₁ a₂ b₂ r : ℝ → ℝ} {t A₁ B₁ A₂ B₂ : ℝ}

/-- The first derivative of `S` along two differentiable curves. -/
theorem hasDerivAt_sigmaDist {a₁ b₁ a₂ b₂ : ℝ} (h₁ : X₁ t ≠ 0) (h₂ : X₂ t ≠ 0)
    (hX₁ : HasDerivAt X₁ a₁ t) (hY₁ : HasDerivAt Y₁ b₁ t)
    (hX₂ : HasDerivAt X₂ a₂ t) (hY₂ : HasDerivAt Y₂ b₂ t) :
    HasDerivAt (fun s => sigmaDist (X₁ s) (Y₁ s) (X₂ s) (Y₂ s))
      (sigmaDistDeriv (X₁ t) (Y₁ t) (X₂ t) (Y₂ t) a₁ b₁ a₂ b₂) t := by
  have h := (((hX₁.fun_sub hX₂).fun_pow 2).fun_add ((hY₁.fun_sub hY₂).fun_pow 2)).fun_div
    ((hX₁.const_mul 2).fun_mul hX₂) (by simp [h₁, h₂])
  refine h.congr_deriv ?_
  unfold sigmaDistDeriv
  field_simp
  push_cast
  ring

/-- **The derivative of the flux `r S'` in one direction, without field equations.** If the fluxes
`r Xᵢ'` and `r Yᵢ'` have derivatives `Aᵢ` and `Bᵢ`, then `(r S')'` is `r` times the four squares
over `2 X₁³ X₂³`, plus the gradient of `S` applied to the residuals `Aᵢ - r (Xᵢ'² - Yᵢ'²)/Xᵢ` and
`Bᵢ - 2 r Xᵢ' Yᵢ'/Xᵢ`. In several variables only the sum of the residuals over the directions
vanishes, and the extra term is linear in them. The weight `r` need not be differentiable. -/
theorem hasDerivAt_flux_sigmaDist (h₁ : X₁ t ≠ 0) (h₂ : X₂ t ≠ 0)
    (hX₁ : HasDerivAt X₁ (a₁ t) t) (hY₁ : HasDerivAt Y₁ (b₁ t) t)
    (hX₂ : HasDerivAt X₂ (a₂ t) t) (hY₂ : HasDerivAt Y₂ (b₂ t) t)
    (hA₁ : HasDerivAt (fun s => r s * a₁ s) A₁ t) (hB₁ : HasDerivAt (fun s => r s * b₁ s) B₁ t)
    (hA₂ : HasDerivAt (fun s => r s * a₂ s) A₂ t) (hB₂ : HasDerivAt (fun s => r s * b₂ s) B₂ t) :
    HasDerivAt (fun s => r s * sigmaDistDeriv (X₁ s) (Y₁ s) (X₂ s) (Y₂ s)
        (a₁ s) (b₁ s) (a₂ s) (b₂ s))
      (r t * (fourSquares (X₁ t) (Y₁ t) (X₂ t) (Y₂ t) (a₁ t) (b₁ t) (a₂ t) (b₂ t) /
          (2 * X₁ t ^ 3 * X₂ t ^ 3)) +
        sigmaDistDeriv (X₁ t) (Y₁ t) (X₂ t) (Y₂ t)
          (A₁ - r t * (a₁ t ^ 2 - b₁ t ^ 2) / X₁ t) (B₁ - 2 * r t * a₁ t * b₁ t / X₁ t)
          (A₂ - r t * (a₂ t ^ 2 - b₂ t ^ 2) / X₂ t) (B₂ - 2 * r t * a₂ t * b₂ t / X₂ t)) t := by
  have hH := (hY₁.fun_sub hY₂)
  have hH2 := hH.fun_pow 2
  have g₁ := (((hX₁.fun_pow 2).fun_sub (hX₂.fun_pow 2)).fun_sub hH2).fun_div
    (((hX₁.fun_pow 2).const_mul 2).fun_mul hX₂) (by simp [h₁, h₂])
  have g₂ := (((hX₂.fun_pow 2).fun_sub (hX₁.fun_pow 2)).fun_sub hH2).fun_div
    ((hX₁.const_mul 2).fun_mul (hX₂.fun_pow 2)) (by simp [h₁, h₂])
  have g₃ := hH.fun_div (hX₁.fun_mul hX₂) (by simp [h₁, h₂])
  have h := ((g₁.fun_mul hA₁).fun_add (g₂.fun_mul hA₂)).fun_add (g₃.fun_mul (hB₁.fun_sub hB₂))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · unfold sigmaDistDeriv fourSquares
    field_simp
    push_cast
    ring
  · simp only [sigmaDistDeriv]; ring

end Curve

/-! ## One variable -/

/-- A solution of `X'' = (X'² - Y'²)/X`, `Y'' = 2 X' Y'/X` on `[0, L]` with `X > 0`; `a = X'` and
`b = Y'`. The curves are continuous on the closed interval and solve the equations inside. -/
structure IsAxialCurve (X a Y b : ℝ → ℝ) (L : ℝ) : Prop where
  /-- `X` is positive, the ends included. -/
  pos : ∀ t ∈ Icc 0 L, 0 < X t
  /-- `X` is continuous up to the ends. -/
  contX : ContinuousOn X (Icc 0 L)
  /-- `Y` is continuous up to the ends. -/
  contY : ContinuousOn Y (Icc 0 L)
  /-- `a = X'`. -/
  derivX : ∀ t ∈ Ioo 0 L, HasDerivAt X (a t) t
  /-- `b = Y'`. -/
  derivY : ∀ t ∈ Ioo 0 L, HasDerivAt Y (b t) t
  /-- `X'' = (X'² - Y'²)/X`. -/
  eqX : ∀ t ∈ Ioo 0 L, HasDerivAt a ((a t ^ 2 - b t ^ 2) / X t) t
  /-- `Y'' = 2 X' Y'/X`. -/
  eqY : ∀ t ∈ Ioo 0 L, HasDerivAt b (2 * a t * b t / X t) t

/-- **`S` is convex along two solutions**: its second derivative is the sum of four squares over
`2 X₁³ X₂³`. -/
theorem convexOn_sigmaDist {X₁ a₁ Y₁ b₁ X₂ a₂ Y₂ b₂ : ℝ → ℝ} {L : ℝ}
    (h₁ : IsAxialCurve X₁ a₁ Y₁ b₁ L) (h₂ : IsAxialCurve X₂ a₂ Y₂ b₂ L) :
    ConvexOn ℝ (Icc 0 L) (fun t => sigmaDist (X₁ t) (Y₁ t) (X₂ t) (Y₂ t)) := by
  have hsub : Ioo 0 L ⊆ Icc 0 L := Ioo_subset_Icc_self
  have hd : ∀ t ∈ Ioo 0 L, HasDerivAt (fun t => sigmaDist (X₁ t) (Y₁ t) (X₂ t) (Y₂ t))
      (sigmaDistDeriv (X₁ t) (Y₁ t) (X₂ t) (Y₂ t) (a₁ t) (b₁ t) (a₂ t) (b₂ t)) t := fun t ht =>
    hasDerivAt_sigmaDist (h₁.pos t (hsub ht)).ne' (h₂.pos t (hsub ht)).ne'
      (h₁.derivX t ht) (h₁.derivY t ht) (h₂.derivX t ht) (h₂.derivY t ht)
  have hdd : ∀ t ∈ Ioo 0 L, HasDerivAt
      (fun t => sigmaDistDeriv (X₁ t) (Y₁ t) (X₂ t) (Y₂ t) (a₁ t) (b₁ t) (a₂ t) (b₂ t))
      (fourSquares (X₁ t) (Y₁ t) (X₂ t) (Y₂ t) (a₁ t) (b₁ t) (a₂ t) (b₂ t) /
        (2 * X₁ t ^ 3 * X₂ t ^ 3)) t := fun t ht => by
    have h := hasDerivAt_flux_sigmaDist (r := fun _ => 1) (h₁.pos t (hsub ht)).ne'
      (h₂.pos t (hsub ht)).ne' (h₁.derivX t ht) (h₁.derivY t ht) (h₂.derivX t ht)
      (h₂.derivY t ht) (by simpa using h₁.eqX t ht) (by simpa using h₁.eqY t ht)
      (by simpa using h₂.eqX t ht) (by simpa using h₂.eqY t ht)
    simpa [sigmaDistDeriv] using h
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 L) ?_ ?_ ?_
  · refine ContinuousOn.div (((h₁.contX.sub h₂.contX).pow 2).add ((h₁.contY.sub h₂.contY).pow 2))
      ((continuousOn_const.mul h₁.contX).mul h₂.contX) fun t ht => ?_
    exact mul_ne_zero (mul_ne_zero two_ne_zero (h₁.pos t ht).ne') (h₂.pos t ht).ne'
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    have hmono : MonotoneOn
        (fun t => sigmaDistDeriv (X₁ t) (Y₁ t) (X₂ t) (Y₂ t) (a₁ t) (b₁ t) (a₂ t) (b₂ t))
        (Ioo 0 L) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 L)
        (fun t ht => (hdd t ht).continuousAt.continuousWithinAt) ?_ ?_
      · rw [interior_Ioo]
        exact fun t ht => (hdd t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ioo]
        intro t ht
        rw [(hdd t ht).deriv]
        have := h₁.pos t (hsub ht)
        have := h₂.pos t (hsub ht)
        have := fourSquares_nonneg (X₁ t) (Y₁ t) (X₂ t) (Y₂ t) (a₁ t) (b₁ t) (a₂ t) (b₂ t)
        positivity
    exact hmono.congr fun t ht => (hd t ht).deriv.symm

/-- **Uniqueness in one variable.** Two solutions on `[0, L]` with the same values at both ends
coincide on `[0, L]`. The sign comes from the field equations through `convexOn_sigmaDist` and is
not a hypothesis. -/
theorem axialCurve_unique {X₁ a₁ Y₁ b₁ X₂ a₂ Y₂ b₂ : ℝ → ℝ} {L : ℝ}
    (h₁ : IsAxialCurve X₁ a₁ Y₁ b₁ L) (h₂ : IsAxialCurve X₂ a₂ Y₂ b₂ L)
    (hX0 : X₁ 0 = X₂ 0) (hY0 : Y₁ 0 = Y₂ 0) (hXL : X₁ L = X₂ L) (hYL : Y₁ L = Y₂ L) :
    ∀ t ∈ Icc 0 L, X₁ t = X₂ t ∧ Y₁ t = Y₂ t := by
  intro t ht
  have hL : (0 : ℝ) ≤ L := ht.1.trans ht.2
  have h := (convexOn_sigmaDist h₁ h₂).le_max_of_mem_Icc (left_mem_Icc.2 hL)
    (right_mem_Icc.2 hL) ht
  have h0 : sigmaDist (X₁ 0) (Y₁ 0) (X₂ 0) (Y₂ 0) = 0 := by rw [hX0, hY0]; simp [sigmaDist]
  have h1 : sigmaDist (X₁ L) (Y₁ L) (X₂ L) (Y₂ L) = 0 := by rw [hXL, hYL]; simp [sigmaDist]
  simp only [h0, h1, max_self] at h
  exact (sigmaDist_eq_zero_iff (h₁.pos t ht) (h₂.pos t ht) _ _).1
    (le_antisymm h (sigmaDist_nonneg (h₁.pos t ht) (h₂.pos t ht) _ _))

/-- The half circle `X = 1/cosh t`, `Y = tanh t` is a solution with `Y` not constant. -/
theorem semicircle_isAxialCurve (L : ℝ) :
    IsAxialCurve (fun t => 1 / Real.cosh t) (fun t => -Real.sinh t / Real.cosh t ^ 2)
      (fun t => Real.sinh t / Real.cosh t) (fun t => 1 / Real.cosh t ^ 2) L := by
  have hc : ∀ t, Real.cosh t ≠ 0 := fun t => (Real.cosh_pos t).ne'
  have hX : ∀ t, HasDerivAt (fun t => 1 / Real.cosh t) (-Real.sinh t / Real.cosh t ^ 2) t :=
    fun t => ((hasDerivAt_const t (1 : ℝ)).fun_div (Real.hasDerivAt_cosh t) (hc t)).congr_deriv
      (by ring)
  have hY : ∀ t, HasDerivAt (fun t => Real.sinh t / Real.cosh t) (1 / Real.cosh t ^ 2) t :=
    fun t => ((Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) (hc t)).congr_deriv
      (by rw [← Real.cosh_sq_sub_sinh_sq t]; ring)
  refine ⟨fun t _ => one_div_pos.2 (Real.cosh_pos t),
    fun t _ => (hX t).continuousAt.continuousWithinAt,
    fun t _ => (hY t).continuousAt.continuousWithinAt, fun t _ => hX t, fun t _ => hY t,
    fun t _ => ?_, fun t _ => ?_⟩
  · refine ((Real.hasDerivAt_sinh t).fun_neg.fun_div ((Real.hasDerivAt_cosh t).fun_pow 2)
      (pow_ne_zero 2 (hc t))).congr_deriv ?_
    have h := Real.cosh_sq t
    have hct := hc t
    field_simp
    push_cast
    linear_combination (-Real.cosh t) * h
  · refine ((hasDerivAt_const t (1 : ℝ)).fun_div ((Real.hasDerivAt_cosh t).fun_pow 2)
      (pow_ne_zero 2 (hc t))).congr_deriv ?_
    have hct := hc t
    field_simp
    push_cast
    ring

/-- The vertical line `X = exp t`, `Y = 0` is a solution. -/
theorem exp_isAxialCurve (L : ℝ) :
    IsAxialCurve Real.exp Real.exp (fun _ => 0) (fun _ => 0) L :=
  ⟨fun t _ => Real.exp_pos t, Real.continuous_exp.continuousOn, continuousOn_const,
    fun t _ => Real.hasDerivAt_exp t, fun t _ => hasDerivAt_const t 0,
    fun t _ => (Real.hasDerivAt_exp t).congr_deriv (by
      have := (Real.exp_pos t).ne'
      field_simp
      ring),
    fun t _ => (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)⟩

/-- **Both ends are needed in `axialCurve_unique`.** The half circle and the vertical line are
solutions on every interval `[0, L]`, start at the same point and differ at every later time. -/
theorem axialCurve_second_endpoint_needed :
    (∀ L, IsAxialCurve (fun t => 1 / Real.cosh t) (fun t => -Real.sinh t / Real.cosh t ^ 2)
        (fun t => Real.sinh t / Real.cosh t) (fun t => 1 / Real.cosh t ^ 2) L ∧
      IsAxialCurve Real.exp Real.exp (fun _ => 0) (fun _ => 0) L) ∧
      (1 / Real.cosh 0 = Real.exp 0 ∧ Real.sinh 0 / Real.cosh 0 = 0) ∧
      ∀ t, 0 < t → 1 / Real.cosh t < Real.exp t := by
  refine ⟨fun L => ⟨semicircle_isAxialCurve L, exp_isAxialCurve L⟩, by simp, fun t ht => ?_⟩
  have h1 : 1 < Real.cosh t := Real.one_lt_cosh.2 ht.ne'
  exact ((div_lt_one (by linarith)).2 h1).trans (Real.one_lt_exp_iff.2 ht)

/-! ## The weak maximum principle -/

/-- **The one-variable step.** At a local maximum of `g` the derivative of a flux `r g'` with
`r > 0` is not positive. Only the flux has to be differentiable. -/
theorem flux_deriv_nonpos_of_isLocalMax {g g' r : ℝ → ℝ} {x D : ℝ} (hmax : IsLocalMax g x)
    (hg : ∀ᶠ s in 𝓝 x, HasDerivAt g (g' s) s) (hr : ∀ᶠ s in 𝓝 x, 0 < r s)
    (hD : HasDerivAt (fun s => r s * g' s) D x) : D ≤ 0 := by
  by_contra! hpos
  have h0 : g' x = 0 := hmax.hasDerivAt_eq_zero hg.self_of_nhds
  have hs : ∀ᶠ s in 𝓝[≠] x, 0 < slope (fun s => r s * g' s) x s :=
    (hasDerivAt_iff_tendsto_slope.1 hD).eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hs
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hs.and (hg.and (hr.and hmax)))
  have hmem : ∀ s, x ≤ s → s ≤ x + δ / 2 → dist s x < δ := fun s h1 h2 => by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  have hmono : StrictMonoOn g (Icc x (x + δ / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs' => (hball (hmem s hs'.1 hs'.2)).2.1.continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro s hs'
    obtain ⟨h1, h2, h3, -⟩ := hball (hmem s hs'.1.le hs'.2.le)
    rw [h2.deriv]
    have h4 := h1 hs'.1.ne'
    rw [slope_def_field, h0, mul_zero, sub_zero, div_pos_iff_of_pos_right (by linarith [hs'.1])]
      at h4
    exact (pos_iff_pos_of_mul_pos h4).1 h3
  have hlt := hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    (by linarith : x < x + δ / 2)
  exact absurd (hball (hmem (x + δ / 2) (by linarith) le_rfl)).2.2.2 (not_le.2 hlt)

/-- **Weak maximum principle for `∂ᵤ(p ∂ᵤS) + ∂ᵥ(q ∂ᵥS) ≥ 0`** on an open set of the plane. The
weights are positive in the region and may vanish or blow up at its edge; `p` has a continuous
derivative `pu` in `u`. The boundary hypothesis `hbd` says that `S` is at most `ε` outside a compact
subset, for every `ε > 0`, so the region need not be bounded. Proof by the strict perturbation
`S + δ exp(l u)`, with `l` chosen on the compact set where `S` is at least half of a supposed
positive value. -/
theorem weak_maximum_principle {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p q pu S Su Sv : ℝ × ℝ → ℝ} (hp : ∀ z ∈ Ω, 0 < p z) (hq : ∀ z ∈ Ω, 0 < q z)
    (hpc : ContinuousOn p Ω) (hpuc : ContinuousOn pu Ω)
    (hpu : ∀ z ∈ Ω, HasDerivAt (fun s => p (s, z.2)) (pu z) z.1)
    (hS : ContinuousOn S Ω)
    (hSu : ∀ z ∈ Ω, HasDerivAt (fun s => S (s, z.2)) (Su z) z.1)
    (hSv : ∀ z ∈ Ω, HasDerivAt (fun t => S (z.1, t)) (Sv z) z.2)
    (hdiv : ∀ z ∈ Ω, ∃ A B, HasDerivAt (fun s => p (s, z.2) * Su (s, z.2)) A z.1 ∧
      HasDerivAt (fun t => q (z.1, t) * Sv (z.1, t)) B z.2 ∧ 0 ≤ A + B)
    (hbd : ∀ ε > 0, ∃ K ⊆ Ω, IsCompact K ∧ ∀ z ∈ Ω \ K, S z ≤ ε) :
    ∀ z ∈ Ω, S z ≤ 0 := by
  intro z₀ hz₀
  by_contra! hm
  obtain ⟨K, hKΩ, hK, hKS⟩ := hbd (S z₀ / 2) (by linarith)
  have hz₀K : z₀ ∈ K := by
    by_contra h
    linarith [hKS z₀ ⟨hz₀, h⟩]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hpuc.div hpc fun z hz => (hp z hz).ne').mono hKΩ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z₀ hz₀K)
  set l := C + 1 with hl
  have hEc : Continuous fun z : ℝ × ℝ => Real.exp (l * z.1) := by fun_prop
  obtain ⟨E, hE⟩ := hK.exists_bound_of_continuousOn hEc.continuousOn
  have hE0 : 0 < E := (norm_pos_iff.2 (Real.exp_pos _).ne').trans_le (hE z₀ hz₀K)
  set d := S z₀ / (4 * E) with hd
  have hd0 : 0 < d := by positivity
  obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn ⟨z₀, hz₀K⟩
    ((hS.mono hKΩ).add (continuousOn_const.mul hEc.continuousOn) :
      ContinuousOn (fun z => S z + d * Real.exp (l * z.1)) K)
  have hz₁Ω := hKΩ hz₁
  have hbig : S z₀ / 2 < S z₁ := by
    have h1 : S z₀ + d * Real.exp (l * z₀.1) ≤ S z₁ + d * Real.exp (l * z₁.1) := hmax hz₀K
    have h2 : Real.exp (l * z₁.1) ≤ E := (le_abs_self _).trans (hE z₁ hz₁)
    have h3 : d * E = S z₀ / 4 := by rw [hd]; field_simp
    have h4 := mul_le_mul_of_nonneg_left h2 hd0.le
    have h5 := mul_pos hd0 (Real.exp_pos (l * z₀.1))
    linarith
  have hnear : ∀ᶠ z in 𝓝 z₁, z ∈ Ω ∧
      S z + d * Real.exp (l * z.1) ≤ S z₁ + d * Real.exp (l * z₁.1) := by
    filter_upwards [hΩ.mem_nhds hz₁Ω,
      (hS.continuousAt (hΩ.mem_nhds hz₁Ω)).eventually (lt_mem_nhds hbig)] with z h1 h2
    refine ⟨h1, hmax ?_⟩
    by_contra h
    linarith [hKS z ⟨h1, h⟩]
  have hcu : Tendsto (fun s : ℝ => (s, z₁.2)) (𝓝 z₁.1) (𝓝 z₁) :=
    (Continuous.prodMk_left z₁.2).tendsto' _ _ rfl
  have hcv : Tendsto (fun t : ℝ => (z₁.1, t)) (𝓝 z₁.2) (𝓝 z₁) :=
    (Continuous.prodMk_right z₁.1).tendsto' _ _ rfl
  obtain ⟨A, B, hA, hB, hAB⟩ := hdiv z₁ hz₁Ω
  have hexp : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (l * s)) (Real.exp (l * s) * l) s := by
    intro s
    simpa using ((hasDerivAt_id s).const_mul l).exp
  have hu := flux_deriv_nonpos_of_isLocalMax
    (g := fun s => S (s, z₁.2) + d * Real.exp (l * s))
    (g' := fun s => Su (s, z₁.2) + d * (Real.exp (l * s) * l))
    (r := fun s => p (s, z₁.2)) (x := z₁.1)
    (D := A + (pu z₁ * (d * (Real.exp (l * z₁.1) * l)) +
      p z₁ * (d * (Real.exp (l * z₁.1) * l * l))))
    ((hcu.eventually hnear).mono fun s hs => hs.2)
    ((hcu.eventually hnear).mono fun s hs => (hSu _ hs.1).fun_add ((hexp s).const_mul d))
    ((hcu.eventually hnear).mono fun s hs => hp _ hs.1)
    (by
      have h := hA.fun_add ((hpu z₁ hz₁Ω).fun_mul (((hexp z₁.1).mul_const l).const_mul d))
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by ring))
  have hv := flux_deriv_nonpos_of_isLocalMax
    (g := fun t => S (z₁.1, t) + d * Real.exp (l * z₁.1))
    (g' := fun t => Sv (z₁.1, t)) (r := fun t => q (z₁.1, t)) (x := z₁.2) (D := B)
    ((hcv.eventually hnear).mono fun s hs => hs.2)
    ((hcv.eventually hnear).mono fun s hs => (hSv _ hs.1).add_const _)
    ((hcv.eventually hnear).mono fun s hs => hq _ hs.1) hB
  have hpz := hp z₁ hz₁Ω
  have hlow : 0 < pu z₁ + l * p z₁ := by
    have h1 := (abs_le.1 (hC z₁ hz₁)).1
    rw [Pi.div_apply, le_div_iff₀ hpz] at h1
    rw [hl]; linarith
  have hfin := mul_pos (mul_pos (mul_pos hd0 (Real.exp_pos (l * z₁.1)))
    (by linarith : 0 < l)) hlow
  nlinarith

/-! ## Two variables -/

/-- A solution `(X, Y)` of the axial Killing system on `Ω` with weight `p` in the first direction
and `q` in the second. `Xu, Xv, Yu, Yv` are the partial derivatives. The case `p = q = ρ` is
`div(ρ ∇X) = ρ (|∇X|² - |∇Y|²)/X`, `div(ρ ∇Y) = 2 ρ ∇X · ∇Y/X`. -/
structure IsAxialSolution (p q X Xu Xv Y Yu Yv : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop where
  /-- `X` is positive in the region. -/
  pos : ∀ z ∈ Ω, 0 < X z
  /-- `Xu = ∂X/∂u`. -/
  derivXu : ∀ z ∈ Ω, HasDerivAt (fun s => X (s, z.2)) (Xu z) z.1
  /-- `Xv = ∂X/∂v`. -/
  derivXv : ∀ z ∈ Ω, HasDerivAt (fun t => X (z.1, t)) (Xv z) z.2
  /-- `Yu = ∂Y/∂u`. -/
  derivYu : ∀ z ∈ Ω, HasDerivAt (fun s => Y (s, z.2)) (Yu z) z.1
  /-- `Yv = ∂Y/∂v`. -/
  derivYv : ∀ z ∈ Ω, HasDerivAt (fun t => Y (z.1, t)) (Yv z) z.2
  /-- The equation for `X`; `A` and `B` are the derivatives of the two fluxes. -/
  eqX :∀ z ∈ Ω, ∃ A B, HasDerivAt (fun s => p (s, z.2) * Xu (s, z.2)) A z.1 ∧
    HasDerivAt (fun t => q (z.1, t) * Xv (z.1, t)) B z.2 ∧
    A + B = (p z * (Xu z ^ 2 - Yu z ^ 2) + q z * (Xv z ^ 2 - Yv z ^ 2)) / X z
  /-- The equation for `Y`. -/
  eqY : ∀ z ∈ Ω, ∃ A B, HasDerivAt (fun s => p (s, z.2) * Yu (s, z.2)) A z.1 ∧
    HasDerivAt (fun t => q (z.1, t) * Yv (z.1, t)) B z.2 ∧
    A + B = 2 * (p z * (Xu z * Yu z) + q z * (Xv z * Yv z)) / X z

section Plane

variable {Ω : Set (ℝ × ℝ)} {p q pu X₁ Xu₁ Xv₁ Y₁ Yu₁ Yv₁ X₂ Xu₂ Xv₂ Y₂ Yu₂ Yv₂ : ℝ × ℝ → ℝ}

/-- **The divergence identity for two solutions**: `div(ρ ∇S)` is the weighted sum over the two
directions of the four squares, divided by `2 X₁³ X₂³`. -/
theorem div_flux_sigmaDist (h₁ : IsAxialSolution p q X₁ Xu₁ Xv₁ Y₁ Yu₁ Yv₁ Ω)
    (h₂ : IsAxialSolution p q X₂ Xu₂ Xv₂ Y₂ Yu₂ Yv₂ Ω) {z : ℝ × ℝ} (hz : z ∈ Ω) :
    ∃ A B,
      HasDerivAt (fun s => p (s, z.2) * sigmaDistDeriv (X₁ (s, z.2)) (Y₁ (s, z.2))
        (X₂ (s, z.2)) (Y₂ (s, z.2)) (Xu₁ (s, z.2)) (Yu₁ (s, z.2)) (Xu₂ (s, z.2))
        (Yu₂ (s, z.2))) A z.1 ∧
      HasDerivAt (fun t => q (z.1, t) * sigmaDistDeriv (X₁ (z.1, t)) (Y₁ (z.1, t))
        (X₂ (z.1, t)) (Y₂ (z.1, t)) (Xv₁ (z.1, t)) (Yv₁ (z.1, t)) (Xv₂ (z.1, t))
        (Yv₂ (z.1, t))) B z.2 ∧
      A + B = (p z * fourSquares (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) (Xu₁ z) (Yu₁ z) (Xu₂ z) (Yu₂ z) +
        q z * fourSquares (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) (Xv₁ z) (Yv₁ z) (Xv₂ z) (Yv₂ z)) /
        (2 * X₁ z ^ 3 * X₂ z ^ 3) := by
  obtain ⟨A₁, A₁', hA₁, hA₁', eA₁⟩ := h₁.eqX z hz
  obtain ⟨B₁, B₁', hB₁, hB₁', eB₁⟩ := h₁.eqY z hz
  obtain ⟨A₂, A₂', hA₂, hA₂', eA₂⟩ := h₂.eqX z hz
  obtain ⟨B₂, B₂', hB₂, hB₂', eB₂⟩ := h₂.eqY z hz
  have n₁ := (h₁.pos z hz).ne'
  have n₂ := (h₂.pos z hz).ne'
  refine ⟨_, _, hasDerivAt_flux_sigmaDist n₁ n₂ (h₁.derivXu z hz) (h₁.derivYu z hz)
    (h₂.derivXu z hz) (h₂.derivYu z hz) hA₁ hB₁ hA₂ hB₂,
    hasDerivAt_flux_sigmaDist n₁ n₂ (h₁.derivXv z hz) (h₁.derivYv z hz)
    (h₂.derivXv z hz) (h₂.derivYv z hz) hA₁' hB₁' hA₂' hB₂', ?_⟩
  obtain rfl := eq_sub_of_add_eq eA₁
  obtain rfl := eq_sub_of_add_eq eB₁
  obtain rfl := eq_sub_of_add_eq eA₂
  obtain rfl := eq_sub_of_add_eq eB₂
  simp only [Prod.mk.eta, sigmaDistDeriv]
  ring

private theorem div_flux_sigmaDist_nonneg (h₁ : IsAxialSolution p q X₁ Xu₁ Xv₁ Y₁ Yu₁ Yv₁ Ω)
    (h₂ : IsAxialSolution p q X₂ Xu₂ Xv₂ Y₂ Yu₂ Yv₂ Ω) {z : ℝ × ℝ} (hz : z ∈ Ω) (hpz : 0 < p z)
    (hqz : 0 < q z) :
    ∃ A B,
      HasDerivAt (fun s => p (s, z.2) * sigmaDistDeriv (X₁ (s, z.2)) (Y₁ (s, z.2))
        (X₂ (s, z.2)) (Y₂ (s, z.2)) (Xu₁ (s, z.2)) (Yu₁ (s, z.2)) (Xu₂ (s, z.2))
        (Yu₂ (s, z.2))) A z.1 ∧
      HasDerivAt (fun t => q (z.1, t) * sigmaDistDeriv (X₁ (z.1, t)) (Y₁ (z.1, t))
        (X₂ (z.1, t)) (Y₂ (z.1, t)) (Xv₁ (z.1, t)) (Yv₁ (z.1, t)) (Xv₂ (z.1, t))
        (Yv₂ (z.1, t))) B z.2 ∧ 0 ≤ A + B := by
  obtain ⟨A, B, hA, hB, hAB⟩ := div_flux_sigmaDist h₁ h₂ hz
  refine ⟨A, B, hA, hB, ?_⟩
  rw [hAB]
  have := h₁.pos z hz
  have := h₂.pos z hz
  have := fourSquares_nonneg (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) (Xu₁ z) (Yu₁ z) (Xu₂ z) (Yu₂ z)
  have := fourSquares_nonneg (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) (Xv₁ z) (Yv₁ z) (Xv₂ z) (Yv₂ z)
  positivity

private theorem continuousOn_sigmaDist (h₁ : IsAxialSolution p q X₁ Xu₁ Xv₁ Y₁ Yu₁ Yv₁ Ω)
    (h₂ : IsAxialSolution p q X₂ Xu₂ Xv₂ Y₂ Yu₂ Yv₂ Ω)
    (cX₁ : ContinuousOn X₁ Ω) (cY₁ : ContinuousOn Y₁ Ω)
    (cX₂ : ContinuousOn X₂ Ω) (cY₂ : ContinuousOn Y₂ Ω) :
    ContinuousOn (fun z => sigmaDist (X₁ z) (Y₁ z) (X₂ z) (Y₂ z)) Ω :=
  ContinuousOn.div (((cX₁.sub cX₂).pow 2).add ((cY₁.sub cY₂).pow 2))
    ((continuousOn_const.mul cX₁).mul cX₂) fun z hz =>
      mul_ne_zero (mul_ne_zero two_ne_zero (h₁.pos z hz).ne') (h₂.pos z hz).ne'

/-- **Uniqueness when `S` tends to zero at the edge.** Two solutions on an open set, bounded or not,
coincide if for every `ε > 0` the function `S` is at most `ε` outside a compact subset. For black
holes this is a strong condition. For two solutions with the same angular momentum, that is, the
same values of `Y` on the axis, regularity is expected to bound `S` near the axis and the horizon,
but not to make it tend to zero there, see `schwarzschild_pair_decay_needed`.
`exteriorSolution_unique` needs only the bound. -/
theorem axialSolution_unique (hΩ : IsOpen Ω) (hp : ∀ z ∈ Ω, 0 < p z) (hq : ∀ z ∈ Ω, 0 < q z)
    (hpc : ContinuousOn p Ω) (hpuc : ContinuousOn pu Ω)
    (hpu : ∀ z ∈ Ω, HasDerivAt (fun s => p (s, z.2)) (pu z) z.1)
    (h₁ : IsAxialSolution p q X₁ Xu₁ Xv₁ Y₁ Yu₁ Yv₁ Ω)
    (h₂ : IsAxialSolution p q X₂ Xu₂ Xv₂ Y₂ Yu₂ Yv₂ Ω)
    (cX₁ : ContinuousOn X₁ Ω) (cY₁ : ContinuousOn Y₁ Ω)
    (cX₂ : ContinuousOn X₂ Ω) (cY₂ : ContinuousOn Y₂ Ω)
    (hbd : ∀ ε > 0, ∃ K ⊆ Ω, IsCompact K ∧
      ∀ z ∈ Ω \ K, sigmaDist (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) ≤ ε) :
    ∀ z ∈ Ω, X₁ z = X₂ z ∧ Y₁ z = Y₂ z := by
  intro z hz
  have hle := weak_maximum_principle hΩ hp hq hpc hpuc hpu
    (S := fun z => sigmaDist (X₁ z) (Y₁ z) (X₂ z) (Y₂ z))
    (Su := fun z => sigmaDistDeriv (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) (Xu₁ z) (Yu₁ z) (Xu₂ z) (Yu₂ z))
    (Sv := fun z => sigmaDistDeriv (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) (Xv₁ z) (Yv₁ z) (Xv₂ z) (Yv₂ z))
    (continuousOn_sigmaDist h₁ h₂ cX₁ cY₁ cX₂ cY₂)
    (fun z hz => hasDerivAt_sigmaDist (h₁.pos z hz).ne' (h₂.pos z hz).ne'
      (h₁.derivXu z hz) (h₁.derivYu z hz) (h₂.derivXu z hz) (h₂.derivYu z hz))
    (fun z hz => hasDerivAt_sigmaDist (h₁.pos z hz).ne' (h₂.pos z hz).ne'
      (h₁.derivXv z hz) (h₁.derivYv z hz) (h₂.derivXv z hz) (h₂.derivYv z hz))
    (fun z hz => div_flux_sigmaDist_nonneg h₁ h₂ hz (hp z hz) (hq z hz)) hbd z hz
  exact (sigmaDist_eq_zero_iff (h₁.pos z hz) (h₂.pos z hz) _ _).1
    (le_antisymm hle (sigmaDist_nonneg (h₁.pos z hz) (h₂.pos z hz) _ _))

/-- **Uniqueness on a bounded region.** Two solutions on a bounded open set that are continuous up
to the boundary and agree on it, with `X > 0` there, coincide. -/
theorem axialSolution_unique_of_bounded (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : ∀ z ∈ Ω, 0 < p z) (hq : ∀ z ∈ Ω, 0 < q z)
    (hpc : ContinuousOn p Ω) (hpuc : ContinuousOn pu Ω)
    (hpu : ∀ z ∈ Ω, HasDerivAt (fun s => p (s, z.2)) (pu z) z.1)
    (h₁ : IsAxialSolution p q X₁ Xu₁ Xv₁ Y₁ Yu₁ Yv₁ Ω)
    (h₂ : IsAxialSolution p q X₂ Xu₂ Xv₂ Y₂ Yu₂ Yv₂ Ω)
    (cX₁ : ContinuousOn X₁ (closure Ω)) (cY₁ : ContinuousOn Y₁ (closure Ω))
    (cX₂ : ContinuousOn X₂ (closure Ω)) (cY₂ : ContinuousOn Y₂ (closure Ω))
    (hpos : ∀ z ∈ frontier Ω, 0 < X₁ z)
    (hX : EqOn X₁ X₂ (frontier Ω)) (hY : EqOn Y₁ Y₂ (frontier Ω)) :
    EqOn X₁ X₂ (closure Ω) ∧ EqOn Y₁ Y₂ (closure Ω) := by
  have hcl : ∀ z ∈ closure Ω, z ∈ Ω ∨ z ∈ frontier Ω := fun z hz => by
    by_cases h : z ∈ Ω
    · exact Or.inl h
    · exact Or.inr ⟨hz, by rwa [hΩ.interior_eq]⟩
  have pos₁ : ∀ z ∈ closure Ω, 0 < X₁ z := fun z hz => (hcl z hz).elim (h₁.pos z) (hpos z)
  have pos₂ : ∀ z ∈ closure Ω, 0 < X₂ z := fun z hz =>
    (hcl z hz).elim (h₂.pos z) fun h => hX h ▸ hpos z h
  have cS : ContinuousOn (fun z => sigmaDist (X₁ z) (Y₁ z) (X₂ z) (Y₂ z)) (closure Ω) :=
    ContinuousOn.div (((cX₁.sub cX₂).pow 2).add ((cY₁.sub cY₂).pow 2))
      ((continuousOn_const.mul cX₁).mul cX₂) fun z hz =>
        mul_ne_zero (mul_ne_zero two_ne_zero (pos₁ z hz).ne') (pos₂ z hz).ne'
  have key := axialSolution_unique hΩ hp hq hpc hpuc hpu h₁ h₂ (cX₁.mono subset_closure)
    (cY₁.mono subset_closure) (cX₂.mono subset_closure) (cY₂.mono subset_closure) ?_
  · exact ⟨fun z hz => (hcl z hz).elim (fun h => (key z h).1) (fun h => hX h),
      fun z hz => (hcl z hz).elim (fun h => (key z h).2) (fun h => hY h)⟩
  · intro ε hε
    refine ⟨closure Ω ∩ (fun z => sigmaDist (X₁ z) (Y₁ z) (X₂ z) (Y₂ z)) ⁻¹' Ici ε, ?_, ?_, ?_⟩
    · rintro z ⟨hz, hzε⟩
      refine (hcl z hz).resolve_right fun h => ?_
      have : sigmaDist (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) = 0 := by rw [hX h, hY h]; simp [sigmaDist]
      have hzε' : ε ≤ sigmaDist (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) := hzε
      linarith
    · exact hb.isCompact_closure.of_isClosed_subset
        (cS.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) inter_subset_left
    · rintro z ⟨hz, hzK⟩
      by_contra! h
      exact hzK ⟨subset_closure hz, h.le⟩

end Plane

/-! ## The Kerr pair

Units `G = c = 1`, mass `M`, rotation parameter `a = J/M`, Boyer-Lindquist coordinate `r`, and
`c = cos θ`. -/

section Kerr

/-- `Σ = r² + a² c²` with `c = cos θ`. -/
def kerrSigma (a r c : ℝ) : ℝ := r ^ 2 + a ^ 2 * c ^ 2

/-- `Δ = r² - 2 M r + a²`. -/
def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The squared norm of the axial Killing vector, `g_φφ`; see `kerrX_eq_metric` for the usual
form. -/
def kerrX (M a r c : ℝ) : ℝ :=
  (1 - c ^ 2) * (r ^ 2 + a ^ 2) + 2 * M * a ^ 2 * (1 - c ^ 2) ^ 2 * r / kerrSigma a r c

/-- The twist potential of the axial Killing vector, zero on the equator. On the axis it is
`±4 a M = ±4 J`. That it belongs to the metric is `kerr_twist_r` and `kerr_twist_c`. -/
def kerrY (M a r c : ℝ) : ℝ :=
  2 * a * M * c * (3 - c ^ 2) + 2 * M * a ^ 3 * (1 - c ^ 2) ^ 2 * c / kerrSigma a r c

/-- `∂X/∂r`. -/
def kerrXr (M a r c : ℝ) : ℝ :=
  2 * r * (1 - c ^ 2) +
    2 * M * a ^ 2 * (1 - c ^ 2) ^ 2 * (a ^ 2 * c ^ 2 - r ^ 2) / kerrSigma a r c ^ 2

/-- `∂X/∂c`. -/
def kerrXc (M a r c : ℝ) : ℝ :=
  -2 * c * (r ^ 2 + a ^ 2) - 8 * M * a ^ 2 * c * (1 - c ^ 2) * r / kerrSigma a r c -
    4 * M * a ^ 4 * c * (1 - c ^ 2) ^ 2 * r / kerrSigma a r c ^ 2

/-- `∂Y/∂r`. -/
def kerrYr (M a r c : ℝ) : ℝ :=
  -4 * M * a ^ 3 * (1 - c ^ 2) ^ 2 * c * r / kerrSigma a r c ^ 2

/-- `∂Y/∂c`. -/
def kerrYc (M a r c : ℝ) : ℝ :=
  6 * a * M * (1 - c ^ 2) - 8 * M * a ^ 3 * c ^ 2 * (1 - c ^ 2) / kerrSigma a r c +
    2 * M * a ^ 3 * (1 - c ^ 2) ^ 2 * (r ^ 2 - a ^ 2 * c ^ 2) / kerrSigma a r c ^ 2

/-- `∂²X/∂r²`. -/
def kerrXrr (M a r c : ℝ) : ℝ :=
  2 * (1 - c ^ 2) + 4 * M * a ^ 2 * (1 - c ^ 2) ^ 2 * (r ^ 3 - 3 * r * a ^ 2 * c ^ 2) /
    kerrSigma a r c ^ 3

/-- `∂²X/∂c²`. -/
def kerrXcc (M a r c : ℝ) : ℝ :=
  -2 * (r ^ 2 + a ^ 2) - 8 * M * a ^ 2 * (1 - 3 * c ^ 2) * r / kerrSigma a r c +
    32 * M * a ^ 4 * c ^ 2 * (1 - c ^ 2) * r / kerrSigma a r c ^ 2 -
    4 * M * a ^ 4 * (1 - c ^ 2) ^ 2 * (r ^ 3 - 3 * r * a ^ 2 * c ^ 2) / kerrSigma a r c ^ 3

/-- `∂²Y/∂r²`. -/
def kerrYrr (M a r c : ℝ) : ℝ :=
  4 * M * a ^ 2 * (1 - c ^ 2) ^ 2 * (3 * r ^ 2 * a * c - a ^ 3 * c ^ 3) / kerrSigma a r c ^ 3

/-- `∂²Y/∂c²`. -/
def kerrYcc (M a r c : ℝ) : ℝ :=
  -12 * a * M * c - 8 * M * a ^ 3 * (1 - 3 * c ^ 2) * c / kerrSigma a r c -
    16 * M * a ^ 3 * c * (1 - c ^ 2) * (r ^ 2 - a ^ 2 * c ^ 2) / kerrSigma a r c ^ 2 -
    4 * M * a ^ 4 * (1 - c ^ 2) ^ 2 * (3 * r ^ 2 * a * c - a ^ 3 * c ^ 3) / kerrSigma a r c ^ 3

variable {M a r c : ℝ}

/-- `∂Σ/∂r = 2 r`. -/
theorem hasDerivAt_kerrSigma_r (a r c : ℝ) :
    HasDerivAt (fun r => kerrSigma a r c) (2 * r) r := by
  simpa [kerrSigma] using (hasDerivAt_pow 2 r).add_const (a ^ 2 * c ^ 2)

/-- `∂Σ/∂c = 2 a² c`. -/
theorem hasDerivAt_kerrSigma_c (a r c : ℝ) :
    HasDerivAt (fun c => kerrSigma a r c) (2 * a ^ 2 * c) c := by
  have h := ((hasDerivAt_pow 2 c).const_mul (a ^ 2)).const_add (r ^ 2)
  exact h.congr_deriv (by push_cast; ring)

/-- `kerrXr` is the `r` derivative of `kerrX`. -/
theorem hasDerivAt_kerrX_r (h : kerrSigma a r c ≠ 0) :
    HasDerivAt (fun r => kerrX M a r c) (kerrXr M a r c) r := by
  have h1 := (((hasDerivAt_pow 2 r).add_const (a ^ 2)).const_mul (1 - c ^ 2)).fun_add
    (((hasDerivAt_id' r).const_mul (2 * M * a ^ 2 * (1 - c ^ 2) ^ 2)).fun_div
      (hasDerivAt_kerrSigma_r a r c) h)
  refine h1.congr_deriv ?_
  unfold kerrXr
  field_simp
  unfold kerrSigma
  push_cast
  ring

/-- `kerrYr` is the `r` derivative of `kerrY`. -/
theorem hasDerivAt_kerrY_r (h : kerrSigma a r c ≠ 0) :
    HasDerivAt (fun r => kerrY M a r c) (kerrYr M a r c) r := by
  have h1 := ((hasDerivAt_const r (2 * M * a ^ 3 * (1 - c ^ 2) ^ 2 * c)).fun_div
      (hasDerivAt_kerrSigma_r a r c) h).const_add (2 * a * M * c * (3 - c ^ 2))
  refine h1.congr_deriv ?_
  unfold kerrYr
  ring

/-- `kerrXrr` is the `r` derivative of `kerrXr`. -/
theorem hasDerivAt_kerrXr_r (h : kerrSigma a r c ≠ 0) :
    HasDerivAt (fun r => kerrXr M a r c) (kerrXrr M a r c) r := by
  have h1 := (((hasDerivAt_id' r).const_mul 2).mul_const (1 - c ^ 2)).fun_add
    ((((hasDerivAt_pow 2 r).const_sub (a ^ 2 * c ^ 2)).const_mul
      (2 * M * a ^ 2 * (1 - c ^ 2) ^ 2)).fun_div
      ((hasDerivAt_kerrSigma_r a r c).fun_pow 2) (pow_ne_zero 2 h))
  refine h1.congr_deriv ?_
  unfold kerrXrr
  field_simp
  unfold kerrSigma
  push_cast
  ring

/-- `kerrYrr` is the `r` derivative of `kerrYr`. -/
theorem hasDerivAt_kerrYr_r (h : kerrSigma a r c ≠ 0) :
    HasDerivAt (fun r => kerrYr M a r c) (kerrYrr M a r c) r := by
  have h1 := ((hasDerivAt_id' r).const_mul (-4 * M * a ^ 3 * (1 - c ^ 2) ^ 2 * c)).fun_div
      ((hasDerivAt_kerrSigma_r a r c).fun_pow 2) (pow_ne_zero 2 h)
  refine h1.congr_deriv ?_
  unfold kerrYrr
  field_simp
  unfold kerrSigma
  push_cast
  ring

private lemma hasDerivAt_q (c : ℝ) : HasDerivAt (fun c : ℝ => 1 - c ^ 2) (-2 * c) c := by
  simpa using (hasDerivAt_pow 2 c).const_sub 1

/-- `kerrXc` is the `c` derivative of `kerrX`. -/
theorem hasDerivAt_kerrX_c (h : kerrSigma a r c ≠ 0) :
    HasDerivAt (fun c => kerrX M a r c) (kerrXc M a r c) c := by
  have hq := hasDerivAt_q c
  have h1 := (hq.mul_const (r ^ 2 + a ^ 2)).fun_add
    ((((hq.fun_pow 2).const_mul (2 * M * a ^ 2)).mul_const r).fun_div
      (hasDerivAt_kerrSigma_c a r c) h)
  refine h1.congr_deriv ?_
  unfold kerrXc
  field_simp
  unfold kerrSigma
  push_cast
  ring

/-- `kerrYc` is the `c` derivative of `kerrY`. -/
theorem hasDerivAt_kerrY_c (h : kerrSigma a r c ≠ 0) :
    HasDerivAt (fun c => kerrY M a r c) (kerrYc M a r c) c := by
  have hq := hasDerivAt_q c
  have h1 := (((hasDerivAt_id' c).const_mul (2 * a * M)).fun_mul
    ((hasDerivAt_pow 2 c).const_sub 3)).fun_add
    ((((hq.fun_pow 2).const_mul (2 * M * a ^ 3)).fun_mul (hasDerivAt_id' c)).fun_div
      (hasDerivAt_kerrSigma_c a r c) h)
  refine h1.congr_deriv ?_
  unfold kerrYc
  field_simp
  unfold kerrSigma
  push_cast
  ring

/-- `kerrXcc` is the `c` derivative of `kerrXc`. -/
theorem hasDerivAt_kerrXc_c (h : kerrSigma a r c ≠ 0) :
    HasDerivAt (fun c => kerrXc M a r c) (kerrXcc M a r c) c := by
  have hq := hasDerivAt_q c
  have hS := hasDerivAt_kerrSigma_c a r c
  have h1 := ((((hasDerivAt_id' c).const_mul (-2)).mul_const (r ^ 2 + a ^ 2)).fun_sub
    (((((hasDerivAt_id' c).const_mul (8 * M * a ^ 2)).fun_mul hq).mul_const r).fun_div
      hS h)).fun_sub
    (((((hasDerivAt_id' c).const_mul (4 * M * a ^ 4)).fun_mul (hq.fun_pow 2)).mul_const r).fun_div
      (hS.fun_pow 2) (pow_ne_zero 2 h))
  refine h1.congr_deriv ?_
  unfold kerrXcc
  field_simp
  unfold kerrSigma
  push_cast
  ring

/-- `kerrYcc` is the `c` derivative of `kerrYc`. -/
theorem hasDerivAt_kerrYc_c (h : kerrSigma a r c ≠ 0) :
    HasDerivAt (fun c => kerrYc M a r c) (kerrYcc M a r c) c := by
  have hq := hasDerivAt_q c
  have hS := hasDerivAt_kerrSigma_c a r c
  have h1 := ((hq.const_mul (6 * a * M)).fun_sub
    ((((hasDerivAt_pow 2 c).const_mul (8 * M * a ^ 3)).fun_mul hq).fun_div hS h)).fun_add
    ((((hq.fun_pow 2).const_mul (2 * M * a ^ 3)).fun_mul
      (((hasDerivAt_pow 2 c).const_mul (a ^ 2)).const_sub (r ^ 2))).fun_div
      (hS.fun_pow 2) (pow_ne_zero 2 h))
  refine h1.congr_deriv ?_
  unfold kerrYcc
  field_simp
  unfold kerrSigma
  push_cast
  ring

/-- **The Kerr pair solves the equation for `X`**, multiplied by `X`:
`X (∂ᵣ(Δ Xᵣ) + ∂_c((1 - c²) X_c)) = Δ (Xᵣ² - Yᵣ²) + (1 - c²)(X_c² - Y_c²)`, with the derivatives of
the products written out. It holds for every real `M` and `a` where `Σ ≠ 0`. -/
theorem kerr_fieldEq_X (h : kerrSigma a r c ≠ 0) :
    kerrX M a r c * ((2 * r - 2 * M) * kerrXr M a r c + kerrDelta M a r * kerrXrr M a r c +
        (-2 * c * kerrXc M a r c + (1 - c ^ 2) * kerrXcc M a r c)) =
      kerrDelta M a r * (kerrXr M a r c ^ 2 - kerrYr M a r c ^ 2) +
        (1 - c ^ 2) * (kerrXc M a r c ^ 2 - kerrYc M a r c ^ 2) := by
  unfold kerrX kerrXr kerrXc kerrXrr kerrXcc kerrYr kerrYc kerrDelta
  field_simp
  unfold kerrSigma
  ring

/-- **The Kerr pair solves the equation for `Y`**, multiplied by `X`. -/
theorem kerr_fieldEq_Y (h : kerrSigma a r c ≠ 0) :
    kerrX M a r c * ((2 * r - 2 * M) * kerrYr M a r c + kerrDelta M a r * kerrYrr M a r c +
        (-2 * c * kerrYc M a r c + (1 - c ^ 2) * kerrYcc M a r c)) =
      2 * (kerrDelta M a r * (kerrXr M a r c * kerrYr M a r c) +
        (1 - c ^ 2) * (kerrXc M a r c * kerrYc M a r c)) := by
  unfold kerrX kerrXr kerrXc kerrYr kerrYc kerrYrr kerrYcc kerrDelta
  field_simp
  unfold kerrSigma
  ring

/-- The metric component `g_tφ = -2 M a r sin²θ / Σ`, signature `(-,+,+,+)`. -/
def kerrW (M a r c : ℝ) : ℝ := -(2 * M * a * r * (1 - c ^ 2)) / kerrSigma a r c

/-- `X` is the metric component `g_φφ = sin²θ ((r² + a²)² - a² Δ sin²θ) / Σ`. -/
theorem kerrX_eq_metric (h : kerrSigma a r c ≠ 0) :
    kerrX M a r c = (1 - c ^ 2) *
      ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - c ^ 2)) / kerrSigma a r c := by
  unfold kerrX kerrDelta
  field_simp
  unfold kerrSigma
  ring

/-- **`Y` is the twist potential, first component**: `∂ᵣ(g_tφ/g_φφ) = (1 - c²) Y_c / X²`. -/
theorem kerr_twist_r (h : kerrSigma a r c ≠ 0) (hX : kerrX M a r c ≠ 0) :
    HasDerivAt (fun r => kerrW M a r c / kerrX M a r c)
      ((1 - c ^ 2) * kerrYc M a r c / kerrX M a r c ^ 2) r := by
  have h1 := ((((hasDerivAt_id' r).const_mul (2 * M * a)).mul_const (1 - c ^ 2)).fun_neg.fun_div
    (hasDerivAt_kerrSigma_r a r c) h).fun_div (hasDerivAt_kerrX_r (M := M) h) hX
  refine h1.congr_deriv ?_
  congr 1
  unfold kerrX kerrXr kerrYc
  field_simp
  unfold kerrSigma
  ring

/-- **`Y` is the twist potential, second component**: `∂_c(g_tφ/g_φφ) = -Δ Yᵣ / X²`. -/
theorem kerr_twist_c (h : kerrSigma a r c ≠ 0) (hX : kerrX M a r c ≠ 0) :
    HasDerivAt (fun c => kerrW M a r c / kerrX M a r c)
      (-(kerrDelta M a r * kerrYr M a r c) / kerrX M a r c ^ 2) c := by
  have h1 := (((hasDerivAt_q c).const_mul (2 * M * a * r)).fun_neg.fun_div
    (hasDerivAt_kerrSigma_c a r c) h).fun_div (hasDerivAt_kerrX_c (M := M) h) hX
  refine h1.congr_deriv ?_
  congr 1
  unfold kerrX kerrXc kerrYr kerrDelta
  field_simp
  unfold kerrSigma
  ring

/-- `X > 0` off the axis for `r > 0`. -/
theorem kerrX_pos (hM : 0 ≤ M) (hr : 0 < r) (hc : c ^ 2 < 1) : 0 < kerrX M a r c := by
  have h1 : 0 < 1 - c ^ 2 := by linarith
  unfold kerrX kerrSigma
  positivity

/-- The exterior region `x > 1`, `-1 < c < 1`, the same for all black holes. The horizon is at
`x = 1` and the axis at `c = ±1`. -/
def kerrExterior : Set (ℝ × ℝ) := Ioi 1 ×ˢ Ioo (-1) 1

/-- **Every Kerr black hole below extremality solves the axial Killing system**, with
`r = M + σ x`, `σ² = M² - a²`, `σ > 0`, on any part of the exterior. The rotation parameter `a` may
be zero or of either sign. -/
theorem kerr_isAxialSolution {M a σ : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hsub : a ^ 2 + σ ^ 2 = M ^ 2)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ kerrExterior) :
    IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2)
      (fun z => kerrX M a (M + σ * z.1) z.2) (fun z => σ * kerrXr M a (M + σ * z.1) z.2)
      (fun z => kerrXc M a (M + σ * z.1) z.2)
      (fun z => kerrY M a (M + σ * z.1) z.2) (fun z => σ * kerrYr M a (M + σ * z.1) z.2)
      (fun z => kerrYc M a (M + σ * z.1) z.2) Ω := by
  have hr : ∀ z ∈ Ω, 0 < M + σ * z.1 := fun z hz => by
    have h1 : (1 : ℝ) < z.1 := (hΩ hz).1
    positivity
  have hc : ∀ z ∈ Ω, z.2 ^ 2 < 1 := fun z hz => by
    have h1 : -1 < z.2 ∧ z.2 < 1 := (hΩ hz).2
    nlinarith
  have hS : ∀ z ∈ Ω, kerrSigma a (M + σ * z.1) z.2 ≠ 0 := fun z hz => by
    have := hr z hz
    unfold kerrSigma
    positivity
  have hX : ∀ z ∈ Ω, 0 < kerrX M a (M + σ * z.1) z.2 := fun z hz =>
    kerrX_pos hM.le (hr z hz) (hc z hz)
  have hline : ∀ x : ℝ, HasDerivAt (fun x => M + σ * x) σ x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul σ).const_add M
  have hΔ : ∀ x : ℝ, kerrDelta M a (M + σ * x) = σ ^ 2 * (x ^ 2 - 1) := fun x => by
    unfold kerrDelta
    linear_combination hsub
  have hw : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * x) x := fun x => by
    simpa using (hasDerivAt_pow 2 x).sub_const 1
  refine ⟨hX, ?_, fun z hz => hasDerivAt_kerrX_c (hS z hz), ?_,
    fun z hz => hasDerivAt_kerrY_c (hS z hz), ?_, ?_⟩
  · intro z hz
    exact ((hasDerivAt_kerrX_r (hS z hz)).comp z.1 (hline z.1)).congr_deriv (mul_comm _ _)
  · intro z hz
    exact ((hasDerivAt_kerrY_r (hS z hz)).comp z.1 (hline z.1)).congr_deriv (mul_comm _ _)
  · intro z hz
    refine ⟨_, _, (hw z.1).fun_mul
      ((HasDerivAt.comp (h₂ := fun r => kerrXr M a r z.2) z.1
        (hasDerivAt_kerrXr_r (hS z hz)) (hline z.1)).const_mul σ),
      (hasDerivAt_q z.2).fun_mul
        (hasDerivAt_kerrXc_c (M := M) (r := M + σ * z.1) (hS z hz)), ?_⟩
    rw [eq_div_iff (hX z hz).ne']
    have h := kerr_fieldEq_X (M := M) (hS z hz)
    rw [hΔ] at h
    linear_combination h
  · intro z hz
    refine ⟨_, _, (hw z.1).fun_mul
      ((HasDerivAt.comp (h₂ := fun r => kerrYr M a r z.2) z.1
        (hasDerivAt_kerrYr_r (hS z hz)) (hline z.1)).const_mul σ),
      (hasDerivAt_q z.2).fun_mul
        (hasDerivAt_kerrYc_c (M := M) (r := M + σ * z.1) (hS z hz)), ?_⟩
    rw [eq_div_iff (hX z hz).ne']
    have h := kerr_fieldEq_Y (M := M) (hS z hz)
    rw [hΔ] at h
    linear_combination h

/-- The same for a member `(M, J)` of `NoHairTheorem.KerrFamilyParams` with `J² < M⁴`: `a = J/M` and
`σ = √(M⁴ - J²)/M`. -/
theorem kerrFamilyParams_isAxialSolution (k : NoHairTheorem.KerrFamilyParams)
    (hk : k.J ^ 2 < k.M ^ 4) {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ kerrExterior) :
    IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2)
      (fun z => kerrX k.M (k.J / k.M) (k.M + √(k.M ^ 4 - k.J ^ 2) / k.M * z.1) z.2)
      (fun z => √(k.M ^ 4 - k.J ^ 2) / k.M *
        kerrXr k.M (k.J / k.M) (k.M + √(k.M ^ 4 - k.J ^ 2) / k.M * z.1) z.2)
      (fun z => kerrXc k.M (k.J / k.M) (k.M + √(k.M ^ 4 - k.J ^ 2) / k.M * z.1) z.2)
      (fun z => kerrY k.M (k.J / k.M) (k.M + √(k.M ^ 4 - k.J ^ 2) / k.M * z.1) z.2)
      (fun z => √(k.M ^ 4 - k.J ^ 2) / k.M *
        kerrYr k.M (k.J / k.M) (k.M + √(k.M ^ 4 - k.J ^ 2) / k.M * z.1) z.2)
      (fun z => kerrYc k.M (k.J / k.M) (k.M + √(k.M ^ 4 - k.J ^ 2) / k.M * z.1) z.2) Ω := by
  have hM := k.hM_pos
  refine kerr_isAxialSolution hM (div_pos (Real.sqrt_pos.2 (sub_pos.2 hk)) hM) ?_ hΩ
  rw [div_pow, div_pow, Real.sq_sqrt (sub_pos.2 hk).le]
  field_simp
  ring

/-- The Kerr pair is continuous on the exterior. -/
theorem continuousOn_kerr {M a σ : ℝ} (hM : 0 < M) (hσ : 0 < σ) :
    ContinuousOn (fun z : ℝ × ℝ => kerrX M a (M + σ * z.1) z.2) kerrExterior ∧
      ContinuousOn (fun z : ℝ × ℝ => kerrY M a (M + σ * z.1) z.2) kerrExterior := by
  have hS : ∀ z ∈ kerrExterior, kerrSigma a (M + σ * z.1) z.2 ≠ 0 := fun z hz => by
    have h1 : (1 : ℝ) < z.1 := hz.1
    unfold kerrSigma
    positivity
  have c₀ : Continuous fun z : ℝ × ℝ => (M + σ * z.1) ^ 2 + a ^ 2 * z.2 ^ 2 := by fun_prop
  have cS : ContinuousOn (fun z : ℝ × ℝ => kerrSigma a (M + σ * z.1) z.2) kerrExterior :=
    c₀.continuousOn
  have c₁ : Continuous fun z : ℝ × ℝ => (1 - z.2 ^ 2) * ((M + σ * z.1) ^ 2 + a ^ 2) := by fun_prop
  have c₂ : Continuous fun z : ℝ × ℝ =>
      2 * M * a ^ 2 * (1 - z.2 ^ 2) ^ 2 * (M + σ * z.1) := by fun_prop
  have c₃ : Continuous fun z : ℝ × ℝ => 2 * a * M * z.2 * (3 - z.2 ^ 2) := by fun_prop
  have c₄ : Continuous fun z : ℝ × ℝ => 2 * M * a ^ 3 * (1 - z.2 ^ 2) ^ 2 * z.2 := by fun_prop
  exact ⟨c₁.continuousOn.add (c₂.continuousOn.div cS hS),
    c₃.continuousOn.add (c₄.continuousOn.div cS hS)⟩

/-- **A solution with the boundary values of a Kerr black hole is that black hole**, on a bounded
region whose closure lies in the exterior, away from the horizon and the axis. -/
theorem kerr_unique_of_bounded {M a σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hsub : a ^ 2 + σ ^ 2 = M ^ 2) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hcl : closure Ω ⊆ kerrExterior)
    {X Xu Xv Y Yu Yv : ℝ × ℝ → ℝ}
    (h : IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2) X Xu Xv Y Yu Yv Ω)
    (cX : ContinuousOn X (closure Ω)) (cY : ContinuousOn Y (closure Ω))
    (hX : EqOn X (fun z => kerrX M a (M + σ * z.1) z.2) (frontier Ω))
    (hY : EqOn Y (fun z => kerrY M a (M + σ * z.1) z.2) (frontier Ω)) :
    EqOn X (fun z => kerrX M a (M + σ * z.1) z.2) (closure Ω) ∧
      EqOn Y (fun z => kerrY M a (M + σ * z.1) z.2) (closure Ω) := by
  have hsubΩ : Ω ⊆ kerrExterior := subset_closure.trans hcl
  have hK := kerr_isAxialSolution hM hσ hsub hcl
  refine axialSolution_unique_of_bounded (pu := fun z => 2 * z.1) hΩ hb (fun z hz => ?_)
    (fun z hz => ?_) (by fun_prop) (by fun_prop) (fun z _ => ?_) h
    (kerr_isAxialSolution hM hσ hsub hsubΩ) cX cY ((continuousOn_kerr hM hσ).1.mono hcl)
    ((continuousOn_kerr hM hσ).2.mono hcl) (fun z hz => ?_) hX hY
  · have h1 : (1 : ℝ) < z.1 := (hsubΩ hz).1
    change 0 < z.1 ^ 2 - 1
    nlinarith
  · have h1 : -1 < z.2 ∧ z.2 < 1 := (hsubΩ hz).2
    change 0 < 1 - z.2 ^ 2
    nlinarith
  · simpa using (hasDerivAt_pow 2 z.1).sub_const 1
  · rw [hX hz]
    exact hK.pos z (frontier_subset_closure hz)

/-- **The boundary condition matters.** The black holes `(M, a) = (5/4, 3/4)` and `(5/3, 4/3)` have
the same `σ = 1`, solve the same system on the whole exterior, and differ at every point of the
equator. -/
theorem kerr_members_differ :
    (∀ M a : ℝ, (M = 5 / 4 ∧ a = 3 / 4) ∨ (M = 5 / 3 ∧ a = 4 / 3) →
      IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2)
        (fun z => kerrX M a (M + 1 * z.1) z.2) (fun z => 1 * kerrXr M a (M + 1 * z.1) z.2)
        (fun z => kerrXc M a (M + 1 * z.1) z.2)
        (fun z => kerrY M a (M + 1 * z.1) z.2) (fun z => 1 * kerrYr M a (M + 1 * z.1) z.2)
        (fun z => kerrYc M a (M + 1 * z.1) z.2) kerrExterior) ∧
      ∀ x : ℝ, 1 < x →
        kerrX (5 / 4) (3 / 4) (5 / 4 + 1 * x) 0 < kerrX (5 / 3) (4 / 3) (5 / 3 + 1 * x) 0 := by
  constructor
  · rintro M a (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact kerr_isAxialSolution (by norm_num) one_pos (by norm_num) subset_rfl
  · intro x hx
    unfold kerrX kerrSigma
    have h1 : 0 < 5 / 4 + 1 * x := by linarith
    have h2 : 0 < 5 / 3 + 1 * x := by linarith
    rw [← sub_pos]
    have key : (1 - (0 : ℝ) ^ 2) * ((5 / 3 + 1 * x) ^ 2 + (4 / 3) ^ 2) +
        2 * (5 / 3) * (4 / 3) ^ 2 * (1 - 0 ^ 2) ^ 2 * (5 / 3 + 1 * x) /
          ((5 / 3 + 1 * x) ^ 2 + (4 / 3) ^ 2 * 0 ^ 2) -
        ((1 - 0 ^ 2) * ((5 / 4 + 1 * x) ^ 2 + (3 / 4) ^ 2) +
        2 * (5 / 4) * (3 / 4) ^ 2 * (1 - 0 ^ 2) ^ 2 * (5 / 4 + 1 * x) /
          ((5 / 4 + 1 * x) ^ 2 + (3 / 4) ^ 2 * 0 ^ 2)) =
        (5 / 3 + x) ^ 2 + 16 / 9 - (5 / 4 + x) ^ 2 - 9 / 16 +
          (160 / 27 * (5 / 4 + x) - 45 / 32 * (5 / 3 + x)) /
            ((5 / 3 + 1 * x) * (5 / 4 + 1 * x)) := by
      field_simp
      ring
    rw [key]
    have h3 : 0 < (160 / 27 * (5 / 4 + x) - 45 / 32 * (5 / 3 + x)) /
        ((5 / 3 + 1 * x) * (5 / 4 + 1 * x)) := div_pos (by linarith) (mul_pos h2 h1)
    nlinarith

end Kerr

/-! ## Uniqueness on the whole exterior -/

/-- **Maximum principle on the exterior with a bound at the axis and the horizon and decay at
infinity.** A function `S` with `∂ₓ((x² - 1) ∂ₓS) + ∂_c((1 - c²) ∂_c S) ≥ 0` on the exterior that is
bounded there and tends to zero as `x → ∞`, uniformly in `c`, is at most zero. Nothing is assumed
about the limit of `S` at the axis or at the horizon. Proof: the barrier
`h = -(1/2) log ((x² - 1)(1 - c²))` solves the equation with zero on the right and tends to `+∞`
there, so `weak_maximum_principle` applies to `S - ε - δ (h + log R)` on `x < R`; then `δ → 0` and
`ε → 0`. -/
theorem exterior_maximum_principle {S Su Sv : ℝ × ℝ → ℝ} {B : ℝ}
    (hS : ContinuousOn S kerrExterior)
    (hSu : ∀ z ∈ kerrExterior, HasDerivAt (fun s => S (s, z.2)) (Su z) z.1)
    (hSv : ∀ z ∈ kerrExterior, HasDerivAt (fun t => S (z.1, t)) (Sv z) z.2)
    (hdiv : ∀ z ∈ kerrExterior, ∃ A B, HasDerivAt (fun s => (s ^ 2 - 1) * Su (s, z.2)) A z.1 ∧
      HasDerivAt (fun t => (1 - t ^ 2) * Sv (z.1, t)) B z.2 ∧ 0 ≤ A + B)
    (hB : ∀ z ∈ kerrExterior, S z ≤ B)
    (hinf : ∀ ε > 0, ∃ R, ∀ z ∈ kerrExterior, R ≤ z.1 → S z ≤ ε) :
    ∀ z ∈ kerrExterior, S z ≤ 0 := by
  intro z₀ hz₀
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨R₀, hR₀⟩ := hinf ε hε
  set R := max (max R₀ 1) z₀.1 + 1 with hR
  have hR₀R : R₀ ≤ R - 1 := by
    rw [hR, add_sub_cancel_right]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h1R : 1 ≤ R - 1 := by
    rw [hR, add_sub_cancel_right]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hz₀R : z₀.1 < R := by
    have : z₀.1 ≤ R - 1 := by rw [hR, add_sub_cancel_right]; exact le_max_right _ _
    linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  set w : ℝ × ℝ → ℝ := fun z => (z.1 ^ 2 - 1) * (1 - z.2 ^ 2) with hw
  have hx : ∀ z ∈ kerrExterior, 0 < z.1 ^ 2 - 1 := fun z hz => by
    have h1 : (1 : ℝ) < z.1 := hz.1
    nlinarith
  have hc : ∀ z ∈ kerrExterior, 0 < 1 - z.2 ^ 2 := fun z hz => by
    have h1 : -1 < z.2 ∧ z.2 < 1 := hz.2
    nlinarith
  have hwpos : ∀ z ∈ kerrExterior, 0 < w z := fun z hz => mul_pos (hx z hz) (hc z hz)
  have hwc : Continuous w := by fun_prop
  set b : ℝ × ℝ → ℝ := fun z => Real.log R - Real.log (w z) / 2 with hb
  have hb0 : ∀ z ∈ kerrExterior, z.1 < R → 0 ≤ b z := fun z hz hzR => by
    have h1 : (1 : ℝ) < z.1 := hz.1
    have h2 : w z ≤ R ^ 2 := by
      have := hx z hz
      simp only [hw]
      nlinarith [sq_nonneg z.2]
    have h3 := Real.log_le_log (hwpos z hz) h2
    rw [Real.log_pow] at h3
    simp only [hb]
    push_cast at h3
    linarith
  set Ω : Set (ℝ × ℝ) := Ioo 1 R ×ˢ Ioo (-1) 1 with hΩdef
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hsub : Ω ⊆ kerrExterior := fun z hz => ⟨hz.1.1, hz.2⟩
  have key : ∀ δ > 0, S z₀ ≤ ε + δ * b z₀ := by
    intro δ hδ
    have hmain := weak_maximum_principle (p := fun z => z.1 ^ 2 - 1) (q := fun z => 1 - z.2 ^ 2)
      (pu := fun z => 2 * z.1) (S := fun z => S z - ε - δ * b z)
      (Su := fun z => Su z + δ * (z.1 / (z.1 ^ 2 - 1)))
      (Sv := fun z => Sv z - δ * (z.2 / (1 - z.2 ^ 2))) hΩ (fun z hz => hx z (hsub hz))
      (fun z hz => hc z (hsub hz)) (by fun_prop) (by fun_prop)
      (fun z _ => by simpa using (hasDerivAt_pow 2 z.1).sub_const 1) ?_ ?_ ?_ ?_ ?_ z₀
      ⟨⟨hz₀.1, hz₀R⟩, hz₀.2⟩
    · linarith
    · refine ((hS.mono hsub).sub continuousOn_const).sub (continuousOn_const.mul ?_)
      exact continuousOn_const.sub
        ((hwc.continuousOn.log fun z hz => (hwpos z (hsub hz)).ne').div_const 2)
    · intro z hz
      have h1 := hx z (hsub hz)
      have h2 := hc z (hsub hz)
      have hl := ((((hasDerivAt_pow 2 z.1).sub_const 1).mul_const (1 - z.2 ^ 2)).log
        (mul_pos h1 h2).ne').div_const 2
      refine (((hSu z (hsub hz)).sub_const ε).fun_sub
        ((hl.const_sub (Real.log R)).const_mul δ)).congr_deriv ?_
      field_simp
      push_cast
      ring
    · intro z hz
      have h1 := hx z (hsub hz)
      have h2 := hc z (hsub hz)
      have hl := ((((hasDerivAt_pow 2 z.2).const_sub 1).const_mul (z.1 ^ 2 - 1)).log
        (mul_pos h1 h2).ne').div_const 2
      refine (((hSv z (hsub hz)).sub_const ε).fun_sub
        ((hl.const_sub (Real.log R)).const_mul δ)).congr_deriv ?_
      field_simp
      push_cast
      ring
    · intro z hz
      obtain ⟨A, B, hA, hB, hAB⟩ := hdiv z (hsub hz)
      refine ⟨A + δ, B - δ, ?_, ?_, by linarith⟩
      · refine (hA.fun_add ((hasDerivAt_id' z.1).const_mul δ)).congr_deriv (by ring)
          |>.congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds (show (1 : ℝ) < z.1 from hz.1.1)] with s hs
        have : s ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp
      · refine (hB.fun_sub ((hasDerivAt_id' z.2).const_mul δ)).congr_deriv (by ring)
          |>.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hz.2.1 hz.2.2] with t ht
        have : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
        field_simp
    · intro ε' hε'
      set η := Real.exp (-(2 * (|B| / δ))) with hη
      have hη0 : 0 < η := Real.exp_pos _
      refine ⟨(Icc 1 (R - 1) ×ˢ Icc (-1) 1) ∩ w ⁻¹' Ici η, ?_, ?_, ?_⟩
      · rintro z ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
        have h5' : 0 < (z.1 ^ 2 - 1) * (1 - z.2 ^ 2) := hη0.trans_le h5
        have h6 : 0 ≤ z.1 ^ 2 - 1 := by nlinarith
        have h7 : 0 ≤ 1 - z.2 ^ 2 := by nlinarith
        refine ⟨⟨lt_of_le_of_ne h1 ?_, by linarith⟩, lt_of_le_of_ne h3 ?_, lt_of_le_of_ne h4 ?_⟩
        · intro h; rw [← h] at h5'; norm_num at h5'
        · intro h; rw [← h] at h5'; norm_num at h5'
        · intro h; rw [h] at h5'; norm_num at h5'
      · exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_Ici.preimage hwc)
      · rintro z ⟨hz, hzK⟩
        have hzE := hsub hz
        have hbz := mul_nonneg hδ.le (hb0 z hzE hz.1.2)
        by_cases hzR : z.1 ≤ R - 1
        · have hwη : w z < η := by
            by_contra! h
            exact hzK ⟨⟨⟨hz.1.1.le, hzR⟩, hz.2.1.le, hz.2.2.le⟩, h⟩
          have h1 := Real.log_lt_log (hwpos z hzE) hwη
          rw [hη, Real.log_exp] at h1
          have h2 : |B| / δ ≤ b z := by simp only [hb]; linarith
          have h3 : |B| ≤ δ * b z := by rwa [div_le_iff₀' hδ] at h2
          have h4 := hB z hzE
          have h5 := le_abs_self B
          linarith
        · have h4 := hR₀ z hzE (by linarith)
          linarith
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  have hb1 : 0 < b z₀ + 1 := by have := hb0 z₀ hz₀ hz₀R; linarith
  have h := key (ε' / (b z₀ + 1)) (div_pos hε' hb1)
  have h2 : ε' / (b z₀ + 1) * b z₀ ≤ ε' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb1]
    nlinarith
  linarith

/-- **Uniqueness on the exterior from a bound near the axis and the horizon and decay at infinity.**
Two solutions on the whole exterior coincide if the function `S` of the pair is bounded there and
tends to zero as `x → ∞`, uniformly in `c`. Both conditions are hypotheses. They are
expected for regular asymptotically flat solutions with the same mass and angular momentum, which
is not proved here. Neither condition can be dropped: see
`schwarzschild_pair_decay_needed` for the condition at infinity and
`schwarzschild_pair_bound_needed` for the bound. -/
theorem exteriorSolution_unique {X₁ Xu₁ Xv₁ Y₁ Yu₁ Yv₁ X₂ Xu₂ Xv₂ Y₂ Yu₂ Yv₂ : ℝ × ℝ → ℝ}
    (h₁ : IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2)
      X₁ Xu₁ Xv₁ Y₁ Yu₁ Yv₁ kerrExterior)
    (h₂ : IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2)
      X₂ Xu₂ Xv₂ Y₂ Yu₂ Yv₂ kerrExterior)
    (cX₁ : ContinuousOn X₁ kerrExterior) (cY₁ : ContinuousOn Y₁ kerrExterior)
    (cX₂ : ContinuousOn X₂ kerrExterior) (cY₂ : ContinuousOn Y₂ kerrExterior) {B : ℝ}
    (hB : ∀ z ∈ kerrExterior, sigmaDist (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) ≤ B)
    (hinf : ∀ ε > 0, ∃ R, ∀ z ∈ kerrExterior, R ≤ z.1 →
      sigmaDist (X₁ z) (Y₁ z) (X₂ z) (Y₂ z) ≤ ε) :
    EqOn X₁ X₂ kerrExterior ∧ EqOn Y₁ Y₂ kerrExterior := by
  have key : ∀ z ∈ kerrExterior, X₁ z = X₂ z ∧ Y₁ z = Y₂ z := by
    intro z hz
    have hle := exterior_maximum_principle
      (S := fun z => sigmaDist (X₁ z) (Y₁ z) (X₂ z) (Y₂ z))
      (continuousOn_sigmaDist h₁ h₂ cX₁ cY₁ cX₂ cY₂)
      (fun z hz => hasDerivAt_sigmaDist (h₁.pos z hz).ne' (h₂.pos z hz).ne'
        (h₁.derivXu z hz) (h₁.derivYu z hz) (h₂.derivXu z hz) (h₂.derivYu z hz))
      (fun z hz => hasDerivAt_sigmaDist (h₁.pos z hz).ne' (h₂.pos z hz).ne'
        (h₁.derivXv z hz) (h₁.derivYv z hz) (h₂.derivXv z hz) (h₂.derivYv z hz))
      (fun z hz => div_flux_sigmaDist_nonneg h₁ h₂ hz
        (by have h1 : (1 : ℝ) < z.1 := hz.1
            nlinarith)
        (by have h1 : -1 < z.2 ∧ z.2 < 1 := hz.2
            nlinarith)) hB hinf z hz
    exact (sigmaDist_eq_zero_iff (h₁.pos z hz) (h₂.pos z hz) _ _).1
      (le_antisymm hle (sigmaDist_nonneg (h₁.pos z hz) (h₂.pos z hz) _ _))
  exact ⟨fun z hz => (key z hz).1, fun z hz => (key z hz).2⟩

/-- **Decay at infinity is needed in `exteriorSolution_unique`.** The black holes without rotation
of mass `1` and `11/10` solve the same system on the whole exterior, and the function `S` of the
pair has the constant value `441/24200`, about `0.0182`, up to the axis and the horizon. It is
bounded and not zero, so the two differ everywhere. All other hypotheses of the theorem hold, the
continuity of the four functions included. -/
theorem schwarzschild_pair_decay_needed :
    (∀ M : ℝ, M = 1 ∨ M = 11 / 10 →
      IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2)
        (fun z => kerrX M 0 (M + M * z.1) z.2) (fun z => M * kerrXr M 0 (M + M * z.1) z.2)
        (fun z => kerrXc M 0 (M + M * z.1) z.2)
        (fun z => kerrY M 0 (M + M * z.1) z.2) (fun z => M * kerrYr M 0 (M + M * z.1) z.2)
        (fun z => kerrYc M 0 (M + M * z.1) z.2) kerrExterior ∧
      ContinuousOn (fun z : ℝ × ℝ => kerrX M 0 (M + M * z.1) z.2) kerrExterior ∧
      ContinuousOn (fun z : ℝ × ℝ => kerrY M 0 (M + M * z.1) z.2) kerrExterior) ∧
      ∀ z ∈ kerrExterior,
        sigmaDist (kerrX 1 0 (1 + 1 * z.1) z.2) (kerrY 1 0 (1 + 1 * z.1) z.2)
          (kerrX (11 / 10) 0 (11 / 10 + 11 / 10 * z.1) z.2)
          (kerrY (11 / 10) 0 (11 / 10 + 11 / 10 * z.1) z.2) = 441 / 24200 := by
  constructor
  · rintro M (rfl | rfl) <;>
      exact ⟨kerr_isAxialSolution (by norm_num) (by norm_num) (by norm_num) subset_rfl,
        continuousOn_kerr (by norm_num) (by norm_num)⟩
  · intro z hz
    have h1 : (1 : ℝ) < z.1 := hz.1
    have h2 : -1 < z.2 ∧ z.2 < 1 := hz.2
    have h3 : 1 - z.2 ^ 2 ≠ 0 := by nlinarith
    have h4 : 1 + z.1 ≠ 0 := by linarith
    have e : ∀ M : ℝ, kerrX M 0 (M + M * z.1) z.2 = M ^ 2 * ((1 - z.2 ^ 2) * (1 + z.1) ^ 2) ∧
        kerrY M 0 (M + M * z.1) z.2 = 0 := fun M => by
      constructor <;> simp [kerrX, kerrY]
      ring
    rw [(e 1).1, (e 1).2, (e (11 / 10)).1, (e (11 / 10)).2, sigmaDist]
    have h5 : (1 - z.2 ^ 2) * (1 + z.1) ^ 2 ≠ 0 := mul_ne_zero h3 (pow_ne_zero 2 h4)
    generalize (1 - z.2 ^ 2) * (1 + z.1) ^ 2 = t at h5
    field_simp
    ring

/-- The function `(1 - c²) (1 + x)³ / (x - 1)` and zero solve the axial system on the exterior. It
is the Schwarzschild function `(1 - c²) (1 + x)²` of mass one times `(x + 1)/(x - 1)`. -/
private theorem singular_isAxialSolution :
    IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2)
      (fun z => (1 - z.2 ^ 2) * ((1 + z.1) ^ 3 / (z.1 - 1)))
      (fun z => (1 - z.2 ^ 2) * ((1 + z.1) ^ 2 * (2 * z.1 - 4) / (z.1 - 1) ^ 2))
      (fun z => -(2 * z.2) * ((1 + z.1) ^ 3 / (z.1 - 1)))
      (fun _ => 0) (fun _ => 0) (fun _ => 0) kerrExterior := by
  have hx : ∀ z ∈ kerrExterior, (1 : ℝ) < z.1 := fun z hz => hz.1
  have hc : ∀ z ∈ kerrExterior, 0 < 1 - z.2 ^ 2 := fun z hz => by
    have h1 : -1 < z.2 ∧ z.2 < 1 := hz.2
    nlinarith
  have d3 (x : ℝ) : HasDerivAt (fun s : ℝ => (1 + s) ^ 3) (3 * (1 + x) ^ 2) x :=
    (((hasDerivAt_id x).const_add 1).fun_pow 3).congr_deriv (by simp)
  have d1 (x : ℝ) : HasDerivAt (fun s : ℝ => s - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have dc (t : ℝ) : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z _ => (dc z.2).mul_const _,
    fun z _ => hasDerivAt_const _ _, fun z _ => hasDerivAt_const _ _, fun z hz => ?_, fun z _ => ?_⟩
  · have h1 := hx z hz
    have h2 := hc z hz
    have h3 : 0 < z.1 - 1 := by linarith
    positivity
  · have h3 : z.1 - 1 ≠ 0 := by linarith [hx z hz]
    refine (((d3 z.1).fun_div (d1 z.1) h3).const_mul (1 - z.2 ^ 2)).congr_deriv ?_
    field_simp
    ring
  · have h3 : z.1 - 1 ≠ 0 := by linarith [hx z hz]
    have h4 : (1 + z.1) ≠ 0 := by linarith [hx z hz]
    have h5 := (hc z hz).ne'
    have dl : HasDerivAt (fun s : ℝ => 2 * s - 4) 2 z.1 := by
      simpa using ((hasDerivAt_id z.1).const_mul 2).sub_const 4
    refine ⟨(1 - z.2 ^ 2) * (((3 * (1 + z.1) ^ 2 * (2 * z.1 - 4) + (1 + z.1) ^ 3 * 2) * (z.1 - 1) -
      (1 + z.1) ^ 3 * (2 * z.1 - 4) * 1) / (z.1 - 1) ^ 2),
      (-2 + 6 * z.2 ^ 2) * ((1 + z.1) ^ 3 / (z.1 - 1)), ?_, ?_, ?_⟩
    · refine ((((d3 z.1).fun_mul dl).fun_div (d1 z.1) h3).const_mul
        (1 - z.2 ^ 2)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (hx z hz)] with s hs
      have : s - 1 ≠ 0 := by linarith
      field_simp
      ring
    · have dt : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * -(2 * t)) (-2 + 6 * z.2 ^ 2) z.2 := by
        have h6 : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) z.2 :=
          ((hasDerivAt_id z.2).const_mul 2).fun_neg.congr_deriv (by simp)
        exact ((dc z.2).fun_mul h6).congr_deriv (by ring)
      refine (dt.mul_const ((1 + z.1) ^ 3 / (z.1 - 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      ring
    · field_simp
      ring
  · exact ⟨0, 0, by simpa using hasDerivAt_const z.1 (0 : ℝ),
      by simpa using hasDerivAt_const z.2 (0 : ℝ), by simp⟩

/-- **The bound near the horizon is needed in `exteriorSolution_unique`.** Let `X₁` belong to the
black hole without rotation of mass one and put `X₂ = X₁ (x + 1)/(x - 1)`, with the twist potential
zero for both. Both pairs are continuous solutions of the same system on the whole exterior. The
function `S` of the pair is `2/(x² - 1)`. It tends to zero at infinity and has no bound near the
horizon `x = 1`, and the two differ everywhere. -/
theorem schwarzschild_pair_bound_needed :
    ∃ X₂ Xu₂ Xv₂ : ℝ × ℝ → ℝ,
      (∀ z ∈ kerrExterior, X₂ z = kerrX 1 0 (1 + 1 * z.1) z.2 * ((z.1 + 1) / (z.1 - 1))) ∧
      IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2)
        (fun z => kerrX 1 0 (1 + 1 * z.1) z.2) (fun z => 1 * kerrXr 1 0 (1 + 1 * z.1) z.2)
        (fun z => kerrXc 1 0 (1 + 1 * z.1) z.2)
        (fun z => kerrY 1 0 (1 + 1 * z.1) z.2) (fun z => 1 * kerrYr 1 0 (1 + 1 * z.1) z.2)
        (fun z => kerrYc 1 0 (1 + 1 * z.1) z.2) kerrExterior ∧
      IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2) X₂ Xu₂ Xv₂
        (fun _ => 0) (fun _ => 0) (fun _ => 0) kerrExterior ∧
      ContinuousOn (fun z : ℝ × ℝ => kerrX 1 0 (1 + 1 * z.1) z.2) kerrExterior ∧
      ContinuousOn (fun z : ℝ × ℝ => kerrY 1 0 (1 + 1 * z.1) z.2) kerrExterior ∧
      ContinuousOn X₂ kerrExterior ∧
      (∀ z ∈ kerrExterior,
        sigmaDist (kerrX 1 0 (1 + 1 * z.1) z.2) (kerrY 1 0 (1 + 1 * z.1) z.2) (X₂ z) 0 =
          2 / (z.1 ^ 2 - 1)) ∧
      (∀ ε > 0, ∃ R, ∀ z ∈ kerrExterior, R ≤ z.1 →
        sigmaDist (kerrX 1 0 (1 + 1 * z.1) z.2) (kerrY 1 0 (1 + 1 * z.1) z.2) (X₂ z) 0 ≤ ε) ∧
      (∀ B, ∃ z ∈ kerrExterior,
        B < sigmaDist (kerrX 1 0 (1 + 1 * z.1) z.2) (kerrY 1 0 (1 + 1 * z.1) z.2) (X₂ z) 0) ∧
      ∀ z ∈ kerrExterior, kerrX 1 0 (1 + 1 * z.1) z.2 ≠ X₂ z := by
  have hx : ∀ z ∈ kerrExterior, (1 : ℝ) < z.1 := fun z hz => hz.1
  have hc : ∀ z ∈ kerrExterior, 0 < 1 - z.2 ^ 2 := fun z hz => by
    have h1 : -1 < z.2 ∧ z.2 < 1 := hz.2
    nlinarith
  have e (z : ℝ × ℝ) : kerrX 1 0 (1 + 1 * z.1) z.2 = (1 - z.2 ^ 2) * (1 + z.1) ^ 2 ∧
      kerrY 1 0 (1 + 1 * z.1) z.2 = 0 := by
    constructor <;> simp [kerrX, kerrY]
  have hS : ∀ z ∈ kerrExterior, sigmaDist (kerrX 1 0 (1 + 1 * z.1) z.2)
      (kerrY 1 0 (1 + 1 * z.1) z.2) ((1 - z.2 ^ 2) * ((1 + z.1) ^ 3 / (z.1 - 1))) 0 =
        2 / (z.1 ^ 2 - 1) := by
    intro z hz
    have h1 := hx z hz
    have h2 := (hc z hz).ne'
    have h3 : z.1 - 1 ≠ 0 := by linarith
    have h4 : 1 + z.1 ≠ 0 := by linarith
    have h5 : z.1 ^ 2 - 1 ≠ 0 := by nlinarith
    rw [(e z).1, (e z).2, sigmaDist]
    field_simp
    ring
  refine ⟨_, _, _, fun z hz => ?_, kerr_isAxialSolution (by norm_num) (by norm_num) (by norm_num)
    subset_rfl, singular_isAxialSolution, (continuousOn_kerr one_pos one_pos).1,
    (continuousOn_kerr one_pos one_pos).2, ?_, hS, fun ε hε => ⟨1 + 2 / ε, fun z hz hR => ?_⟩,
    fun B => ?_, fun z hz h => ?_⟩
  · rw [(e z).1]
    ring
  · have c₁ : Continuous fun z : ℝ × ℝ => 1 - z.2 ^ 2 := by fun_prop
    have c₂ : Continuous fun z : ℝ × ℝ => (1 + z.1) ^ 3 := by fun_prop
    have c₃ : Continuous fun z : ℝ × ℝ => z.1 - 1 := by fun_prop
    exact c₁.continuousOn.mul (c₂.continuousOn.div c₃.continuousOn fun z hz => by
      linarith [hx z hz])
  · have h1 := hx z hz
    rw [hS z hz, div_le_iff₀ (by nlinarith)]
    have h2 : 2 ≤ ε * (z.1 - 1) := by
      have h3 : 2 / ε ≤ z.1 - 1 := by linarith
      rwa [div_le_iff₀' hε] at h3
    nlinarith [mul_pos hε (sub_pos.2 h1)]
  · have hB : (0 : ℝ) < 1 / (|B| + 1) := by positivity
    have hB1 : 1 / (|B| + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [abs_nonneg B])
    have hmem : ((1 + 1 / (2 * (|B| + 1)), 0) : ℝ × ℝ) ∈ kerrExterior := by
      refine ⟨?_, by norm_num, by norm_num⟩
      change (1 : ℝ) < 1 + 1 / (2 * (|B| + 1))
      have : (0 : ℝ) < 1 / (2 * (|B| + 1)) := by positivity
      linarith
    refine ⟨_, hmem, ?_⟩
    rw [hS _ hmem]
    have h0 := abs_nonneg B
    have hh : (1 + 1 / (2 * (|B| + 1))) ^ 2 - 1 = (4 * (|B| + 1) + 1) / (4 * (|B| + 1) ^ 2) := by
      field_simp
      ring
    rw [hh, div_div_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith [le_abs_self B, mul_nonneg h0 h0]
  · have h1 := hx z hz
    have h2 := hS z hz
    rw [← h, (e z).2, sigmaDist, sub_self, sub_self] at h2
    have h3 : 0 < 2 / (z.1 ^ 2 - 1) := div_pos two_pos (by nlinarith)
    rw [← h2] at h3
    simp at h3

/-! ## The same equations with one weight -/

private lemma mem_exterior_of_strip {w : ℝ × ℝ} (hw : w ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 Real.pi) :
    (Real.cosh w.1, Real.cos w.2) ∈ kerrExterior := by
  have hm : 0 < w.1 := hw.1
  have hθ : 0 < w.2 ∧ w.2 < Real.pi := hw.2
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsq := Real.sin_sq_add_cos_sq w.2
  have h1 : Real.cos w.2 ^ 2 < 1 := by nlinarith
  exact ⟨Real.one_lt_cosh.2 hm.ne', (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h1))⟩

private lemma chain_cosh {f : ℝ → ℝ} {f' m : ℝ} (h : HasDerivAt f f' (Real.cosh m)) :
    HasDerivAt (fun s => f (Real.cosh s)) (Real.sinh m * f') m :=
  (h.comp m (Real.hasDerivAt_cosh m)).congr_deriv (mul_comm _ _)

private lemma chain_cos {f : ℝ → ℝ} {f' θ : ℝ} (h : HasDerivAt f f' (Real.cos θ)) :
    HasDerivAt (fun t => f (Real.cos t)) (-Real.sin θ * f') θ :=
  (h.comp θ (Real.hasDerivAt_cos θ)).congr_deriv (mul_comm _ _)

private lemma flux_cosh {f : ℝ → ℝ} {A m k : ℝ}
    (h : HasDerivAt (fun s => (s ^ 2 - 1) * f s) A (Real.cosh m)) :
    HasDerivAt (fun s => Real.sinh s * k * (Real.sinh s * f (Real.cosh s)))
      (Real.sinh m * k * A) m := by
  refine (((chain_cosh h).const_mul k).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← Real.sinh_sq]
  ring

private lemma flux_cos {f : ℝ → ℝ} {B θ k : ℝ}
    (h : HasDerivAt (fun t => (1 - t ^ 2) * f t) B (Real.cos θ)) :
    HasDerivAt (fun t => k * Real.sin t * (-Real.sin t * f (Real.cos t)))
      (k * Real.sin θ * B) θ := by
  refine (((chain_cos h).const_mul (-k)).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← Real.sin_sq]
  ring

/-- **The one-weight form.** With `x = cosh μ` and `c = cos θ` a solution on the exterior becomes a
solution of `div(ρ ∇X) = ρ (|∇X|² - |∇Y|²)/X`, `div(ρ ∇Y) = 2 ρ ∇X · ∇Y/X` in the flat coordinates
`(μ, θ)` with `ρ = sinh μ sin θ`. By `kerr_isAxialSolution` it applies to the Kerr pair. -/
theorem IsAxialSolution.isotropic {X Xu Xv Y Yu Yv : ℝ × ℝ → ℝ}
    (h : IsAxialSolution (fun z => z.1 ^ 2 - 1) (fun z => 1 - z.2 ^ 2) X Xu Xv Y Yu Yv
      kerrExterior) :
    IsAxialSolution (fun w => Real.sinh w.1 * Real.sin w.2)
      (fun w => Real.sinh w.1 * Real.sin w.2)
      (fun w => X (Real.cosh w.1, Real.cos w.2))
      (fun w => Real.sinh w.1 * Xu (Real.cosh w.1, Real.cos w.2))
      (fun w => -Real.sin w.2 * Xv (Real.cosh w.1, Real.cos w.2))
      (fun w => Y (Real.cosh w.1, Real.cos w.2))
      (fun w => Real.sinh w.1 * Yu (Real.cosh w.1, Real.cos w.2))
      (fun w => -Real.sin w.2 * Yv (Real.cosh w.1, Real.cos w.2))
      (Ioi 0 ×ˢ Ioo 0 Real.pi) := by
  have hm := fun w hw => mem_exterior_of_strip (w := w) hw
  refine ⟨fun w hw => h.pos _ (hm w hw),
    fun w hw => chain_cosh (f := fun s => X (s, Real.cos w.2)) (h.derivXu _ (hm w hw)),
    fun w hw => chain_cos (f := fun t => X (Real.cosh w.1, t)) (h.derivXv _ (hm w hw)),
    fun w hw => chain_cosh (f := fun s => Y (s, Real.cos w.2)) (h.derivYu _ (hm w hw)),
    fun w hw => chain_cos (f := fun t => Y (Real.cosh w.1, t)) (h.derivYv _ (hm w hw)),
    fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨A, B, hA, hB, hAB⟩ := h.eqX _ (hm w hw)
    refine ⟨_, _, flux_cosh (f := fun s => Xu (s, Real.cos w.2)) (k := Real.sin w.2) hA,
      flux_cos (f := fun t => Xv (Real.cosh w.1, t)) (k := Real.sinh w.1) hB, ?_⟩
    rw [← mul_add, hAB]
    have e1 : Real.cosh w.1 ^ 2 - 1 = Real.sinh w.1 ^ 2 := (Real.sinh_sq _).symm
    have e2 : 1 - Real.cos w.2 ^ 2 = Real.sin w.2 ^ 2 := (Real.sin_sq _).symm
    dsimp only
    rw [e1, e2]
    ring
  · obtain ⟨A, B, hA, hB, hAB⟩ := h.eqY _ (hm w hw)
    refine ⟨_, _, flux_cosh (f := fun s => Yu (s, Real.cos w.2)) (k := Real.sin w.2) hA,
      flux_cos (f := fun t => Yv (Real.cosh w.1, t)) (k := Real.sinh w.1) hB, ?_⟩
    rw [← mul_add, hAB]
    have e1 : Real.cosh w.1 ^ 2 - 1 = Real.sinh w.1 ^ 2 := (Real.sinh_sq _).symm
    have e2 : 1 - Real.cos w.2 ^ 2 = Real.sin w.2 ^ 2 := (Real.sin_sq _).symm
    dsimp only
    rw [e1, e2]
    ring

end

end SKEFTHawking.MazurRobinson
