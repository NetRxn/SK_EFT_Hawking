import Mathlib

/-!
# The Hawking temperature of a field with damping proportional to `k²`

A massless field in one dimension moves in a stationary flow `v < 0` with a horizon at `x = 0`. It is damped at
the rate `γ k²` by an environment that falls freely with the flow (Robertson and Parentani, Phys. Rev. D 92,
044043). Units: speed of sound and surface gravity equal to 1, temperatures in units of the Hawking temperature.

At zero frequency the operator of the right-moving wave is `φ ↦ (w φ)' - γ φ''` with `w = v + 1`. The amplitude
that leaves to the right is the integral of the noise against a solution of the adjoint equation
`w q' + γ q'' = 0`. This module proves:

* `adjoint_solution`: `q' = exp (-W/γ)` with `W' = w` solves it. This is the weight of the noise.
* `gaussian_noise_integral`: for `w = x` and a uniform clock the integral for the temperature is 1, whatever the
  damping.
* `shiftCoefficient_step`, `shiftCoefficient_step_neg_iff`: the sign of the first-order shift for a flow with
  the profile `D tanh (x/D)`.
* `shiftCoefficient_linear_pos_iff`: without a third derivative, a cold environment raises the temperature exactly
  for `w₂` between the two roots.

**What is an input.** Two things are not proved here.

1. The temperature is `T_eff/T_H = 2γ ∫₀^∞ Ω coth (πΩ/t) |f̂ Ω|² dΩ / (∫ weight dx)²`, with
   `f τ = |v|^(1/2) weight (x τ)` along a flow line `dx/dτ = v` and its Fourier transform
   `f̂ Ω = ∫ f τ exp (-iΩτ) dτ`.
2. `shiftCoefficient` is the coefficient of `γ` in the expansion of this integral.

With a uniform clock (`v = -1` along the flow line) and `w = x`, `|f̂|² = (∫ weight dx)² exp (-γ Ω²)`. For `t → 0` the
integral is then the one of `gaussian_noise_integral`, and the temperature is `T_H`. The term `1/12` of `shiftCoefficient` comes from the change of `v` along the flow line.
-/

namespace SKEFTHawking.DampedHorizonTemperature

open Real MeasureTheory Set

/-- The noise weight `exp (-W/γ)`, where `W` is a primitive of `v + 1`. -/
noncomputable def weight (γ : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ := exp (-(W x) / γ)

/-- A function with derivative `weight γ W` solves the adjoint equation `w q' + γ q'' = 0`. -/
theorem adjoint_solution {γ : ℝ} (hγ : γ ≠ 0) {W w q : ℝ → ℝ} (hW : ∀ x, HasDerivAt W (w x) x)
    (hq : ∀ x, HasDerivAt q (weight γ W x) x) (x : ℝ) :
    w x * deriv q x + γ * deriv (deriv q) x = 0 := by
  have h1 : deriv q = weight γ W := funext fun y => (hq y).deriv
  have h2 : HasDerivAt (weight γ W) (weight γ W x * (-(w x) / γ)) x := by
    exact ((hW x).neg.div_const γ).exp
  rw [h1, h2.deriv]
  field_simp
  ring

/-- For the linear profile and a uniform clock the noise spectrum `Ω` is averaged with `exp (-γ Ω²)`, and the
result does not depend on the damping. -/
theorem gaussian_noise_integral {γ : ℝ} (hγ : 0 < γ) :
    2 * γ * ∫ Ω in Ioi (0 : ℝ), Ω * exp (-γ * Ω ^ 2) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := (γ : ℂ)) (by simpa using hγ)
  have h' : ((∫ Ω in Ioi (0 : ℝ), Ω * exp (-γ * Ω ^ 2) : ℝ) : ℂ) = (2 * (γ : ℂ))⁻¹ := by
    rw [← h, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Ω => ?_)
    push_cast
    ring_nf
  have h'' : (∫ Ω in Ioi (0 : ℝ), Ω * exp (-γ * Ω ^ 2)) = (2 * γ)⁻¹ := by exact_mod_cast h'
  rw [h'']
  field_simp

/-- Coefficient of `γ` in `T_eff/T_H - 1`. `w₂` and `w₃` are the second and third derivative of `v + 1` at the
horizon and `t` is the temperature of the environment. The expansion that gives it is an input, see the header. -/
noncomputable def shiftCoefficient (w₂ w₃ t : ℝ) : ℝ :=
  1 / 12 - w₂ / 3 - w₂ ^ 2 / 2 + w₃ / 3 + t ^ 2 / 6

/-- A warmer environment gives a larger first-order coefficient. -/
theorem shiftCoefficient_strictMonoOn (w₂ w₃ : ℝ) : StrictMonoOn (shiftCoefficient w₂ w₃) (Ici 0) := by
  intro a ha b _ hab
  have : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
  unfold shiftCoefficient
  linarith

/-- The profile `D tanh (x/D)`. -/
noncomputable def step (D x : ℝ) : ℝ := D * tanh (x / D)

theorem hasDerivAt_step {D : ℝ} (hD : D ≠ 0) (x : ℝ) : HasDerivAt (step D) (1 - (step D x / D) ^ 2) x := by
  have hc : cosh (x / D) ≠ 0 := (cosh_pos _).ne'
  have hx : HasDerivAt (fun y : ℝ => y / D) (1 / D) x := (hasDerivAt_id x).div_const D
  have hs : HasDerivAt (sinh ∘ fun y : ℝ => y / D) (cosh (x / D) * (1 / D)) x := (hasDerivAt_sinh (x / D)).comp x hx
  have hh : HasDerivAt (cosh ∘ fun y : ℝ => y / D) (sinh (x / D) * (1 / D)) x := (hasDerivAt_cosh (x / D)).comp x hx
  have h := (hs.fun_div hh hc).const_mul D
  have e : step D = fun y => D * ((sinh ∘ fun y => y / D) y / (cosh ∘ fun y => y / D) y) := by
    funext y
    simp [step, tanh_eq_sinh_div_cosh]
  rw [e]
  refine h.congr_deriv ?_
  simp only [Function.comp]
  field_simp

theorem deriv_step {D : ℝ} (hD : D ≠ 0) : deriv (step D) = fun x => 1 - (step D x / D) ^ 2 :=
  funext fun x => (hasDerivAt_step hD x).deriv

theorem deriv2_step {D : ℝ} (hD : D ≠ 0) :
    deriv (deriv (step D)) = fun x => -(2 / D ^ 2) * (step D x * (1 - (step D x / D) ^ 2)) := by
  rw [deriv_step hD]
  funext x
  have h := (((hasDerivAt_step hD x).div_const D).pow 2).const_sub 1
  refine h.deriv.trans ?_
  push_cast
  field_simp

/-- The step has slope 1 at the horizon, no second derivative, and the third derivative `-2/D²`. -/
theorem step_derivatives {D : ℝ} (hD : D ≠ 0) :
    step D 0 = 0 ∧ deriv (step D) 0 = 1 ∧ deriv (deriv (step D)) 0 = 0 ∧
      deriv (deriv (deriv (step D))) 0 = -2 / D ^ 2 := by
  have h0 : step D 0 = 0 := by simp [step]
  refine ⟨h0, by simp [deriv_step hD, h0], by simp [deriv2_step hD, h0], ?_⟩
  rw [deriv2_step hD]
  have hs := hasDerivAt_step hD 0
  have h := (hs.mul (((hs.div_const D).pow 2).const_sub 1)).const_mul (-(2 / D ^ 2))
  refine h.deriv.trans ?_
  simp [h0]
  ring

/-- The coefficient for the step, with the derivatives of `step_derivatives`. -/
theorem shiftCoefficient_step {D : ℝ} (hD : D ≠ 0) (t : ℝ) :
    shiftCoefficient (deriv (deriv (step D)) 0) (deriv (deriv (deriv (step D))) 0) t =
      1 / 12 - 2 / (3 * D ^ 2) + t ^ 2 / 6 := by
  obtain ⟨-, -, h2, h3⟩ := step_derivatives hD
  rw [h2, h3, shiftCoefficient]
  field_simp
  ring

/-- For the step, damping lowers the temperature exactly when `t² < 4/D² - 1/2`. -/
theorem shiftCoefficient_step_neg_iff {D : ℝ} (hD : D ≠ 0) (t : ℝ) :
    shiftCoefficient (deriv (deriv (step D)) 0) (deriv (deriv (deriv (step D))) 0) t < 0 ↔
      t ^ 2 < 4 / D ^ 2 - 1 / 2 := by
  rw [shiftCoefficient_step hD]
  have : 2 / (3 * D ^ 2) = 4 / D ^ 2 / 6 := by field_simp; norm_num
  rw [this]
  constructor <;> intro h <;> linarith

/-- An environment at zero temperature lowers the temperature for every step of height below 1. The flow then keeps its
direction. -/
theorem shiftCoefficient_step_cold_neg {D : ℝ} (hD : 0 < D) (h1 : D < 1) :
    shiftCoefficient (deriv (deriv (step D)) 0) (deriv (deriv (deriv (step D))) 0) 0 < 0 := by
  rw [shiftCoefficient_step_neg_iff hD.ne']
  have : 4 < 4 / D ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  norm_num
  linarith

/-- The sign is not a property of the damping. Without a third derivative and at zero temperature of the
environment, the temperature rises exactly for `6 w₂² + 4 w₂ < 1`. -/
theorem shiftCoefficient_linear_pos_iff (w₂ : ℝ) :
    0 < shiftCoefficient w₂ 0 0 ↔ 6 * w₂ ^ 2 + 4 * w₂ < 1 := by
  unfold shiftCoefficient
  constructor <;> intro h <;> linarith

end SKEFTHawking.DampedHorizonTemperature
