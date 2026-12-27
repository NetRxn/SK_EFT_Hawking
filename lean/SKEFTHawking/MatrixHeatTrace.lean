import Mathlib

/-!
# Second-order heat trace of a one-dimensional operator with a matrix potential

For `−∂_τ² + V + φ(τ)` on the line, with `V` a constant multiple of the identity and `φ` a
matrix-valued perturbation of frequency `ω`, the second-order (Duhamel) term of the heat trace
at proper time `s`, per unit length and per unit mean square of the perturbation, is
`(s²/2) e^(−sV)` times

`duhamelTrace s ω = ∫₀¹ du ∫ dk/(2π) e^(−s ((1−u) k² + u (k+ω)²))`.

This module evaluates that function and its expansion to second order in `ω`:

- `duhamelTrace_eq`: it equals `(4πs)^(−1/2) · formFactor (s ω²)`, with
  `formFactor x = ∫₀¹ e^(−x u (1−u)) du`;
- `formFactor_bounds`: `1 − x/6 ≤ formFactor x ≤ 1 − x/6 + x²/60` for `x ≥ 0`;
- `secondOrderResponse_tendsto`: a perturbation with first-order amplitude `b/ω` in the
  potential and amplitude `W` in the matrix part has, after its static response is removed, the
  limit `−(s³/12) b² tr 1 + (s²/2) tr W²` as `ω → 0`. These are the zero- and two-derivative
  terms of the traced heat kernel of a matrix potential, Salcedo, arXiv:hep-th/0409140,
  Eqs. (2.21) and (2.23)–(2.27), in the case where the leading potential is a multiple of the
  identity.

## Scope

That the second-order term of the operator trace is this double integral is the Duhamel
formula, which is an input: no operator semigroup or trace class statement appears here.

`secondOrderResponse` contains no cross term between the potential part and the matrix part. In the
same units that term is `s² (b/ω) formFactor (s ω²) tr W` times the mean product of the two
oscillations, divided by their common mean square. It vanishes when `tr W = 0` or when the two
parts are a quarter period out of phase, and the definition describes the trace in those cases.
-/

namespace SKEFTHawking.MatrixHeatTrace

open MeasureTheory Set Real Filter Topology

/-- `∫₀¹ e^(−x u (1−u)) du`. -/
noncomputable def formFactor (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, exp (-(x * (u * (1 - u))))

/-- Second-order heat-trace function of a perturbation of frequency `ω`: the average over the
Duhamel parameter `u` of the momentum integral of the two free propagators. -/
noncomputable def duhamelTrace (s ω : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (2 * π)⁻¹ * ∫ k : ℝ, exp (-(s * ((1 - u) * k ^ 2 + u * (k + ω) ^ 2)))

/-- The momentum integral at fixed `u`, by completing the square. -/
theorem momentum_integral {s : ℝ} (hs : 0 < s) (ω u : ℝ) :
    (2 * π)⁻¹ * ∫ k : ℝ, exp (-(s * ((1 - u) * k ^ 2 + u * (k + ω) ^ 2)))
      = (√(4 * π * s))⁻¹ * exp (-(s * ω ^ 2 * (u * (1 - u)))) := by
  have h : ∀ k : ℝ, exp (-(s * ((1 - u) * k ^ 2 + u * (k + ω) ^ 2)))
      = exp (-s * (k + u * ω) ^ 2) * exp (-(s * ω ^ 2 * (u * (1 - u)))) := by
    intro k
    rw [← exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [integral_mul_const, integral_add_right_eq_self (fun k : ℝ => exp (-s * k ^ 2)),
    integral_gaussian]
  have hπ := pi_pos
  have e : √(π / s) = 2 * π * (√(4 * π * s))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← sqrt_mul (by positivity),
      show π / s * (4 * π * s) = (2 * π) ^ 2 by field_simp; ring, sqrt_sq (by positivity)]
  rw [e]
  field_simp

/-- **The Duhamel function in closed form.** -/
theorem duhamelTrace_eq {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    duhamelTrace s ω = (√(4 * π * s))⁻¹ * formFactor (s * ω ^ 2) := by
  unfold duhamelTrace formFactor
  simp_rw [momentum_integral hs]
  rw [intervalIntegral.integral_const_mul]

theorem formFactor_zero : formFactor 0 = 1 := by simp [formFactor]

private theorem exp_neg_le_quadratic {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg hy
  have hp : 0 < 1 + y + y ^ 2 / 2 := by positivity
  rw [exp_neg]
  refine (inv_anti₀ hp h).trans ?_
  rw [inv_le_iff_one_le_mul₀ hp]
  nlinarith [pow_nonneg hy 4]

/-- **Expansion of the form factor** with an explicit remainder. -/
theorem formFactor_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x / 6 ≤ formFactor x ∧ formFactor x ≤ 1 - x / 6 + x ^ 2 / 60 := by
  have hc : Continuous fun u : ℝ => exp (-(x * (u * (1 - u)))) := by fun_prop
  have e1 : ∫ u in (0 : ℝ)..1, (1 - x * (u * (1 - u))) = 1 - x / 6 := by
    have : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u - x * (u ^ 2 / 2 - u ^ 3 / 3))
        (1 - x * (u * (1 - u))) u := by
      intro u _
      have h := (hasDerivAt_id u).sub
        ((((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 3 u).div_const 3)).const_mul x)
      exact h.congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have e2 : ∫ u in (0 : ℝ)..1, (1 - x * (u * (1 - u)) + (x * (u * (1 - u))) ^ 2 / 2)
      = 1 - x / 6 + x ^ 2 / 60 := by
    have : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun u : ℝ => u - x * (u ^ 2 / 2 - u ^ 3 / 3)
          + x ^ 2 / 2 * (u ^ 3 / 3 - u ^ 4 / 2 + u ^ 5 / 5))
        (1 - x * (u * (1 - u)) + (x * (u * (1 - u))) ^ 2 / 2) u := by
      intro u _
      have h := ((hasDerivAt_id u).sub
        ((((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 3 u).div_const 3)).const_mul x)).add
        ((((hasDerivAt_pow 3 u).div_const 3).sub ((hasDerivAt_pow 4 u).div_const 2)).add
          ((hasDerivAt_pow 5 u).div_const 5) |>.const_mul (x ^ 2 / 2))
      exact h.congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have hy : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ x * (u * (1 - u)) := fun u hu =>
    mul_nonneg hx (mul_nonneg hu.1 (by linarith [hu.2]))
  constructor
  · rw [← e1]
    refine intervalIntegral.integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
      (hc.intervalIntegrable _ _) fun u _ => one_sub_le_exp_neg _
  · rw [← e2]
    exact intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop) fun u hu => exp_neg_le_quadratic (hy u hu)

/-- Second-order response, in units of `(4πs)^(−1/2) e^(−sV)` and of the mean square of the
oscillation, of a perturbation whose potential part has amplitude `b/ω` times the `n × n`
identity and whose matrix part has amplitude `W`, with the static response of the potential
part removed. The static part is the one a constant change of the potential would give, and
`formFactor (s ω²)` is the frequency dependence of the trace by `duhamelTrace_eq`. The cross term
of the two parts, proportional to `tr W`, is not included: the definition is for `tr W = 0`, or
for parts a quarter period out of phase. -/
noncomputable def secondOrderResponse {n : ℕ} (s b : ℝ) (W : Matrix (Fin n) (Fin n) ℂ)
    (ω : ℝ) : ℂ :=
  ((s ^ 2 / 2 * (b / ω) ^ 2 * (formFactor (s * ω ^ 2) - formFactor 0) : ℝ) : ℂ)
      * (1 : Matrix (Fin n) (Fin n) ℂ).trace
    + ((s ^ 2 / 2 * formFactor (s * ω ^ 2) : ℝ) : ℂ) * (W * W).trace

/-- **Two-derivative term of the matrix heat trace.** -/
theorem secondOrderResponse_tendsto {n : ℕ} {s : ℝ} (hs : 0 < s) (b : ℝ)
    (W : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (secondOrderResponse s b W) (𝓝[≠] 0)
      (𝓝 (((-(s ^ 3 / 12) * b ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ).trace
        + ((s ^ 2 / 2 : ℝ) : ℂ) * (W * W).trace)) := by
  have hsq : Tendsto (fun ω : ℝ => ω ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun ω : ℝ => ω ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) := (continuous_pow 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hF : Tendsto (fun ω : ℝ => formFactor (s * ω ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun ω : ℝ => 1 - s * ω ^ 2 / 6)
      (h := fun ω : ℝ => 1 - s * ω ^ 2 / 6 + (s * ω ^ 2) ^ 2 / 60) ?_ ?_
      (fun ω => (formFactor_bounds (by positivity)).1)
      (fun ω => (formFactor_bounds (by positivity)).2)
    · simpa using tendsto_const_nhds.sub ((hsq.const_mul s).div_const 6)
    · simpa using (tendsto_const_nhds.sub ((hsq.const_mul s).div_const 6)).add
        (((hsq.const_mul s).pow 2).div_const 60)
  have hV : Tendsto (fun ω : ℝ => s ^ 2 / 2 * (b / ω) ^ 2 * (formFactor (s * ω ^ 2)
      - formFactor 0)) (𝓝[≠] 0) (𝓝 (-(s ^ 3 / 12) * b ^ 2)) := by
    have key : ∀ ω : ℝ, ω ≠ 0 →
        -(s ^ 3 / 12) * b ^ 2 ≤ s ^ 2 / 2 * (b / ω) ^ 2 * (formFactor (s * ω ^ 2) - formFactor 0)
        ∧ s ^ 2 / 2 * (b / ω) ^ 2 * (formFactor (s * ω ^ 2) - formFactor 0)
          ≤ -(s ^ 3 / 12) * b ^ 2 + s ^ 4 * b ^ 2 / 120 * ω ^ 2 := by
      intro ω hω
      have hb := formFactor_bounds (x := s * ω ^ 2) (by positivity)
      have hc : 0 ≤ s ^ 2 / 2 * (b / ω) ^ 2 := by positivity
      rw [formFactor_zero]
      constructor
      · calc -(s ^ 3 / 12) * b ^ 2 = s ^ 2 / 2 * (b / ω) ^ 2 * (-(s * ω ^ 2 / 6)) := by
              field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hb.1]) hc
      · calc _ ≤ s ^ 2 / 2 * (b / ω) ^ 2 * (-(s * ω ^ 2 / 6) + (s * ω ^ 2) ^ 2 / 60) :=
              mul_le_mul_of_nonneg_left (by linarith [hb.2]) hc
          _ = _ := by field_simp; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun ω : ℝ => -(s ^ 3 / 12) * b ^ 2 + s ^ 4 * b ^ 2 / 120 * ω ^ 2) ?_ ?_ ?_
    · have h := (tendsto_const_nhds (x := -(s ^ 3 / 12) * b ^ 2)).add
        (hsq.const_mul (s ^ 4 * b ^ 2 / 120))
      rwa [mul_zero, add_zero] at h
    · filter_upwards [self_mem_nhdsWithin] with ω hω using (key ω hω).1
    · filter_upwards [self_mem_nhdsWithin] with ω hω using (key ω hω).2
  have hW := (hF.const_mul (s ^ 2 / 2))
  rw [mul_one] at hW
  exact (((Complex.continuous_ofReal.tendsto _).comp hV).mul_const _).add
    (((Complex.continuous_ofReal.tendsto _).comp hW).mul_const _)

end SKEFTHawking.MatrixHeatTrace
