import Mathlib

/-!
# `f(R)` dark energy fitted to distances against tests of gravity

Four forms of `f(R) = R - 2Λ g(R/(bΛ))` have been fitted to distance data. Each tends to
`R - 2Λ` for `b → 0`. The mean curvature today is `R₀`, and the deviation is `|f'(R₀) - 1|`.

**Condition for screening.** The deviation is the amount by which the scalar field has to change
to reach zero inside a body. By equation (3.18) of arXiv:1709.09071 an overdense body of
potential `Φ` changes the field by at most `2Φ/3` when `f'' > 0`, because the curvature inside
is then at least the mean curvature. A body can suppress the extra force only if this suffices.
`Φ` includes the potential of the surroundings. The same reference gives potentials of about
`1e-6` for galaxies and up to `1e-4` for clusters.

| form | `g(x)` | fitted `b` | source |
|---|---|---|---|
| Hu-Sawicki | `1 - 1/(1 + x)` | 0.206 (Pantheon+), 0.291 (DESY5) | arXiv:2510.23105 |
| Hu-Sawicki | `1 - 1/(1 + x)` | 0.000066 (Pantheon+ and SH0ES) | arXiv:2504.05432 |
| Starobinsky | `1 - 1/(1 + x²)` | 0.700 (Pantheon+), 0.900 (DESY5) | arXiv:2510.23105 |
| Starobinsky | `1 - 1/(1 + x²)` | 0.827 (Pantheon+ and SH0ES) | arXiv:2504.05432 |
| exponential | `1 - exp(-x)` | 1.020 (Pantheon+ and SH0ES) | arXiv:2504.05432 |
| hyperbolic tangent | `tanh x` | 1.750 (Pantheon+ and SH0ES) | arXiv:2504.05432 |

## Results

- `hasDerivAt_huSawicki` and its three companions compute `f'(R)`.
- `fitted_deviations`: for every fit in the table except the second, the deviation exceeds
  `0.007` at any curvature `R₀/Λ` between `3.5` and `5.5`. Flat LambdaCDM has
  `R₀/Λ = 4 + Ω_m/Ω_Λ`, about `4.4`.
- `not_canScreen`: for those fits no body with a potential of at most `0.01` can suppress the
  extra force today. This includes the Galaxy, so limits that assume a screened Galaxy, such as
  the solar-system limit of arXiv:1709.09071, section 4.6.1, do not apply to them.
- `huSawicki_canScreen`: the second fit meets this necessary condition for `Φ ≥ 2e-5`, which
  includes the larger clusters.
- `huSawicki_b_lt`: the limit `2.5e-6` from strong lensing by galaxies (arXiv:1709.09071,
  section 4.6.2, Hu-Sawicki with exponent 1 only) requires `b < 3e-5`, for `b ≤ 1` and a matter
  fraction between `0.25` and `0.35`.

That chameleon theories with a screened Galaxy cannot drive the acceleration is known in
general (arXiv:1208.4612), and Hu and Sawicki give the condition for the Galaxy in
arXiv:0705.1158. This file evaluates the condition at the values of `b` fitted to DESI data. The
statements hold today. At earlier times the curvature is larger and the deviation smaller.
-/

namespace SKEFTHawking.FRScreening

open Real

/-- Hu-Sawicki form with exponent 1. -/
noncomputable def huSawicki (Λ b R : ℝ) : ℝ := R - 2 * Λ * (1 - 1 / (1 + R / (b * Λ)))

/-- Starobinsky form with exponent 1. -/
noncomputable def starobinsky (Λ b R : ℝ) : ℝ := R - 2 * Λ * (1 - 1 / (1 + (R / (b * Λ)) ^ 2))

/-- Exponential form. -/
noncomputable def exponential (Λ b R : ℝ) : ℝ := R - 2 * Λ * (1 - exp (-(R / (b * Λ))))

/-- Hyperbolic tangent form. -/
noncomputable def hyperbolicTangent (Λ b R : ℝ) : ℝ :=
  R - 2 * Λ * (sinh (R / (b * Λ)) / cosh (R / (b * Λ)))

/-- Deviation of the Hu-Sawicki form at `r = R/Λ`. -/
noncomputable def devHuSawicki (b r : ℝ) : ℝ := 2 * b / (b + r) ^ 2

/-- Deviation of the Starobinsky form at `r = R/Λ`. -/
noncomputable def devStarobinsky (b r : ℝ) : ℝ := 4 * b ^ 2 * r / (b ^ 2 + r ^ 2) ^ 2

/-- Deviation of the exponential form at `r = R/Λ`. -/
noncomputable def devExponential (b r : ℝ) : ℝ := 2 / b * exp (-(r / b))

/-- Deviation of the hyperbolic tangent form at `r = R/Λ`. -/
noncomputable def devTanh (b r : ℝ) : ℝ := 2 / b / cosh (r / b) ^ 2

section Derivatives

variable {Λ b R : ℝ}

private theorem hasDerivAt_arg (Λ b R : ℝ) :
    HasDerivAt (fun R => R / (b * Λ)) (1 / (b * Λ)) R := (hasDerivAt_id R).div_const _

/-- Derivative of the Hu-Sawicki form. -/
theorem hasDerivAt_huSawicki (hΛ : 0 < Λ) (hb : 0 < b) (hR : 0 < R) :
    HasDerivAt (huSawicki Λ b) (1 - devHuSawicki b (R / Λ)) R := by
  have h0 : (1 : ℝ) + R / (b * Λ) ≠ 0 := by positivity
  have h := (hasDerivAt_id' R).sub
    (((((hasDerivAt_arg Λ b R).const_add 1).inv h0).const_sub 1).const_mul (2 * Λ))
  have h1 : b + R / Λ ≠ 0 := by positivity
  have h2 : b * Λ + R ≠ 0 := by positivity
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · unfold devHuSawicki
    field_simp
  · simp [huSawicki]

/-- Derivative of the Starobinsky form. -/
theorem hasDerivAt_starobinsky (hΛ : 0 < Λ) (hb : 0 < b) (hR : 0 < R) :
    HasDerivAt (starobinsky Λ b) (1 - devStarobinsky b (R / Λ)) R := by
  have h0 : (1 : ℝ) + (R / (b * Λ)) ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_id' R).sub
    ((((((hasDerivAt_arg Λ b R).pow 2).const_add 1).inv h0).const_sub 1).const_mul (2 * Λ))
  have h1 : b ^ 2 + (R / Λ) ^ 2 ≠ 0 := by positivity
  have h2 : (b * Λ) ^ 2 + R ^ 2 ≠ 0 := by positivity
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · unfold devStarobinsky
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  · simp [starobinsky]

/-- Derivative of the exponential form. -/
theorem hasDerivAt_exponential (hΛ : 0 < Λ) (hb : 0 < b) :
    HasDerivAt (exponential Λ b) (1 - devExponential b (R / Λ)) R := by
  have h := (hasDerivAt_id' R).sub
    ((((hasDerivAt_arg Λ b R).neg.exp).const_sub 1).const_mul (2 * Λ))
  refine h.congr_deriv ?_
  unfold devExponential
  rw [show R / Λ / b = R / (b * Λ) by field_simp]
  simp only [Pi.neg_apply]
  generalize exp (-(R / (b * Λ))) = e
  field_simp

/-- Derivative of the hyperbolic tangent form. -/
theorem hasDerivAt_hyperbolicTangent (hΛ : 0 < Λ) (hb : 0 < b) :
    HasDerivAt (hyperbolicTangent Λ b) (1 - devTanh b (R / Λ)) R := by
  have hc := (cosh_pos (R / (b * Λ))).ne'
  have ha := hasDerivAt_arg Λ b R
  have h := (hasDerivAt_id' R).sub ((ha.sinh.div ha.cosh hc).const_mul (2 * Λ))
  refine h.congr_deriv ?_
  unfold devTanh
  rw [show R / Λ / b = R / (b * Λ) by field_simp]
  have hs := cosh_sq (R / (b * Λ))
  generalize cosh (R / (b * Λ)) = c at hc hs ⊢
  generalize sinh (R / (b * Λ)) = t at hs ⊢
  field_simp
  linear_combination (-2) * hs

end Derivatives

private theorem exp_lt_280 : exp 5.4 < 280 := by
  have h : exp 5.4 ^ 5 < 280 ^ 5 := by
    rw [← exp_nat_mul, show ((5 : ℕ) : ℝ) * 5.4 = (27 : ℕ) * 1 by norm_num, exp_nat_mul]
    calc exp 1 ^ 27 < 2.7182818286 ^ 27 := by gcongr; exact exp_one_lt_d9
      _ < _ := by norm_num
  exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) h

private theorem exp_lt_245 : exp (22 / 7) < 24.5 := by
  have h : exp (22 / 7) ^ 7 < 24.5 ^ 7 := by
    rw [← exp_nat_mul, show ((7 : ℕ) : ℝ) * (22 / 7) = (22 : ℕ) * 1 by norm_num, exp_nat_mul]
    calc exp 1 ^ 22 < 2.7182818286 ^ 22 := by gcongr; exact exp_one_lt_d9
      _ < _ := by norm_num
  exact lt_of_pow_lt_pow_left₀ 7 (by norm_num) h

/-- At the fitted values of `b` every deviation exceeds `0.007`. -/
theorem fitted_deviations {r : ℝ} (h : 3.5 ≤ r) (h' : r ≤ 5.5) :
    (∀ b, 0.2 ≤ b → b ≤ 0.3 → 0.007 < devHuSawicki b r) ∧
      (∀ b, 0.7 ≤ b → b ≤ 0.9 → 0.007 < devStarobinsky b r) ∧
      0.007 < devExponential 1.02 r ∧ 0.007 < devTanh 1.75 r := by
  have hr : 0 < r := by linarith
  refine ⟨fun b hb hb' => ?_, fun b hb hb' => ?_, ?_, ?_⟩
  · have hp : 0 < b + r := by linarith
    unfold devHuSawicki; rw [lt_div_iff₀ (by positivity)]
    have h1 : (b + r) ^ 2 ≤ 5.8 ^ 2 := by gcongr; linarith
    linarith
  · have hp : 0 < b := by linarith
    unfold devStarobinsky; rw [lt_div_iff₀ (by positivity)]
    have h1 : b ^ 2 ≤ 0.9 ^ 2 := by gcongr
    have h2 : 0.7 ^ 2 ≤ b ^ 2 := by gcongr
    have h3 : (b ^ 2 + r ^ 2) ^ 2 ≤ (5.75 * r) ^ 2 := by gcongr; nlinarith
    have h4 : (5.75 * r) ^ 2 ≤ 182 * r := by nlinarith
    have h5 : 0.7 ^ 2 * r ≤ b ^ 2 * r := by gcongr
    linarith
  · unfold devExponential
    have h1 : exp (r / 1.02) < 280 :=
      (exp_le_exp.mpr (by rw [div_le_iff₀ (by norm_num)]; linarith)).trans_lt exp_lt_280
    rw [exp_neg]
    have h2 : (280 : ℝ)⁻¹ < (exp (r / 1.02))⁻¹ := by gcongr
    calc (0.007 : ℝ) < 2 / 1.02 * 280⁻¹ := by norm_num
      _ < _ := by gcongr
  · unfold devTanh
    have h1 : exp (r / 1.75) < 24.5 :=
      (exp_le_exp.mpr (by rw [div_le_iff₀ (by norm_num)]; linarith)).trans_lt exp_lt_245
    have h2 : exp (-(r / 1.75)) < 1 := by
      rw [exp_lt_one_iff, neg_lt_zero]
      positivity
    have h3 : cosh (r / 1.75) < 12.75 := by rw [cosh_eq]; linarith
    have h4 := cosh_pos (r / 1.75)
    rw [lt_div_iff₀ (by positivity)]
    have h5 : cosh (r / 1.75) ^ 2 < 12.75 ^ 2 := by gcongr
    norm_num at h5 ⊢
    linarith

/-- Necessary condition for a body of potential `Φ` to suppress the extra force. -/
def CanScreen (deviation Φ : ℝ) : Prop := deviation < 2 * Φ / 3

/-- At the fitted values no body with a potential of at most `0.01` can suppress the force. -/
theorem not_canScreen {r Φ : ℝ} (h : 3.5 ≤ r) (h' : r ≤ 5.5) (hΦ : Φ ≤ 0.01) :
    (∀ b, 0.2 ≤ b → b ≤ 0.3 → ¬ CanScreen (devHuSawicki b r) Φ) ∧
      (∀ b, 0.7 ≤ b → b ≤ 0.9 → ¬ CanScreen (devStarobinsky b r) Φ) ∧
      ¬ CanScreen (devExponential 1.02 r) Φ ∧ ¬ CanScreen (devTanh 1.75 r) Φ := by
  obtain ⟨h1, h2, h3, h4⟩ := fitted_deviations h h'
  unfold CanScreen
  refine ⟨fun b hb hb' => ?_, fun b hb hb' => ?_, ?_, ?_⟩
  · have := h1 b hb hb'; push Not; linarith
  · have := h2 b hb hb'; push Not; linarith
  · push Not; linarith
  · push Not; linarith

/-- The Hu-Sawicki fit with `b = 0.000066` meets the condition for potentials of at least
`2e-5`. -/
theorem huSawicki_canScreen {r Φ : ℝ} (h : 3.5 ≤ r) (hΦ : 2e-5 ≤ Φ) :
    CanScreen (devHuSawicki 0.000066 r) Φ := by
  unfold CanScreen devHuSawicki
  rw [div_lt_iff₀ (by positivity)]
  have h1 : (3.5 : ℝ) ^ 2 ≤ (0.000066 + r) ^ 2 := by gcongr; linarith
  have h2 : 2 * 2e-5 / 3 * (3.5 : ℝ) ^ 2 ≤ 2 * Φ / 3 * (0.000066 + r) ^ 2 := by gcongr
  exact lt_of_lt_of_le (by norm_num) h2

/-- Mean curvature today in units of `Λ`, for a flat universe of matter and `Λ`. -/
noncomputable def curvatureToday (Ωm : ℝ) : ℝ := 4 + Ωm / (1 - Ωm)

/-- The curvature today for matter fractions between `0.25` and `0.35`. -/
theorem curvatureToday_mem {Ωm : ℝ} (h : 0.25 ≤ Ωm) (h' : Ωm ≤ 0.35) :
    4.3 < curvatureToday Ωm ∧ curvatureToday Ωm < 4.6 := by
  have hp : 0 < 1 - Ωm := by linarith
  unfold curvatureToday
  constructor
  · have : 0.3 < Ωm / (1 - Ωm) := by rw [lt_div_iff₀ hp]; linarith
    linarith
  · have : Ωm / (1 - Ωm) < 0.6 := by rw [div_lt_iff₀ hp]; linarith
    linarith

/-- The lensing limit on the deviation bounds `b`. -/
theorem huSawicki_b_lt {b Ωm : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (h : 0.25 ≤ Ωm)
    (h' : Ωm ≤ 0.35) (hlim : devHuSawicki b (curvatureToday Ωm) < 2.5e-6) : b < 3e-5 := by
  obtain ⟨h1, h2⟩ := curvatureToday_mem h h'
  have hp : 0 < b + curvatureToday Ωm := by linarith
  have key : ∀ c, b ≤ c → 2 * b < 2.5e-6 * (c + 4.6) ^ 2 := fun c hc => by
    unfold devHuSawicki at hlim
    rw [div_lt_iff₀ (by positivity)] at hlim
    refine hlim.trans_le ?_
    gcongr
  have h3 := key 1 hb'
  have h4 := key 0.0001 (by linarith)
  linarith

end SKEFTHawking.FRScreening
