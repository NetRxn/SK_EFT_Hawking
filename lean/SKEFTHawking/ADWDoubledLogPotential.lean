import SKEFTHawking.ADWEffectivePotential

/-!
# The potential with a doubled quartic logarithm does not belong to the gap equation

The potential

  `V_t(C) = C²/(2G) − N/(16π²)·[Λ²C² − C⁴·log(1 + Λ²/C²)]`

has been used for the tetrad condensate. The one-loop potential of `ADWEffectivePotential`, with
`Λ⁴·log(1 + C²/Λ²)` replaced by its small-field value `Λ²C²`, is instead
`C²/(2G) − N/(16π²)·[Λ²C² − ½·C⁴·log(1 + Λ²/C²)]` (`smallField_eq`). So the coefficient of the
quartic logarithm in `V_t` is twice the one-loop value.

`V_t` has the same critical coupling. This file shows that it shares no positive stationary point
with the gap equation at any coupling: at a positive solution of the gap equation `V_t` is strictly
increasing. The minimum of `V_t` therefore cannot be used for the condensate that
`TetradGapEquation` describes.

## Main results

* `smallField_eq`: the small-field form of the one-loop potential.
* `hasDerivAt_doubledLogPotential`: the derivative of `V_t`.
* `deriv_pos_of_gap`: `V_t' > 0` at every positive solution of the gap equation.
* `not_stationary_of_gap`: a positive stationary point of `V_t` does not solve the gap equation.
-/

noncomputable section
open Real

namespace SKEFTHawking.ADWDoubledLogPotential
open TetradGapEquation (gapOperator gapIntegral c₄)

/-- The potential whose quartic logarithm has twice the one-loop coefficient. -/
def doubledLogPotential (G Λ N C : ℝ) : ℝ :=
  C ^ 2 / (2 * G) - N / (16 * π ^ 2) * (Λ ^ 2 * C ^ 2 - C ^ 4 * log (1 + Λ ^ 2 / C ^ 2))

/-- The one-loop potential with `Λ⁴·log(1 + C²/Λ²)` replaced by `Λ²C²`. -/
theorem smallField_eq (G Λ N C : ℝ) :
    ADWEffectivePotential.effectivePotential G Λ N C +
        N / (32 * π ^ 2) * (Λ ^ 4 * log (1 + C ^ 2 / Λ ^ 2) - Λ ^ 2 * C ^ 2) =
      C ^ 2 / (2 * G) -
        N / (16 * π ^ 2) * (Λ ^ 2 * C ^ 2 - C ^ 4 * log (1 + Λ ^ 2 / C ^ 2) / 2) := by
  rw [ADWEffectivePotential.effectivePotential]; ring

theorem hasDerivAt_doubledLogPotential (G N : ℝ) {Λ C : ℝ} (hC : C ≠ 0) :
    HasDerivAt (doubledLogPotential G Λ N)
      (C / G - N / (8 * π ^ 2) * C *
        (Λ ^ 2 - 2 * C ^ 2 * log (1 + Λ ^ 2 / C ^ 2) + C ^ 2 * Λ ^ 2 / (C ^ 2 + Λ ^ 2))) C := by
  have h0 : HasDerivAt (fun C : ℝ => 1 + Λ ^ 2 / C ^ 2) (-(2 * Λ ^ 2) / C ^ 3) C := by
    refine (((hasDerivAt_pow 2 C).fun_inv (by positivity)).const_mul (Λ ^ 2)).const_add 1
      |>.congr_deriv ?_
    push_cast; field_simp
  have h1 := h0.log (by positivity)
  have h := ((hasDerivAt_pow 2 C).div_const (2 * G)).sub
    ((((hasDerivAt_pow 2 C).const_mul (Λ ^ 2)).sub ((hasDerivAt_pow 4 C).mul h1)).const_mul
      (N / (16 * π ^ 2)))
  refine h.congr_deriv ?_
  have h2 : C ^ 2 + Λ ^ 2 ≠ 0 := by positivity
  have h3 : 1 + Λ ^ 2 / C ^ 2 = (C ^ 2 + Λ ^ 2) / C ^ 2 := by field_simp
  have h4 : -(2 * Λ ^ 2) / C ^ 3 / (1 + Λ ^ 2 / C ^ 2) = -(2 * Λ ^ 2) / (C * (C ^ 2 + Λ ^ 2)) := by
    rw [h3]; field_simp
  rw [h4]
  have hπ := pi_pos
  generalize log (1 + Λ ^ 2 / C ^ 2) = L
  rcases eq_or_ne G 0 with rfl | hG
  · simp; field_simp; ring
  · push_cast; field_simp; ring

/-- **At a solution of the gap equation this potential is still rising.** -/
theorem deriv_pos_of_gap {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N) (hC : 0 < C)
    (hgap : gapOperator G N Λ C = C) : 0 < deriv (doubledLogPotential G Λ N) C := by
  have hπ := pi_pos
  have hu : 0 < (C / Λ) ^ 2 := by positivity
  have hl := ADWEffectivePotential.log_gt hu
  have e1 : 1 / (C / Λ) ^ 2 + 1 = 1 + Λ ^ 2 / C ^ 2 := by field_simp; ring
  have e2 : 1 / ((C / Λ) ^ 2 + 1) = Λ ^ 2 / (C ^ 2 + Λ ^ 2) := by field_simp
  rw [e1, e2] at hl
  have hg : G * N * gapIntegral C Λ = 1 := by
    rw [gapOperator] at hgap
    exact mul_left_cancel₀ hC.ne' (by linear_combination hgap)
  have hi : C / G = N / (8 * π ^ 2) * C * (Λ ^ 2 - C ^ 2 * log (1 + Λ ^ 2 / C ^ 2)) := by
    rw [div_eq_iff hG.ne']
    rw [gapIntegral, ite_eq_right hC.ne', c₄] at hg
    linear_combination (-C) * hg
  rw [(hasDerivAt_doubledLogPotential G N hC.ne').deriv, hi]
  have : 0 < N / (8 * π ^ 2) * C ^ 3 *
      (log (1 + Λ ^ 2 / C ^ 2) - Λ ^ 2 / (C ^ 2 + Λ ^ 2)) :=
    mul_pos (by positivity) (sub_pos.2 hl)
  refine this.trans_eq ?_
  ring

/-- **No positive stationary point of this potential solves the gap equation.** -/
theorem not_stationary_of_gap {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N) (hC : 0 < C)
    (h : deriv (doubledLogPotential G Λ N) C = 0) : gapOperator G N Λ C ≠ C :=
  fun hgap => (deriv_pos_of_gap hG hΛ hN hC hgap).ne' h

end SKEFTHawking.ADWDoubledLogPotential
