import Mathlib

/-!
# The sharp cutoff is extremal among bounded regulator weights

## Overview

An induced coefficient is a proper-time integral `∫ w(s) f(s) dμ(s)` of a
fixed-proper-time density `f` against a regulator weight `w`. Two such
coefficients, with densities `α` (kinetic) and `β` (gradient), have ratio
`∫ w β / ∫ w α`.

Suppose the pointwise ratio `β / α` is monotone in the sense that a threshold
set `S` and a constant `ρ > 0` exist with `β ≤ ρ α` on `S` and `ρ α ≤ β` off
`S`. Then among all weights with values in `[0, 1]` that give the same
gradient coefficient as the sharp cutoff `w = 1_S`, the sharp cutoff has the
largest kinetic coefficient (`sharp_cutoff_maximizes_kinetic`), hence the
smallest ratio (`sharp_cutoff_minimizes_ratio`).

Holding the gradient coefficient fixed is holding the induced Newton constant
fixed, so the comparison is between regulators that describe the same
gravitational coupling.

## Scope

The monotonicity hypothesis is an input. Whether it holds for a given matter
dispersion is a property of that dispersion's densities and is not proved
here. Weights outside `[0, 1]` are not covered. The class does contain weights
with a power-law tail, such as the minimal two-mass Pauli--Villars weight
`(1 − e^{−u})²`; for those the integrability hypotheses are the binding ones.
-/

namespace SKEFTHawking.RegulatorExtremal

open MeasureTheory

variable {μ : Measure ℝ} {α β w : ℝ → ℝ} {S : Set ℝ} {ρ : ℝ}

/-- Among weights in `[0, 1]` with the same gradient coefficient as the sharp
    cutoff on `S`, the sharp cutoff has the largest kinetic coefficient. -/
theorem sharp_cutoff_maximizes_kinetic (hS : MeasurableSet S) (hρ : 0 < ρ)
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∀ s, w s ≤ 1)
    (hIR : ∀ s ∈ S, β s ≤ ρ * α s) (hUV : ∀ s ∉ S, ρ * α s ≤ β s)
    (hαS : IntegrableOn α S μ) (hβS : IntegrableOn β S μ)
    (hwα : Integrable (fun s => w s * α s) μ)
    (hwβ : Integrable (fun s => w s * β s) μ)
    (hB : ∫ s, w s * β s ∂μ = ∫ s in S, β s ∂μ) :
    ∫ s, w s * α s ∂μ ≤ ∫ s in S, α s ∂μ := by
  have hαi : Integrable (S.indicator α) μ := hαS.integrable_indicator hS
  have hβi : Integrable (S.indicator β) μ := hβS.integrable_indicator hS
  have hpt : ∀ s, S.indicator β s - w s * β s
      ≤ ρ * (S.indicator α s - w s * α s) := by
    intro s
    by_cases hs : s ∈ S
    · simp only [Set.indicator_of_mem hs]
      nlinarith [hIR s hs, hw0 s, hw1 s]
    · simp only [Set.indicator_of_notMem hs]
      nlinarith [hUV s hs, hw0 s, hw1 s]
  have hint : ∫ s, (S.indicator β s - w s * β s) ∂μ
      ≤ ∫ s, ρ * (S.indicator α s - w s * α s) ∂μ :=
    integral_mono (hβi.sub hwβ) ((hαi.sub hwα).const_mul ρ) hpt
  rw [integral_sub hβi hwβ, integral_indicator hS, hB, sub_self,
    integral_const_mul, integral_sub hαi hwα, integral_indicator hS] at hint
  have := (mul_nonneg_iff_of_pos_left hρ).mp hint
  linarith

/-- With the gradient coefficient held fixed and the kinetic coefficients
    positive, the sharp cutoff gives the smallest ratio of gradient to kinetic
    coefficient. -/
theorem sharp_cutoff_minimizes_ratio (hS : MeasurableSet S) (hρ : 0 < ρ)
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∀ s, w s ≤ 1)
    (hIR : ∀ s ∈ S, β s ≤ ρ * α s) (hUV : ∀ s ∉ S, ρ * α s ≤ β s)
    (hαS : IntegrableOn α S μ) (hβS : IntegrableOn β S μ)
    (hwα : Integrable (fun s => w s * α s) μ)
    (hwβ : Integrable (fun s => w s * β s) μ)
    (hB : ∫ s, w s * β s ∂μ = ∫ s in S, β s ∂μ)
    (hBpos : 0 ≤ ∫ s in S, β s ∂μ) (hApos : 0 < ∫ s, w s * α s ∂μ) :
    (∫ s in S, β s ∂μ) / (∫ s in S, α s ∂μ)
      ≤ (∫ s, w s * β s ∂μ) / (∫ s, w s * α s ∂μ) := by
  have hle := sharp_cutoff_maximizes_kinetic hS hρ hw0 hw1 hIR hUV hαS hβS hwα hwβ hB
  rw [hB]
  exact div_le_div_of_nonneg_left hBpos hApos hle

end SKEFTHawking.RegulatorExtremal
