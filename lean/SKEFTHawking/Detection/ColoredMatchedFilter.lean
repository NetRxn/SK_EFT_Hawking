import SKEFTHawking.Detection.GaussianThreshold
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Matched-filter bounds for frequency-dependent noise, and the energy-resolution limit

A real linear filter with transfer function `H` acts on a signal with spectrum `P` in stationary noise
of one-sided power density `S(f)`, `f > 0`. Its output has signal `2 Re ∫ H conj(P) df` and variance
`∫ |H|² S df`, both over positive frequencies.

* `colored_signal_sq_le`: `signal² ≤ variance · 4 ∫ |P|² / S df`.
* `colored_signal_sq_eq`: equality for `H = P / S`.
* `colored_error_floor`: the average error of a threshold decision on the output is at least
  `Q(d / 2)` with `d² = 4 ∫ |P|² / S df`.
* `resolution_variance_ge`, `resolution_variance_ge_of_psd_ge`, `resolution_variance_attained`: for noise density `A + B (1 + (2π f τ)²)`,
  every linear filter that returns the energy of an instantaneous deposit without bias has variance at least
  `τ √(B (A + B))`, and one filter attains it. The bound also holds for any larger noise density. Non-causal
filters are included, which only strengthens a lower bound.

In a bolometer `A` is the density of the thermal-link noise, `B` the zero-frequency density of the
sensor's Johnson noise referred to input power and `τ = C / G`
(`SKEFTHawking.Electrothermal.EnergyResolution`). The resolution limit itself is classical small-signal theory (Irwin and
Hilton, *Transition-Edge Sensors*, 2005).
-/

namespace SKEFTHawking.Detection

open MeasureTheory Set SKEFTHawking.QuantumNetwork

/-- Signal at the filter output, for spectra restricted to positive frequencies. -/
noncomputable def coloredSignal (H P : ℝ → ℂ) : ℝ :=
  2 * ∫ f in Ioi (0:ℝ), (H f * (starRingEnd ℂ) (P f)).re

/-- Variance at the filter output for one-sided noise density `S`. -/
noncomputable def coloredVariance (S : ℝ → ℝ) (H : ℝ → ℂ) : ℝ :=
  ∫ f in Ioi (0:ℝ), ‖H f‖ ^ 2 * S f

/-- Squared deflection-to-noise ratio of the optimal filter. -/
noncomputable def coloredBudgetSq (S : ℝ → ℝ) (P : ℝ → ℂ) : ℝ :=
  4 * ∫ f in Ioi (0:ℝ), ‖P f‖ ^ 2 / S f

/-- **Matched-filter bound for frequency-dependent noise.** -/
theorem colored_signal_sq_le {S : ℝ → ℝ} {H P : ℝ → ℂ} (hS : ∀ f, 0 < f → 0 < S f)
    (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hP : IntegrableOn (fun f => ‖P f‖ ^ 2 / S f) (Ioi 0)) :
    coloredSignal H P ^ 2 ≤ coloredVariance S H * coloredBudgetSq S P := by
  by_cases hHP : IntegrableOn (fun f => (H f * (starRingEnd ℂ) (P f)).re) (Ioi 0)
  swap
  · have h0 : coloredSignal H P = 0 := by rw [coloredSignal, integral_undef hHP, mul_zero]
    have h1 : 0 ≤ coloredVariance S H := setIntegral_nonneg measurableSet_Ioi fun f hf =>
      mul_nonneg (by positivity) (hS f hf).le
    have h2 : 0 ≤ coloredBudgetSq S P := mul_nonneg (by norm_num) <|
      setIntegral_nonneg measurableSet_Ioi fun f hf => div_nonneg (by positivity) (hS f hf).le
    rw [h0]; nlinarith [mul_nonneg h1 h2]
  set v := ∫ f in Ioi (0:ℝ), ‖H f‖ ^ 2 * S f with hv
  set e := ∫ f in Ioi (0:ℝ), ‖P f‖ ^ 2 / S f with he
  set m := ∫ f in Ioi (0:ℝ), (H f * (starRingEnd ℂ) (P f)).re with hm
  have key : ∀ c : ℝ, 0 ≤ e * (c * c) + (-2 * m) * c + v := fun c => by
    have h1 : 0 ≤ ∫ f in Ioi (0:ℝ), (‖H f‖ ^ 2 * S f - 2 * c * (H f * (starRingEnd ℂ) (P f)).re +
        c ^ 2 * (‖P f‖ ^ 2 / S f)) := by
      refine setIntegral_nonneg measurableSet_Ioi fun f hf => ?_
      have hs := hS f hf
      have hre : (H f * (starRingEnd ℂ) (P f)).re = (H f).re * (P f).re + (H f).im * (P f).im := by
        simp [Complex.mul_re]
      have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hre, hn, hn]
      have : ((H f).re ^ 2 + (H f).im ^ 2) * S f - 2 * c * ((H f).re * (P f).re + (H f).im * (P f).im) +
          c ^ 2 * (((P f).re ^ 2 + (P f).im ^ 2) / S f) =
          ((S f * (H f).re - c * (P f).re) ^ 2 + (S f * (H f).im - c * (P f).im) ^ 2) / S f := by
        field_simp; ring
      rw [this]; positivity
    have h2 : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f - 2 * c * (H f * (starRingEnd ℂ) (P f)).re)
        (Ioi 0) := hH.sub (hHP.const_mul (2 * c))
    rw [integral_add h2 (hP.const_mul (c ^ 2)), integral_sub hH (hHP.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at h1
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  unfold coloredSignal coloredVariance coloredBudgetSq
  rw [← hv, ← he, ← hm]
  nlinarith

/-- The filter `H = P / S` attains the bound. Meaningful when `‖P‖² / S` is integrable. -/
theorem colored_signal_sq_eq {S : ℝ → ℝ} {P : ℝ → ℂ} (hS : ∀ f, 0 < f → 0 < S f) :
    coloredSignal (fun f => P f / (S f : ℂ)) P ^ 2 =
      coloredVariance S (fun f => P f / (S f : ℂ)) * coloredBudgetSq S P := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 : ∫ f in Ioi (0:ℝ), (P f / (S f : ℂ) * (starRingEnd ℂ) (P f)).re =
      ∫ f in Ioi (0:ℝ), ‖P f‖ ^ 2 / S f :=
    setIntegral_congr_fun measurableSet_Ioi fun f hf => by
      have hs := (hS f hf).ne'
      simp only [hn, Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.conj_re,
        Complex.conj_im]
      field_simp; ring
  have h2 : ∫ f in Ioi (0:ℝ), ‖P f / (S f : ℂ)‖ ^ 2 * S f = ∫ f in Ioi (0:ℝ), ‖P f‖ ^ 2 / S f :=
    setIntegral_congr_fun measurableSet_Ioi fun f hf => by
      have hs := hS f hf
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      field_simp
  unfold coloredSignal coloredVariance coloredBudgetSq
  rw [h1, h2]; ring

/-- **Error floor for frequency-dependent noise**, for Gaussian output noise and equal priors. -/
theorem colored_error_floor {S : ℝ → ℝ} {H P : ℝ → ℂ} {μ₀ μ₁ σ t : ℝ}
    (hS : ∀ f, 0 < f → 0 < S f)
    (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hP : IntegrableOn (fun f => ‖P f‖ ^ 2 / S f) (Ioi 0))
    (hσ : 0 < σ) (hμle : μ₀ ≤ μ₁) (hμ : μ₁ - μ₀ = coloredSignal H P)
    (hσV : σ = √(coloredVariance S H)) :
    gaussianQ (√(coloredBudgetSq S P) / 2) ≤
      avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 μ₁ σ t) := by
  refine avgError_ge_gaussianQ_sharp hσ hμle ?_
  have hV : σ ^ 2 = coloredVariance S H := by
    rw [hσV, Real.sq_sqrt (Real.sqrt_pos.1 (hσV ▸ hσ)).le]
  have hle := colored_signal_sq_le hS hH hP
  rw [← hμ, ← hV] at hle
  have h1 : (μ₁ - μ₀) / σ ≤ √(coloredBudgetSq S P) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  rw [show (μ₁ - μ₀) / (2 * σ) = (μ₁ - μ₀) / σ / 2 by field_simp]
  linarith

/-! ## Energy resolution for an instantaneous deposit -/

/-- Noise density `A + B (1 + (2π f τ)²)`. -/
noncomputable def thermalSensorPSD (A B τ f : ℝ) : ℝ := A + B * (1 + (2 * Real.pi * f * τ) ^ 2)

theorem thermalSensorPSD_pos {A B τ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (f : ℝ) :
    0 < thermalSensorPSD A B τ f := by unfold thermalSensorPSD; positivity

/-- `1 / S` is a rescaled Lorentzian. -/
private theorem inv_thermalSensorPSD {A B τ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (f : ℝ) :
    1 / thermalSensorPSD A B τ f =
      (A + B)⁻¹ * (1 + (2 * Real.pi * τ * √(B / (A + B)) * f) ^ 2)⁻¹ := by
  have h1 : 0 < A + B := by linarith
  have h2 : √(B / (A + B)) ^ 2 = B / (A + B) := Real.sq_sqrt (by positivity)
  rw [← mul_inv, one_div]
  congr 1
  rw [show (2 * Real.pi * τ * √(B / (A + B)) * f) ^ 2 =
    (2 * Real.pi * τ * f) ^ 2 * √(B / (A + B)) ^ 2 by ring, h2]
  unfold thermalSensorPSD
  field_simp; ring

theorem integrableOn_inv_thermalSensorPSD {A B τ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hτ : 0 < τ) :
    IntegrableOn (fun f => 1 / thermalSensorPSD A B τ f) (Ioi 0) := by
  have h1 : 0 < A + B := by linarith
  have hk : 2 * Real.pi * τ * √(B / (A + B)) ≠ 0 := by
    have : 0 < √(B / (A + B)) := Real.sqrt_pos.2 (by positivity)
    positivity
  simp_rw [inv_thermalSensorPSD hA hB]
  exact ((integrable_inv_one_add_sq.comp_mul_left' hk).const_mul _).integrableOn

/-- `4 ∫ df / S = 1 / (τ √(B (A + B)))`. -/
theorem integral_inv_thermalSensorPSD {A B τ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hτ : 0 < τ) :
    4 * ∫ f in Ioi (0:ℝ), 1 / thermalSensorPSD A B τ f = 1 / (τ * √(B * (A + B))) := by
  have h1 : 0 < A + B := by linarith
  have hr : 0 < √(B / (A + B)) := Real.sqrt_pos.2 (by positivity)
  have hk : 0 < 2 * Real.pi * τ * √(B / (A + B)) := by positivity
  simp_rw [inv_thermalSensorPSD hA hB]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x => (1 + x ^ 2)⁻¹) 0 hk, mul_zero,
    integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul]
  have h3 : √(B * (A + B)) = (A + B) * √(B / (A + B)) := by
    rw [show B * (A + B) = (A + B) ^ 2 * (B / (A + B)) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq h1.le]
  rw [h3]
  field_simp; ring

/-- **Energy-resolution limit.** A filter that returns the energy of an instantaneous deposit without
bias (unit output for unit energy, whose spectrum is `1`) has variance at least `τ √(B (A + B))`. -/
theorem resolution_variance_ge {A B τ : ℝ} {H : ℝ → ℂ} (hA : 0 ≤ A) (hB : 0 < B) (hτ : 0 < τ)
    (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * thermalSensorPSD A B τ f) (Ioi 0))
    (hunbiased : coloredSignal H (fun _ => 1) = 1) :
    τ * √(B * (A + B)) ≤ coloredVariance (thermalSensorPSD A B τ) H := by
  have h := colored_signal_sq_le (P := fun _ => 1) (fun f _ => thermalSensorPSD_pos hA hB f) hH
    (by simpa using integrableOn_inv_thermalSensorPSD hA hB hτ)
  have hb : coloredBudgetSq (thermalSensorPSD A B τ) (fun _ => 1) = 1 / (τ * √(B * (A + B))) := by
    rw [← integral_inv_thermalSensorPSD hA hB hτ]; simp [coloredBudgetSq]
  have hpos : 0 < τ * √(B * (A + B)) :=
    mul_pos hτ (Real.sqrt_pos.2 (mul_pos hB (by linarith)))
  rw [hunbiased, hb, mul_one_div, one_pow, le_div_iff₀ hpos, one_mul] at h
  exact h

/-- The limit holds for any noise density that is at least `A + B (1 + (2π f τ)²)`, for example with
readout noise added. -/
theorem resolution_variance_ge_of_psd_ge {A B τ : ℝ} {S : ℝ → ℝ} {H : ℝ → ℂ} (hA : 0 ≤ A) (hB : 0 < B)
    (hτ : 0 < τ) (hS : ∀ f, 0 < f → thermalSensorPSD A B τ f ≤ S f) (hSm : Measurable H)
    (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hunbiased : coloredSignal H (fun _ => 1) = 1) :
    τ * √(B * (A + B)) ≤ coloredVariance S H := by
  have hle : ∀ f ∈ Ioi (0:ℝ), ‖H f‖ ^ 2 * thermalSensorPSD A B τ f ≤ ‖H f‖ ^ 2 * S f := fun f hf =>
    mul_le_mul_of_nonneg_left (hS f hf) (by positivity)
  have hT : IntegrableOn (fun f => ‖H f‖ ^ 2 * thermalSensorPSD A B τ f) (Ioi 0) := by
    refine Integrable.mono' hH ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      unfold thermalSensorPSD; fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with f hf
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (thermalSensorPSD_pos hA hB f).le)]
      exact hle f hf
  exact (resolution_variance_ge hA hB hτ hT hunbiased).trans
    (setIntegral_mono_on hT hH measurableSet_Ioi hle)

/-- **The limit is attained** by the non-causal filter `H = 2 τ √(B (A + B)) / S`. That causal
filters approach it as the readout delay grows is not proved here. -/
theorem resolution_variance_attained {A B τ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hτ : 0 < τ) :
    ∃ H : ℝ → ℂ, Measurable H ∧
      IntegrableOn (fun f => ‖H f‖ ^ 2 * thermalSensorPSD A B τ f) (Ioi 0) ∧ coloredSignal H (fun _ => 1) = 1 ∧
      coloredVariance (thermalSensorPSD A B τ) H = τ * √(B * (A + B)) := by
  set r := τ * √(B * (A + B)) with hr
  have hpos : 0 < r := mul_pos hτ (Real.sqrt_pos.2 (mul_pos hB (by linarith)))
  have hint := integrableOn_inv_thermalSensorPSD hA hB hτ
  have hval : ∫ f in Ioi (0:ℝ), 1 / thermalSensorPSD A B τ f = 1 / (4 * r) := by
    have := integral_inv_thermalSensorPSD hA hB hτ
    rw [← hr] at this
    field_simp at this ⊢
    linarith
  have hsq : ∀ f, ‖((2 * r * (1 / thermalSensorPSD A B τ f) : ℝ) : ℂ)‖ ^ 2 * thermalSensorPSD A B τ f =
      4 * r ^ 2 * (1 / thermalSensorPSD A B τ f) := fun f => by
    have := (thermalSensorPSD_pos (τ := τ) hA hB f).ne'
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp; ring
  refine ⟨fun f => ((2 * r * (1 / thermalSensorPSD A B τ f) : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · unfold thermalSensorPSD; fun_prop
  · simp_rw [hsq]; exact hint.const_mul _
  · simp only [coloredSignal, map_one, mul_one, Complex.ofReal_re]
    rw [integral_const_mul, hval]; field_simp; norm_num
  · simp only [coloredVariance]
    simp_rw [hsq]
    rw [integral_const_mul, hval]; field_simp

end SKEFTHawking.Detection
