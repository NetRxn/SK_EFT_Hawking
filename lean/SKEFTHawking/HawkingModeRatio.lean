import SKEFTHawking.HawkingThermalLimit
import SKEFTHawking.HawkingUniversality
import SKEFTHawking.StimulatedHawking

/-!
# The mode ratio at a horizon and the Planck occupation

A wave of frequency `ω` at a distant detector is `exp (-i ω u)`. In the regular coordinate
`U = -exp (-κ u) / κ` of `HawkingThermalLimit` it is `(-κ U) ^ (i ω / κ)` on `U < 0` (`outMode`). An
observer who sees nothing special at the horizon sorts waves by the sign of their frequency in `U`.
The content of `outMode` at the frequencies `k` and `-k` is an integral over `U < 0`, which is made
convergent by a factor `exp (ε U)` (`modeTransform`).

## Main results

* `integral_cpow_mul_exp_neg_mul`: `∫₀^∞ t ^ (a - 1) exp (-r t) dt = (1 / r) ^ a Γ(a)` for complex
  `r` with positive real part. Mathlib has the case of real `r`; the other values follow by analytic
  continuation in `r`.
* `mode_ratio_regulated`: at every `ε > 0` the ratio of the squared contents at `-k` and `k` is
  `exp (-4 (ω / κ) arg (ε + i k))`. The Gamma functions cancel.
* `tendsto_mode_ratio`: the ratio tends to `exp (-2πω/κ)` as `ε → 0`, for every `k > 0`.
* `planck_of_mode_ratio`: with `|α|² - |β|² = 1` the occupation is `1 / (exp (2πω/κ) - 1)`, and the
  effective temperature of `HawkingUniversality` is `hawkingTemp κ`.

## Scope and sources

The result is S. W. Hawking's, Nature 248, 30 (1974) and Commun. Math. Phys. 43, 199 (1975); for
sound, W. G. Unruh, Phys. Rev. Lett. 46, 1351 (1981). Cited from memory; no novelty is claimed. The
waves are followed with the wave equation at all distances, without the dispersion at the healing
length, and the scattering on the way from the horizon to the detector is not included, so the
occupation is that just outside the horizon. The limit `ε → 0` is taken at fixed `k`. That `|β|²`
and `|α|²` are in the ratio of the two contents is the definition of the coefficients used here.
Nothing is said about an experiment.
-/

noncomputable section

namespace SKEFTHawking.HawkingModeRatio

open Complex Set MeasureTheory Filter Topology HawkingThermalLimit

/-! ## The Gamma integral at a complex rate -/

private theorem norm_integrand {a r : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (a - 1) * cexp (-(r * t))‖ = t ^ (a.re - 1) * Real.exp (-r.re * t) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp, sub_re, one_re, neg_re, re_mul_ofReal,
    neg_mul]

private theorem integrable_bound {s b : ℝ} (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ s * Real.exp (-b * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hb
  simpa only [Real.rpow_one] using h

private theorem integrand_continuousOn (a r : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(r * t))) (Ioi 0) := by
  refine ContinuousOn.mul (fun t ht ↦ ?_) (by fun_prop)
  exact (continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt ht))).continuousWithinAt

/-- The integral is a holomorphic function of the rate. -/
private theorem differentiableAt_integral {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    DifferentiableAt ℂ (fun r : ℂ ↦ ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(r * t))) r := by
  have hδ : 0 < r.re / 2 := half_pos hr
  have hs : {z : ℂ | r.re / 2 < z.re} ∈ 𝓝 r :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hr)
  have hm : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(z * t)))
      (volume.restrict (Ioi 0)) := fun z ↦
    (integrand_continuousOn a z).aestronglyMeasurable measurableSet_Ioi
  have hi : Integrable (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(r * t)))
      (volume.restrict (Ioi 0)) := by
    refine (integrable_bound (show -1 < a.re - 1 by linarith) hr).mono' (hm r) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ (norm_integrand ht).le)
  have hm' : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(r * t)) * -(t : ℂ)) (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun t : ℝ ↦ -(t : ℂ)) (Ioi 0) := by fun_prop
    exact ((integrand_continuousOn a r).mul hc).aestronglyMeasurable measurableSet_Ioi
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (t : ℝ) ↦ (t : ℂ) ^ (a - 1) * cexp (-(z * t)))
    (F' := fun (z : ℂ) (t : ℝ) ↦ (t : ℂ) ^ (a - 1) * cexp (-(z * t)) * -(t : ℂ))
    (bound := fun t ↦ t ^ a.re * Real.exp (-(r.re / 2) * t)) hs (.of_forall hm) hi hm' ?_
    (integrable_bound (by linarith) hδ) ?_).2.differentiableAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht z hz ↦ ?_)
    have ht₀ : 0 < t := ht
    have hz' : r.re / 2 < z.re := hz
    rw [norm_mul, norm_integrand ht₀, norm_neg, norm_real, Real.norm_of_nonneg ht₀.le,
      mul_right_comm, Real.rpow_sub_one ht₀.ne', div_mul_cancel₀ _ ht₀.ne']
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht₀.le _)
    nlinarith
  · refine .of_forall fun t z _ ↦ ?_
    have h₁ := (((hasDerivAt_id' z).mul_const (t : ℂ)).fun_neg.cexp).const_mul ((t : ℂ) ^ (a - 1))
    refine h₁.congr_deriv ?_
    ring

/-- **The Gamma integral at a complex rate.** For `0 < Re a` and `0 < Re r`,
`∫₀^∞ t ^ (a - 1) exp (-r t) dt = (1 / r) ^ a Γ(a)`, with the principal power. -/
theorem integral_cpow_mul_exp_neg_mul {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(r * t)) = (1 / r) ^ a * Gamma a := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hf : AnalyticOnNhd ℂ
      (fun r : ℂ ↦ ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(r * t))) {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_integral ha hz).differentiableWithinAt) ho
  have hg : AnalyticOnNhd ℂ (fun r : ℂ ↦ (1 / r) ^ a * Gamma a) {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) ho
    have hz' : 0 < z.re := hz
    have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz'
    have h₁ : DifferentiableAt ℂ (fun r : ℂ ↦ 1 / r) z :=
      (differentiableAt_const _).fun_div differentiableAt_fun_id hz₀
    have h₂ : 1 / z ∈ slitPlane := by
      refine Or.inl ?_
      rw [one_div, inv_re]
      exact div_pos hz' (normSq_pos.mpr hz₀)
    exact ((h₁.cpow_const h₂).mul_const _).differentiableWithinAt
  have h₁ : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(z * t)) = (1 / z) ^ a * Gamma a := by
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx h
        exact hx (ofReal_eq_one.mp h)
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)] with x hx
    exact Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hx
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (0 : ℝ) < (1 : ℂ).re by simp) h₁ hr

/-! ## The mode in the regular coordinate -/

/-- The wave `exp (-i ω u)` as a function of `U = -exp (-κ u) / κ < 0`. -/
def outMode (κ ω U : ℝ) : ℂ := cexp (-(I * ω * ((-Real.log (-(κ * U)) / κ : ℝ) : ℂ)))

/-- `outMode` is the wave of frequency `ω` in the arrival time `u`. -/
theorem outMode_horizonCoord {κ : ℝ} (hκ : κ ≠ 0) (ω u : ℝ) :
    outMode κ ω (horizonCoord κ u) = cexp (-(I * ω * u)) := by
  have h : -Real.log (-(κ * horizonCoord κ u)) / κ = u := by
    rw [horizonCoord, show -(κ * (-Real.exp (-(κ * u)) / κ)) = Real.exp (-(κ * u)) by field_simp,
      Real.log_exp]
    field_simp
  rw [outMode, h]

/-- The content of `outMode` at the frequency `k` with respect to `U`, that is along
`exp (-i k U)`, with the regulator `exp (ε U)`. -/
def modeTransform (κ ω ε k : ℝ) : ℂ :=
  ∫ U in Iic (0 : ℝ), outMode κ ω U * cexp ((ε + I * k) * U)

/-- The content in closed form, up to a phase. -/
private theorem modeTransform_eq {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (ω k : ℝ) :
    modeTransform κ ω ε k = cexp ((ω / κ * Real.log κ : ℝ) * I) *
      ((1 / (ε + I * k : ℂ)) ^ (1 + (ω / κ : ℝ) * I : ℂ) * Gamma (1 + (ω / κ : ℝ) * I)) := by
  have hr : (0 : ℝ) < (ε + I * k : ℂ).re := by simpa using hε
  have ha : (0 : ℝ) < (1 + (ω / κ : ℝ) * I : ℂ).re := by simp
  have h₁ := integral_comp_neg_Iic (0 : ℝ)
    fun y : ℝ ↦ outMode κ ω (-y) * cexp (-((ε + I * k) * y))
  have h₂ : modeTransform κ ω ε k =
      ∫ y in Ioi (0 : ℝ), outMode κ ω (-y) * cexp (-((ε + I * k) * y)) := by
    rw [neg_zero] at h₁
    rw [← h₁, modeTransform]
    refine setIntegral_congr_fun measurableSet_Iic fun U _ ↦ ?_
    simp only [neg_neg]
    congr 2
    push_cast
    ring
  rw [h₂, ← integral_cpow_mul_exp_neg_mul ha hr, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy₀ : 0 < y := hy
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy₀.ne'
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ.ne'
  rw [← mul_assoc]
  congr 1
  rw [cpow_def_of_ne_zero hy', ← exp_add, outMode, mul_neg, neg_neg,
    Real.log_mul hκ.ne' hy₀.ne', ← ofReal_log hy₀.le]
  congr 1
  push_cast
  field_simp
  ring

private theorem norm_sq_modeTransform {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (ω k : ℝ) :
    ‖modeTransform κ ω ε k‖ ^ 2 = ‖(ε + I * k : ℂ)‖⁻¹ ^ 2 *
      Real.exp (2 * (ω / κ) * arg (ε + I * k)) * ‖Gamma (1 + (ω / κ : ℝ) * I)‖ ^ 2 := by
  have hr : (0 : ℝ) < (ε + I * k : ℂ).re := by simpa using hε
  have hr₀ : (ε + I * k : ℂ) ≠ 0 := fun h ↦ by simp [h] at hr
  have harg : arg (ε + I * k) ≠ Real.pi := fun h ↦ by
    have := (arg_eq_pi_iff.mp h).1
    linarith
  have hre : (1 + (ω / κ : ℝ) * I : ℂ).re = 1 := by simp
  have him : (1 + (ω / κ : ℝ) * I : ℂ).im = ω / κ := by simp
  rw [modeTransform_eq hκ hε, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul,
    norm_cpow_of_ne_zero (one_div_ne_zero hr₀), hre, him, Real.rpow_one, one_div, arg_inv,
    ite_eq_right harg, norm_inv, neg_mul, Real.exp_neg, div_inv_eq_mul, mul_pow, mul_pow,
    ← Real.exp_natCast_mul]
  congr 3
  push_cast
  ring

/-- **The mode ratio with the regulator.** For every `ε > 0` the squared content of `outMode` at
`-k` over that at `k` is `exp (-4 (ω / κ) arg (ε + i k))`. -/
theorem mode_ratio_regulated {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (ω k : ℝ) :
    ‖modeTransform κ ω ε (-k)‖ ^ 2 / ‖modeTransform κ ω ε k‖ ^ 2 =
      Real.exp (-(4 * (ω / κ) * arg (ε + I * k))) := by
  have hr : (0 : ℝ) < (ε + I * k : ℂ).re := by simpa using hε
  have hr₀ : (ε + I * k : ℂ) ≠ 0 := fun h ↦ by simp [h] at hr
  have harg : arg (ε + I * k) ≠ Real.pi := fun h ↦ by
    have := (arg_eq_pi_iff.mp h).1
    linarith
  have hc : (ε + I * (-k : ℝ) : ℂ) = (starRingEnd ℂ) (ε + I * k) := by
    simp
  have hΓ : Gamma (1 + (ω / κ : ℝ) * I) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  rw [norm_sq_modeTransform hκ hε, norm_sq_modeTransform hκ hε, hc, norm_conj, arg_conj,
    ite_eq_right harg]
  have h₁ : ‖(ε + I * k : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hr₀
  have h₂ := norm_ne_zero_iff.mpr hΓ
  rw [mul_div_mul_right _ _ (pow_ne_zero 2 h₂),
    mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero h₁)), ← Real.exp_sub]
  congr 1
  ring

/-- **The mode ratio.** As the regulator goes to zero the ratio of the squared contents at `-k` and
`k` tends to `exp (-2πω/κ)`, for every `k > 0`. -/
theorem tendsto_mode_ratio {κ k : ℝ} (hκ : 0 < κ) (hk : 0 < k) (ω : ℝ) :
    Tendsto (fun ε : ℝ ↦ ‖modeTransform κ ω ε (-k)‖ ^ 2 / ‖modeTransform κ ω ε k‖ ^ 2) (𝓝[>] 0)
      (𝓝 (Real.exp (-(2 * Real.pi * ω / κ)))) := by
  have hk' : (I * k : ℂ) ∈ slitPlane := Or.inr (by simpa using hk.ne')
  have h₁ : Tendsto (fun ε : ℝ ↦ arg (ε + I * k)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have h₂ : Tendsto (fun ε : ℝ ↦ (ε + I * k : ℂ)) (𝓝[>] 0) (𝓝 (I * k)) := by
      have : Continuous fun ε : ℝ ↦ (ε + I * k : ℂ) := by fun_prop
      have h₃ := this.tendsto 0
      rw [ofReal_zero, zero_add] at h₃
      exact h₃.mono_left nhdsWithin_le_nhds
    have h₃ := (continuousAt_arg hk').tendsto.comp h₂
    have e : arg (I * k) = Real.pi / 2 := by rw [mul_comm, arg_ofReal_mul hk, arg_I]
    rwa [e] at h₃
  have h₂ := (Real.continuous_exp.tendsto _).comp ((h₁.const_mul (4 * (ω / κ))).neg)
  rw [show -(4 * (ω / κ) * (Real.pi / 2)) = -(2 * Real.pi * ω / κ) by ring] at h₂
  refine h₂.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (mode_ratio_regulated hκ hε ω k).symm

/-! ## The occupation -/

open HawkingUniversality StimulatedHawking

/-- **The Planck occupation.** Let `|α|² - |β|² = 1`, and let `|β|² / |α|²` be the ratio of the
contents of a wave of frequency `ω > 0` at negative and positive frequencies in `U`, in the limit
without regulator. Then the occupation is `1 / (exp (2πω/κ) - 1)`, and the effective temperature
read off from the coefficients is `hawkingTemp κ`. The `example` below has such coefficients.

The step proved here is algebra. The content is in `tendsto_mode_ratio`, which computes the ratio,
and in the hypothesis `h`, which identifies `|β|² / |α|²` of the Bogoliubov coefficients with the
ratio of the contents. That identification is an assumption and is not derived from a quantized
field. -/
theorem planck_of_mode_ratio {κ k ω : ℝ} (hκ : 0 < κ) (hk : 0 < k) (hω : 0 < ω)
    (b : BogoliubovCoeffs) (hα : 0 < b.alpha_sq)
    (h : Tendsto (fun ε : ℝ ↦ ‖modeTransform κ ω ε (-k)‖ ^ 2 / ‖modeTransform κ ω ε k‖ ^ 2) (𝓝[>] 0)
      (𝓝 (b.beta_sq / b.alpha_sq))) :
    occupationNumber b = boseEinstein (2 * Real.pi * ω / κ) ∧
      effectiveTemp ω κ b hα = hawkingTemp κ := by
  have h₁ := tendsto_nhds_unique h (tendsto_mode_ratio hκ hk ω)
  have hπ := Real.pi_pos
  constructor
  · have hx : 0 < 2 * Real.pi * ω / κ := by positivity
    have h₂ : 1 < Real.exp (2 * Real.pi * ω / κ) := Real.one_lt_exp_iff.mpr hx
    have h₃ := b.normalization
    rw [div_eq_iff hα.ne', Real.exp_neg, inv_mul_eq_div, eq_div_iff (Real.exp_pos _).ne'] at h₁
    rw [occupationNumber, boseEinstein, eq_div_iff (by linarith)]
    linarith
  · rw [effectiveTemp, h₁, Real.log_exp, hawkingTemp]
    field_simp

/-- The hypotheses of `planck_of_mode_ratio` hold for `|β|² = 1 / (exp (2πω/κ) - 1)`. -/
example {κ k ω : ℝ} (hκ : 0 < κ) (hk : 0 < k) (hω : 0 < ω) :
    ∃ b : BogoliubovCoeffs, 0 < b.alpha_sq ∧ 0 < b.beta_sq ∧
      Tendsto (fun ε : ℝ ↦ ‖modeTransform κ ω ε (-k)‖ ^ 2 / ‖modeTransform κ ω ε k‖ ^ 2) (𝓝[>] 0)
        (𝓝 (b.beta_sq / b.alpha_sq)) := by
  have hx : 0 < 2 * Real.pi * ω / κ := by
    have := Real.pi_pos
    positivity
  have hb : 0 < boseEinstein (2 * Real.pi * ω / κ) := boseEinstein_pos _ hx
  refine ⟨⟨1 + boseEinstein (2 * Real.pi * ω / κ), boseEinstein (2 * Real.pi * ω / κ), by ring,
    hb.le⟩, by simp only; linarith, hb, ?_⟩
  convert tendsto_mode_ratio hκ hk ω using 2
  have h₂ : 1 < Real.exp (2 * Real.pi * ω / κ) := Real.one_lt_exp_iff.mpr hx
  have h₃ : Real.exp (2 * Real.pi * ω / κ) - 1 ≠ 0 := by linarith
  have h₄ := (Real.exp_pos (2 * Real.pi * ω / κ)).ne'
  simp only [boseEinstein]
  rw [Real.exp_neg]
  field_simp
  ring

end SKEFTHawking.HawkingModeRatio

end
