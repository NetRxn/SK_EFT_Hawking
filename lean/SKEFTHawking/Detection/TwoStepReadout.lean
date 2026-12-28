import SKEFTHawking.Electrothermal.EnergyResolution
import SKEFTHawking.QuantumNetwork.ReadoutRelaxationBound

/-!
# Readout of a state that can decay, with a detector limited by thermal noise

The excited state decays with probability `p` before the detector records anything. The record then has the
law of the ground state, and otherwise that of the excited state. Decay while the signal is being recorded
is not covered: the record then depends on the time of the decay, and `p` must not be read as the decay
probability over the integration time.

* `avgError_decayedLaw`: for every decision set, the average error with equal priors is
  `p / 2 + (1 - p) P_det`, with `P_det` the average error without decay. `avgError_relaxation` states it
  for a waiting time `t` and relaxation time `T₁`.
* `max_le_decayed_error`: if `P_det ≤ 1/2`, this is at least the larger of `p / 2` and `P_det`.
* `decay_le_decayedMiss_iff`: the excited-state error is at least `p` exactly when
  `p a ≤ (1 - p) m`, with `a` the false-alarm and `m` the miss probability.
* `pulse_decision_floor`: a linear filter with a threshold, deciding whether a pulse arrived whose
  spectrum is bounded by `E`, errs with probability at least `Q(E / (2 σ_E))`, where
  `σ_E² = τ √(B (A + B))` is the energy-resolution limit. `norm_fourier_le_energy` gives the bound on the
  spectrum for every non-negative pulse of energy `E`. `deposit_decision_floor_attained` shows that an
  instantaneous deposit reaches the floor with a non-causal filter.
* `decayed_pulse_decision_floor`: decay and detector noise combined.
* `ETFModel.resolution_closed_form`: for a resistive thermal sensor the variance is
  `σ_E² = 4 k_B T² C √(x (γ + x))`, with `x = 1 / (α ℒ)` and `α = alphaTCR`.

The filter output is Gaussian with the same variance with and without the pulse, and the arrival time is
known. Thermal excitation, preparation errors and noise that depends on the signal are left out.
-/

namespace SKEFTHawking.Detection

open MeasureTheory Set ProbabilityTheory SKEFTHawking.QuantumNetwork

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Law of the record for a prepared excited state that decays with probability `p` before any signal is
recorded. For decay during the recording this mixture is not the law of the record.
`P₀` and `P₁` are the laws of the record for the ground state and for an excited state that survives. -/
noncomputable def decayedLaw (p : ℝ) (P₀ P₁ : Measure Ω) : Measure Ω :=
  ENNReal.ofReal p • P₀ + ENNReal.ofReal (1 - p) • P₁

theorem isProbabilityMeasure_decayedLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P₀ P₁ : Measure Ω)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    IsProbabilityMeasure (decayedLaw p P₀ P₁) := by
  constructor
  simp only [decayedLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

/-- Probability of reporting "ground" after decay with probability `p`, from the false-alarm
probability `a` and the miss probability `m` of the detector. -/
def decayedMiss (p a m : ℝ) : ℝ := p * (1 - a) + (1 - p) * m

theorem decayedLaw_real_compl {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P₀ P₁ : Measure Ω)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {D : Set Ω} (hD : MeasurableSet D) :
    (decayedLaw p P₀ P₁).real Dᶜ = decayedMiss p (P₀.real D) (P₁.real Dᶜ) := by
  have h : P₀.real Dᶜ = 1 - P₀.real D := probReal_compl_eq_one_sub hD
  rw [decayedMiss, ← h]
  simp only [decayedLaw, Measure.real, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith)]

theorem avgError_decayedMiss (p a m : ℝ) :
    avgAssignmentError a (decayedMiss p a m) = p / 2 + (1 - p) * avgAssignmentError a m := by
  unfold avgAssignmentError decayedMiss; ring

/-- **Average error with decay before detection.** `D` is the set of records reported as "excited". -/
theorem avgError_decayedLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P₀ P₁ : Measure Ω)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {D : Set Ω} (hD : MeasurableSet D) :
    avgAssignmentError (P₀.real D) ((decayedLaw p P₀ P₁).real Dᶜ) =
      p / 2 + (1 - p) * avgAssignmentError (P₀.real D) (P₁.real Dᶜ) := by
  rw [decayedLaw_real_compl hp0 hp1 P₀ P₁ hD, avgError_decayedMiss]

/-- **Relaxation during a wait `t` before detection**, with relaxation time `T₁`. -/
theorem avgError_relaxation {t T₁ : ℝ} (ht : 0 ≤ t) (hT : 0 < T₁) (P₀ P₁ : Measure Ω)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {D : Set Ω} (hD : MeasurableSet D) :
    avgAssignmentError (P₀.real D) ((decayedLaw (readoutDecayProb t T₁) P₀ P₁).real Dᶜ) =
      1 / 2 - Real.exp (-t / T₁) * (1 / 2 - avgAssignmentError (P₀.real D) (P₁.real Dᶜ)) := by
  have h1 : readoutDecayProb t T₁ ≤ 1 := by
    unfold readoutDecayProb; linarith [Real.exp_pos (-t / T₁)]
  rw [avgError_decayedLaw (readoutDecayProb_nonneg ht hT) h1 P₀ P₁ hD]
  unfold readoutDecayProb; ring

/-- If the detector is no worse than guessing, the combined error is at least the larger of the two
separate ones. -/
theorem max_le_decayed_error {p b : ℝ} (hp0 : 0 ≤ p) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (hp1 : p ≤ 1) :
    max (p / 2) b ≤ p / 2 + (1 - p) * b :=
  max_le (by nlinarith) (by nlinarith)

/-- It is strictly larger when both mechanisms act and neither is at its extreme. -/
theorem max_lt_decayed_error {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb0 : 0 < b) (hb : b < 1 / 2) :
    max (p / 2) b < p / 2 + (1 - p) * b :=
  max_lt (by nlinarith) (by nlinarith)

/-- The excited-state error is at least `p` exactly when the misses of surviving states outweigh the
decays that a false alarm hides. -/
theorem decay_le_decayedMiss_iff (p a m : ℝ) : p ≤ decayedMiss p a m ↔ p * a ≤ (1 - p) * m := by
  unfold decayedMiss; constructor <;> intro h <;> nlinarith

/-- The condition fails, for example, at `p = 1/2` with false alarms `1/10` and no misses. -/
theorem decayedMiss_lt_decay_example : decayedMiss (1 / 2) (1 / 10) 0 < 1 / 2 := by
  norm_num [decayedMiss]

/-- The Gaussian threshold floor, without assuming that the signal has the right sign. -/
theorem avgError_ge_gaussianQ_of_le {μ₀ μ₁ σ t z : ℝ} (hσ : 0 < σ) (hz0 : 0 ≤ z) (hz : (μ₁ - μ₀) / (2 * σ) ≤ z) :
    gaussianQ z ≤ avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 μ₁ σ t) := by
  rcases le_total μ₀ μ₁ with h | h
  · exact avgError_ge_gaussianQ_sharp hσ h hz
  · have h1 := avgError_ge_gaussianQ_sharp (t := t) (z₀ := z) hσ (le_refl μ₀) (by simpa using hz0)
    have h2 : thrErr1 μ₀ σ t ≤ thrErr1 μ₁ σ t :=
      gaussianQ_antitone (div_le_div_of_nonneg_right (by linarith) hσ.le)
    unfold avgAssignmentError at *; linarith

/-- The spectrum of a non-negative pulse is bounded by its energy. -/
theorem norm_fourier_le_energy {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) (f : ℝ) :
    ‖FourierTransform.fourier (fun t => (w t : ℂ)) f‖ ≤ ∫ t, w t := by
  simpa [abs_of_nonneg (hw _)] using Real.norm_fourier_le_integral_norm (fun t => (w t : ℂ)) f

/-- **Deciding whether a pulse arrived.** The pulse spectrum `P` is bounded by `E`, and the noise density is
at least that of the thermal link and the sensor's Johnson noise. For Gaussian output noise of variance
`σ²`, every linear filter followed by a threshold then has average error at least `Q(E / (2 σ_E))`, with
`σ_E² = τ √(B (A + B))`. -/
theorem pulse_decision_floor {A B τ E : ℝ} {S : ℝ → ℝ} {H P : ℝ → ℂ} {μ₀ σ t : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hτ : 0 < τ) (hSm : Measurable S) (hPm : Measurable P)
    (hPE : ∀ f, 0 < f → ‖P f‖ ≤ E)
    (hS : ∀ f, 0 < f → thermalSensorPSD A B τ f ≤ S f)
    (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hσ : 0 < σ) (hσV : σ = √(coloredVariance S H)) :
    gaussianQ (E / (2 * √(τ * √(B * (A + B))))) ≤
      avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 (μ₀ + coloredSignal H P) σ t) := by
  have hE : 0 ≤ E := (norm_nonneg _).trans (hPE 1 one_pos)
  have hSpos : ∀ f, 0 < f → 0 < S f := fun f hf => (thermalSensorPSD_pos hA hB f).trans_le (hS f hf)
  have hT : IntegrableOn (fun f => E ^ 2 * (1 / thermalSensorPSD A B τ f)) (Ioi 0) :=
    (integrableOn_inv_thermalSensorPSD hA hB hτ).const_mul _
  have hle : ∀ f ∈ Ioi (0:ℝ), ‖P f‖ ^ 2 / S f ≤ E ^ 2 * (1 / thermalSensorPSD A B τ f) :=
    fun f hf => by
      rw [mul_one_div]
      exact div_le_div₀ (sq_nonneg E) (pow_le_pow_left₀ (norm_nonneg _) (hPE f hf) 2)
        (thermalSensorPSD_pos hA hB f) (hS f hf)
  have hP : IntegrableOn (fun f => ‖P f‖ ^ 2 / S f) (Ioi 0) := by
    refine Integrable.mono' hT ((hPm.norm.pow_const 2).div hSm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with f hf
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (hSpos f hf).le)]
    exact hle f hf
  have hr : 0 < τ * √(B * (A + B)) :=
    mul_pos hτ (Real.sqrt_pos.2 (mul_pos hB (by linarith)))
  have hr' := Real.sqrt_pos.2 hr
  refine avgError_ge_gaussianQ_of_le hσ (by positivity) ?_
  have hV : σ ^ 2 = coloredVariance S H := by
    rw [hσV, Real.sq_sqrt (Real.sqrt_pos.1 (hσV ▸ hσ)).le]
  have hb : coloredBudgetSq S P ≤ E ^ 2 / (τ * √(B * (A + B))) := by
    have h := setIntegral_mono_on hP hT measurableSet_Ioi hle
    rw [integral_const_mul] at h
    have h4 := integral_inv_thermalSensorPSD hA hB hτ
    unfold coloredBudgetSq
    calc _ ≤ E ^ 2 * (4 * ∫ f in Ioi (0:ℝ), 1 / thermalSensorPSD A B τ f) := by linarith
      _ = _ := by rw [h4, mul_one_div]
  have hle2 := (colored_signal_sq_le hSpos hH hP).trans
    (mul_le_mul_of_nonneg_left hb (hV ▸ sq_nonneg σ))
  rw [← hV] at hle2
  have h3 : coloredSignal H P ≤ σ * (E / √(τ * √(B * (A + B)))) := by
    refine le_of_sq_le_sq ?_ (by positivity) |>.trans le_rfl
    rw [mul_pow, div_pow, Real.sq_sqrt hr.le]; exact hle2
  rw [add_sub_cancel_left, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h3
    _ = _ := by field_simp

/-- **The floor is attained** for an instantaneous deposit of energy `E`, by a non-causal filter. -/
theorem deposit_decision_floor_attained {A B τ E μ₀ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hτ : 0 < τ) (hE : 0 ≤ E) :
    ∃ (H : ℝ → ℂ) (σ t : ℝ),
      IntegrableOn (fun f => ‖H f‖ ^ 2 * thermalSensorPSD A B τ f) (Ioi 0) ∧ 0 < σ ∧
      σ = √(coloredVariance (thermalSensorPSD A B τ) H) ∧
      0 ≤ coloredSignal H (fun _ => (E : ℂ)) ∧
      avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 (μ₀ + coloredSignal H (fun _ => (E : ℂ))) σ t) =
        gaussianQ (E / (2 * √(τ * √(B * (A + B))))) := by
  obtain ⟨H, -, hi, hu, hv⟩ := resolution_variance_attained hA hB hτ
  have hE' : coloredSignal H (fun _ => (E : ℂ)) = E := by
    unfold coloredSignal at *
    simp only [map_one, mul_one, Complex.conj_ofReal, Complex.re_mul_ofReal] at *
    rw [integral_mul_const]; linear_combination E * hu
  have hpos : 0 < √(τ * √(B * (A + B))) := Real.sqrt_pos.2
    (mul_pos hτ (Real.sqrt_pos.2 (mul_pos hB (by linarith))))
  refine ⟨H, √(τ * √(B * (A + B))), μ₀ + E / 2, hi, hpos, by rw [hv], by rw [hE']; exact hE, ?_⟩
  rw [hE']
  unfold avgAssignmentError thrErr0 thrErr1
  rw [show μ₀ + E / 2 - μ₀ = E / 2 by ring, show μ₀ + E - (μ₀ + E / 2) = E / 2 by ring, div_div]
  ring

/-- A floor `Q(z)` on the detector's error gives `p / 2 + (1 - p) Q(z)` for a state that decays with
probability `p` before detection. -/
theorem decayedLaw_floor {μ₀ μ₁ σ t p z : ℝ} {v : NNReal} (hσ : 0 < σ) (hv : (v:ℝ) = σ ^ 2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : gaussianQ z ≤ avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 μ₁ σ t)) :
    p / 2 + (1 - p) * gaussianQ z ≤ avgAssignmentError ((gaussianReal μ₀ v).real (Ioi t))
      ((decayedLaw p (gaussianReal μ₀ v) (gaussianReal μ₁ v)).real (Ioi t)ᶜ) := by
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0, NNReal.coe_zero] at hv; exact (pow_pos hσ 2).ne hv
  have := nullSingletonClass_gaussianReal (μ := μ₁) hv0
  rw [avgError_decayedLaw hp0 hp1 _ _ measurableSet_Ioi, compl_Ioi,
    measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal μ₁ v)).symm,
    thrErr0_eq_measure hσ hv, thrErr1_eq_measure hσ hv]
  have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hp1); linarith

/-- **Decay and detector noise together**, for a pulse whose spectrum is bounded by `E`. -/
theorem decayed_pulse_decision_floor {A B τ E p : ℝ} {S : ℝ → ℝ} {H P : ℝ → ℂ} {μ₀ σ t : ℝ} {v : NNReal}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hA : 0 ≤ A) (hB : 0 < B) (hτ : 0 < τ) (hSm : Measurable S)
    (hPm : Measurable P) (hPE : ∀ f, 0 < f → ‖P f‖ ≤ E)
    (hS : ∀ f, 0 < f → thermalSensorPSD A B τ f ≤ S f)
    (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hσ : 0 < σ) (hσV : σ = √(coloredVariance S H)) (hv : (v : ℝ) = σ ^ 2) :
    p / 2 + (1 - p) * gaussianQ (E / (2 * √(τ * √(B * (A + B))))) ≤
      avgAssignmentError ((gaussianReal μ₀ v).real (Ioi t))
        ((decayedLaw p (gaussianReal μ₀ v) (gaussianReal (μ₀ + coloredSignal H P) v)).real (Ioi t)ᶜ) :=
  decayedLaw_floor hσ hv hp0 hp1 (pulse_decision_floor hA hB hτ hSm hPm hPE hS hH hσ hσV)

end SKEFTHawking.Detection

namespace SKEFTHawking.Electrothermal.ETFModel

/-- `NEP_J² = 4 k_B T² G x` with `x = 1 / (α ℒ)`. -/
theorem johnsonNEP_sq_eq_alphaTCR (m : ETFModel) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hR : 0 < m.R) (hG : m.G ≠ 0) (hL : 1 + m.loopGain ≠ 0) (hV : m.V ≠ 0) (hd : m.dRdT ≠ 0) :
    m.johnsonNEP kB T ^ 2 = 4 * kB * T ^ 2 * m.G * (1 / (m.alphaTCR T * m.loopGain)) := by
  rw [m.johnsonNEP_sq_eq hR.ne' hG hL (by unfold johnsonCurrentPSD; positivity)]
  unfold alphaTCR loopGain
  field_simp

/-- **Closed form of the energy-resolution limit** of `energy_resolution_floor`: the variance `σ_E²`. -/
theorem resolution_closed_form (m : ETFModel) {kB T γ : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hR : 0 < m.R) (hG : 0 < m.G) (hL : 1 + m.loopGain ≠ 0) (hV : m.V ≠ 0) (hd : m.dRdT ≠ 0) :
    m.C / m.G * √(m.johnsonNEP kB T ^ 2 * (m.phononPSDGamma kB T γ + m.johnsonNEP kB T ^ 2)) =
      4 * kB * T ^ 2 * m.C *
        √(1 / (m.alphaTCR T * m.loopGain) * (γ + 1 / (m.alphaTCR T * m.loopGain))) := by
  rw [m.johnsonNEP_sq_eq_alphaTCR hkB hT hR hG.ne' hL hV hd]
  set x := 1 / (m.alphaTCR T * m.loopGain)
  rw [show 4 * kB * T ^ 2 * m.G * x * (m.phononPSDGamma kB T γ + 4 * kB * T ^ 2 * m.G * x) =
    (4 * kB * T ^ 2 * m.G) ^ 2 * (x * (γ + x)) by unfold phononPSDGamma; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp

end SKEFTHawking.Electrothermal.ETFModel
