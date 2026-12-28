import SKEFTHawking.Electrothermal.EnergyResolution
import SKEFTHawking.Detection.TwoStepReadout

/-!
# Energy resolution of a resistive thermal sensor with a noisy load

A Johnson voltage in the load drives the same circuit as the sensor's own. The difference is that it does
no work directly on the sensor. Referred to input power its density is `L ((1 - ℒ)² + (ω τ)²)`, against
`B (1 + (ω τ)²)` for the sensor.

* `harmonicBalance_load_inputReferred`, `load_inputReferred_sq`: the transfer of the load's voltage.
* `resolution_variance_ge_with_load`: every linear unbiased filter has variance at least
  `τ √((B + L) (A + B + L (1 - ℒ)²))`, and `resolution_with_load_attained`: a non-causal filter reaches it.
* `ETFModel.energy_resolution_floor_with_load`: the bound in terms of the sensor's parameters. This is the
  variance in Irwin and Hilton, *Transition-Edge Sensors* (2005), Eq. (99), for noise factor `ξ = 1`; they
  quote the full width at half maximum.
* `ETFModel.readout_error_floor`, `decayed_deposit_floor_attained_with_load`: the error floor of a readout
  with decay, sensor noise and load noise, and its attainment.
* `ETFModel.InputReferred.energy_resolution_floor`, `ETFModel.InputReferred.readout_error_floor`: the same
  floors with the noise densities given by the balance equations. `ETFModel.exists_inputReferred` shows that
  the equations can be satisfied.

The densities of the thermal link, the sensor and the load are added, so the three sources are taken to be
uncorrelated. The linearized equations with a load voltage are the definition of the model, and
`solvesHarmonicLoadBalance_zero_iff` reduces them to the static circuit at zero frequency.
-/

namespace SKEFTHawking.Electrothermal

open SKEFTHawking.Detection SKEFTHawking.QuantumNetwork MeasureTheory ProbabilityTheory Set

namespace ETFModel

/-- The linearized circuit and heat balance driven by a voltage `v` in the load. -/
structure SolvesHarmonicLoadBalance (m : ETFModel) (ω : ℝ) (z v δI δT : ℂ) : Prop where
  loop : (m.R + z) * δI + (m.V / m.R * m.dRdT : ℝ) * δT = v
  heat : (m.G + Complex.I * ω * m.C) * δT = 2 * m.V * δI + ((m.V / m.R) ^ 2 * m.dRdT : ℝ) * δT

/-- A signal power `p` that drives the same current as a load voltage `v` satisfies
`I₀ (dR/dT) p = -(G - I₀² dR/dT + iωC) v`, for every series impedance. -/
theorem harmonicBalance_load_inputReferred (m : ETFModel) {ω : ℝ} {z p v δI δT δT' : ℂ}
    (hsig : m.SolvesHarmonicBalance ω z p 0 δI δT) (hload : m.SolvesHarmonicLoadBalance ω z v δI δT') :
    ((m.V / m.R * m.dRdT : ℝ) : ℂ) * p =
      -((m.G - ((m.V / m.R) ^ 2 * m.dRdT : ℝ) + Complex.I * ω * m.C) * v) := by
  obtain ⟨h1, h2⟩ := hsig
  obtain ⟨h3, h4⟩ := hload
  push_cast at *
  linear_combination ((m.V / m.R : ℂ) * m.dRdT) * (h4 - h2) +
    (m.G + Complex.I * ω * m.C - (m.V / m.R : ℂ) ^ 2 * m.dRdT) * (h1 - h3)

/-- At zero frequency and real amplitudes the pair is the static one. -/
theorem solvesHarmonicLoadBalance_zero_iff (m : ETFModel) (R_L v δI δT : ℝ) :
    m.SolvesHarmonicLoadBalance 0 R_L v δI δT ↔ m.SolvesCoupledNoiseBalance R_L 0 0 v δI δT := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [zero_add]; exact_mod_cast h1
    · simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at h2
      rw [zero_add, mul_zero, sub_zero]; exact_mod_cast h2
  · rintro ⟨h1, h2⟩
    rw [zero_add] at h1
    rw [zero_add, mul_zero, sub_zero] at h2
    refine ⟨by exact_mod_cast h1, ?_⟩
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]; exact_mod_cast h2

/-- The sensor's Johnson noise referred to input power is not zero for a biased sensor. -/
theorem johnsonNEP_ne_zero (m : ETFModel) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hR : 0 < m.R)
    (hG : 0 < m.G) (hV : m.V ≠ 0) (hd : m.dRdT ≠ 0) (hL : 1 + m.loopGain ≠ 0) :
    m.johnsonNEP kB T ≠ 0 := by
  have hg : m.loopGain ≠ 0 := by unfold loopGain; positivity
  have h := m.johnsonNEP_sq_eq (kB := kB) (T := T) hR.ne' hG.ne' hL
    (by unfold johnsonCurrentPSD; positivity)
  intro h0
  rw [h0] at h
  have : 0 < 4 * kB * T * (m.V ^ 2 / m.R) / m.loopGain ^ 2 := by positivity
  nlinarith

/-- The coefficient `L` of the load's Johnson noise referred to input power, `L ((1 - ℒ)² + (ω τ)²)`. -/
noncomputable def loadNoiseCoeff (m : ETFModel) (kB T_L R_L : ℝ) : ℝ :=
  4 * kB * T_L * R_L * (m.V / m.R) ^ 2 / m.loopGain ^ 2

/-- **Input-referred load noise at frequency `ω`.** -/
theorem load_inputReferred_sq (m : ETFModel) {kB T_L R_L ω : ℝ} {z p v δI δT δT' : ℂ}
    (hR : 0 < m.R) (hG : 0 < m.G) (hV : m.V ≠ 0) (hd : m.dRdT ≠ 0) (hv : v ≠ 0)
    (hsig : m.SolvesHarmonicBalance ω z p 0 δI δT) (hload : m.SolvesHarmonicLoadBalance ω z v δI δT') :
    4 * kB * T_L * R_L * (‖p‖ ^ 2 / ‖v‖ ^ 2) =
      m.loadNoiseCoeff kB T_L R_L * ((1 - m.loopGain) ^ 2 + (ω * (m.C / m.G)) ^ 2) := by
  have h := congrArg (fun x : ℂ => ‖x‖ ^ 2) (m.harmonicBalance_load_inputReferred hsig hload)
  have hg : ‖(m.G - ((m.V / m.R) ^ 2 * m.dRdT : ℝ) + Complex.I * ω * m.C : ℂ)‖ ^ 2 =
      (m.G - (m.V / m.R) ^ 2 * m.dRdT) ^ 2 + (ω * m.C) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.mul_im, Complex.add_im, Complex.sub_im]
    ring
  simp only [norm_neg, norm_mul, mul_pow, hg, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have hvn : ‖v‖ ^ 2 ≠ 0 := by positivity
  have hp : ‖p‖ ^ 2 / ‖v‖ ^ 2 =
      ((m.G - (m.V / m.R) ^ 2 * m.dRdT) ^ 2 + (ω * m.C) ^ 2) / (m.V / m.R * m.dRdT) ^ 2 := by
    have : m.V / m.R * m.dRdT ≠ 0 := by positivity
    rw [div_eq_div_iff hvn (by positivity)]; linarith
  rw [hp]
  unfold loadNoiseCoeff loopGain
  field_simp

/-- At zero frequency the load noise is the one of the static circuit. -/
theorem loadJohnsonNEP_sq_eq_loadNoiseCoeff (m : ETFModel) {kB T_L R_L : ℝ} (hR : m.R ≠ 0) (hG : m.G ≠ 0)
    (hL : 1 + m.loopGain ≠ 0) (hnn : 0 ≤ m.loadJohnsonCurrentPSD kB T_L R_L) :
    m.loadJohnsonNEP kB T_L R_L ^ 2 = m.loadNoiseCoeff kB T_L R_L * (1 - m.loopGain) ^ 2 := by
  rw [m.loadJohnsonNEP_sq_eq hR hG hL hnn]; unfold ETFModel.loadNoiseCoeff; ring

end ETFModel

/-- Load noise only rescales the sensor's spectrum: the sum has the form of a sensor without thermal-link
noise, with other constants. -/
theorem exists_thermalSensorPSD_with_load {A B L τ : ℝ} (c : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hL : 0 ≤ L)
    (hτ : 0 < τ) :
    ∃ P τ' : ℝ, 0 < P ∧ 0 < τ' ∧
      (∀ f, thermalSensorPSD A B τ f + L * (c ^ 2 + (2 * Real.pi * f * τ) ^ 2) = thermalSensorPSD 0 P τ' f) ∧
      τ' * √(P * (0 + P)) = τ * √((B + L) * (A + B + L * c ^ 2)) := by
  have hP : 0 < A + B + L * c ^ 2 := by positivity
  have hQ : 0 < B + L := by linarith
  set P := A + B + L * c ^ 2 with hPd
  set r := √((B + L) / P) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = (B + L) / P := Real.sq_sqrt (by positivity)
  refine ⟨P, τ * r, hP, mul_pos hτ hr0, fun f => ?_, ?_⟩
  · unfold thermalSensorPSD
    have : P * r ^ 2 = B + L := by rw [hr2]; field_simp
    linear_combination -(2 * Real.pi * f * τ) ^ 2 * this - hPd
  · rw [zero_add, Real.sqrt_mul_self hP.le, mul_assoc]
    congr 1
    rw [show (B + L) * P = P ^ 2 * ((B + L) / P) by field_simp, Real.sqrt_mul (sq_nonneg P),
      Real.sqrt_sq hP.le, mul_comm]

/-- **Energy-resolution limit with load noise.** `c = 1 - ℒ`. -/
theorem resolution_variance_ge_with_load {A B L c τ : ℝ} {S : ℝ → ℝ} {H : ℝ → ℂ}
    (hA : 0 ≤ A) (hB : 0 < B) (hL : 0 ≤ L) (hτ : 0 < τ)
    (hS : ∀ f, 0 < f →
      thermalSensorPSD A B τ f + L * (c ^ 2 + (2 * Real.pi * f * τ) ^ 2) ≤ S f)
    (hHm : Measurable H) (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hunbiased : coloredSignal H (fun _ => 1) = 1) :
    τ * √((B + L) * (A + B + L * c ^ 2)) ≤ coloredVariance S H := by
  obtain ⟨P, τ', hP, hτ', hPSD, hval⟩ := exists_thermalSensorPSD_with_load c hA hB hL hτ
  rw [← hval]
  exact resolution_variance_ge_of_psd_ge le_rfl hP hτ' (fun f hf => hPSD f ▸ hS f hf) hHm hH hunbiased

/-- **The limit with load noise is attained** by a non-causal filter. -/
theorem resolution_with_load_attained {A B L c τ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hL : 0 ≤ L) (hτ : 0 < τ) :
    ∃ H : ℝ → ℂ, Measurable H ∧ coloredSignal H (fun _ => 1) = 1 ∧
      IntegrableOn (fun f => ‖H f‖ ^ 2 *
        (thermalSensorPSD A B τ f + L * (c ^ 2 + (2 * Real.pi * f * τ) ^ 2))) (Ioi 0) ∧
      coloredVariance (fun f => thermalSensorPSD A B τ f + L * (c ^ 2 + (2 * Real.pi * f * τ) ^ 2)) H
        = τ * √((B + L) * (A + B + L * c ^ 2)) := by
  obtain ⟨P, τ', hP, hτ', hPSD, hval⟩ := exists_thermalSensorPSD_with_load c hA hB hL hτ
  obtain ⟨H, hm, hi, hu, hvv⟩ := resolution_variance_attained le_rfl hP hτ'
  refine ⟨H, hm, hu, ?_, ?_⟩
  · simp_rw [hPSD]; exact hi
  · rw [← hval, ← hvv]; exact congrArg (coloredVariance · H) (funext hPSD)

/-- **Energy-resolution limit of the sensor with load noise.** The load has resistance `R_L` and
temperature `T_L`. -/
theorem ETFModel.energy_resolution_floor_with_load (m : ETFModel) {kB T γ T_L R_L : ℝ} {S : ℝ → ℝ} {H : ℝ → ℂ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hC : 0 < m.C) (hγ : 0 < γ)
    (hJ : m.johnsonNEP kB T ≠ 0) (hTL : 0 ≤ T_L) (hRL : 0 ≤ R_L)
    (hS : ∀ f, 0 < f → m.phononPSDGamma kB T γ +
      m.johnsonNEP kB T ^ 2 * (1 + (2 * Real.pi * f * (m.C / m.G)) ^ 2) +
      m.loadNoiseCoeff kB T_L R_L * ((1 - m.loopGain) ^ 2 + (2 * Real.pi * f * (m.C / m.G)) ^ 2) ≤ S f)
    (hHm : Measurable H) (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hu : coloredSignal H (fun _ => 1) = 1) :
    m.C / m.G * √((m.johnsonNEP kB T ^ 2 + m.loadNoiseCoeff kB T_L R_L) *
      (m.phononPSDGamma kB T γ + m.johnsonNEP kB T ^ 2 + m.loadNoiseCoeff kB T_L R_L * (1 - m.loopGain) ^ 2))
      ≤ coloredVariance S H :=
  resolution_variance_ge_with_load (m.phononPSDGamma_pos hkB hT hG hγ).le (by positivity)
    (by unfold ETFModel.loadNoiseCoeff; positivity) (div_pos hC hG) hS hHm hH hu

/-- **Decay, sensor noise and load noise together.** For a pulse whose spectrum is bounded by `E`, a linear
filter followed by a threshold has average error at least `p / 2 + (1 - p) Q(E / (2 σ_E))`, where `σ_E²` is
the energy-resolution limit with load noise. -/
theorem decayed_pulse_decision_floor_with_load {A B L c τ E p : ℝ} {S : ℝ → ℝ} {H P : ℝ → ℂ} {μ₀ σ t : ℝ}
    {v : NNReal} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hA : 0 ≤ A) (hB : 0 < B) (hL : 0 ≤ L) (hτ : 0 < τ)
    (hSm : Measurable S) (hPm : Measurable P) (hPE : ∀ f, 0 < f → ‖P f‖ ≤ E)
    (hS : ∀ f, 0 < f →
      thermalSensorPSD A B τ f + L * (c ^ 2 + (2 * Real.pi * f * τ) ^ 2) ≤ S f)
    (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hσ : 0 < σ) (hσV : σ = √(coloredVariance S H)) (hv : (v : ℝ) = σ ^ 2) :
    p / 2 + (1 - p) * gaussianQ (E / (2 * √(τ * √((B + L) * (A + B + L * c ^ 2))))) ≤
      avgAssignmentError ((gaussianReal μ₀ v).real (Ioi t))
        ((decayedLaw p (gaussianReal μ₀ v) (gaussianReal (μ₀ + coloredSignal H P) v)).real (Ioi t)ᶜ) := by
  obtain ⟨Q, τ', hQ, hτ', hPSD, hval⟩ := exists_thermalSensorPSD_with_load c hA hB hL hτ
  rw [← hval]
  exact decayed_pulse_decision_floor hp0 hp1 le_rfl hQ hτ' hSm hPm hPE (fun f hf => hPSD f ▸ hS f hf)
    hH hσ hσV hv

/-- **The combined floor is attained** for an instantaneous deposit of energy `E`, by a non-causal filter. -/
theorem decayed_deposit_floor_attained_with_load {A B L τ E p μ₀ : ℝ} (c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 < B) (hL : 0 ≤ L) (hτ : 0 < τ) (hE : 0 ≤ E) :
    ∃ (H : ℝ → ℂ) (σ t : ℝ) (v : NNReal),
      IntegrableOn (fun f => ‖H f‖ ^ 2 *
        (thermalSensorPSD A B τ f + L * (c ^ 2 + (2 * Real.pi * f * τ) ^ 2))) (Ioi 0) ∧ 0 < σ ∧
      σ = √(coloredVariance (fun f => thermalSensorPSD A B τ f + L * (c ^ 2 + (2 * Real.pi * f * τ) ^ 2)) H) ∧
      (v : ℝ) = σ ^ 2 ∧
      avgAssignmentError ((gaussianReal μ₀ v).real (Ioi t))
        ((decayedLaw p (gaussianReal μ₀ v)
          (gaussianReal (μ₀ + coloredSignal H (fun _ => (E : ℂ))) v)).real (Ioi t)ᶜ) =
        p / 2 + (1 - p) * gaussianQ (E / (2 * √(τ * √((B + L) * (A + B + L * c ^ 2))))) := by
  obtain ⟨Q, τ', hQ, hτ', hPSD, hval⟩ := exists_thermalSensorPSD_with_load c hA hB hL hτ
  obtain ⟨H, σ, t, hi, hσ, hσV, -, he⟩ := deposit_decision_floor_attained (μ₀ := μ₀) le_rfl hQ hτ' hE
  obtain ⟨v, hv⟩ : ∃ v : NNReal, (v : ℝ) = σ ^ 2 := ⟨⟨σ ^ 2, sq_nonneg σ⟩, rfl⟩
  have hv0 : v ≠ 0 := by
    intro h; rw [h, NNReal.coe_zero] at hv; exact (pow_pos hσ 2).ne hv
  refine ⟨H, σ, t, v, ?_, hσ, ?_, hv, ?_⟩
  · simp_rw [hPSD]; exact hi
  · rw [hσV]; exact congrArg (fun S => √(coloredVariance S H)) (funext hPSD).symm
  · have := nullSingletonClass_gaussianReal (μ := μ₀ + coloredSignal H (fun _ => (E : ℂ))) hv0
    rw [avgError_decayedLaw hp0 hp1 _ _ measurableSet_Ioi, compl_Ioi,
      measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal (μ₀ + coloredSignal H (fun _ => (E : ℂ))) _)).symm,
      thrErr0_eq_measure hσ hv, thrErr1_eq_measure hσ hv, he, hval]

/-- The floor with decay, sensor noise and load noise, in the parameters of the device. -/
theorem ETFModel.readout_error_floor (m : ETFModel) {kB T γ T_L R_L E p : ℝ} {S : ℝ → ℝ} {H P : ℝ → ℂ}
    {μ₀ σ t : ℝ} {v : NNReal} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hC : 0 < m.C) (hγ : 0 < γ)
    (hJ : m.johnsonNEP kB T ≠ 0) (hTL : 0 ≤ T_L) (hRL : 0 ≤ R_L)
    (hSm : Measurable S) (hPm : Measurable P) (hPE : ∀ f, 0 < f → ‖P f‖ ≤ E)
    (hS : ∀ f, 0 < f → m.phononPSDGamma kB T γ +
      m.johnsonNEP kB T ^ 2 * (1 + (2 * Real.pi * f * (m.C / m.G)) ^ 2) +
      m.loadNoiseCoeff kB T_L R_L * ((1 - m.loopGain) ^ 2 + (2 * Real.pi * f * (m.C / m.G)) ^ 2) ≤ S f)
    (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hσ : 0 < σ) (hσV : σ = √(coloredVariance S H)) (hv : (v : ℝ) = σ ^ 2) :
    p / 2 + (1 - p) * gaussianQ (E / (2 * √(m.C / m.G *
      √((m.johnsonNEP kB T ^ 2 + m.loadNoiseCoeff kB T_L R_L) * (m.phononPSDGamma kB T γ +
        m.johnsonNEP kB T ^ 2 + m.loadNoiseCoeff kB T_L R_L * (1 - m.loopGain) ^ 2))))) ≤
      avgAssignmentError ((gaussianReal μ₀ v).real (Ioi t))
        ((decayedLaw p (gaussianReal μ₀ v) (gaussianReal (μ₀ + coloredSignal H P) v)).real (Ioi t)ᶜ) :=
  decayed_pulse_decision_floor_with_load hp0 hp1 (m.phononPSDGamma_pos hkB hT hG hγ).le (by positivity)
    (by unfold ETFModel.loadNoiseCoeff; positivity) (div_pos hC hG) hSm hPm hPE hS hH hσ hσV hv

namespace ETFModel

/-- Signal powers `pJ` and `pL` that drive the same current as a unit voltage in the sensor and in the
load, at every frequency `f > 0` and for the series impedance `z`. -/
structure InputReferred (m : ETFModel) (z pJ pL : ℝ → ℂ) : Prop where
  sensor : ∀ f, 0 < f → ∃ δI δT δT', m.SolvesHarmonicBalance (2 * Real.pi * f) (z f) (pJ f) 0 δI δT ∧
    m.SolvesHarmonicBalance (2 * Real.pi * f) (z f) 0 1 δI δT'
  load : ∀ f, 0 < f → ∃ δI δT δT', m.SolvesHarmonicBalance (2 * Real.pi * f) (z f) (pL f) 0 δI δT ∧
    m.SolvesHarmonicLoadBalance (2 * Real.pi * f) (z f) 1 δI δT'

/-- For a resistance in series such powers exist. -/
theorem exists_inputReferred (m : ETFModel) {R_L : ℝ} (hR : 0 < m.R) (hC : 0 < m.C) (hV : m.V ≠ 0)
    (hd : m.dRdT ≠ 0) (hRL : 0 ≤ R_L) : ∃ pJ pL : ℝ → ℂ, m.InputReferred (fun _ => R_L) pJ pL := by
  have hg : ((m.V / m.R * m.dRdT : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (div_ne_zero hV hR.ne') hd
  -- the determinant of the balance equations has a positive imaginary part
  have hD : ∀ f : ℝ, 0 < f → ((m.G + Complex.I * (2 * Real.pi * f : ℝ) * m.C -
      ((m.V / m.R) ^ 2 * m.dRdT : ℝ)) * (m.R + R_L) + 2 * m.V * (m.V / m.R * m.dRdT : ℝ) : ℂ) ≠ 0 := by
    intro f hf h
    have h' := congrArg Complex.im h
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im,
      Complex.re_ofNat, Complex.im_ofNat] at h'
    have : 0 < 2 * Real.pi * f * m.C * (m.R + R_L) := by positivity
    ring_nf at h' this
    linarith
  -- a signal power exists for every current
  have hsig : ∀ (ω : ℝ) (δI : ℂ), ∃ p δT, m.SolvesHarmonicBalance ω R_L p 0 δI δT := fun ω δI =>
    ⟨(m.G + Complex.I * ω * m.C) * (-((m.R + R_L) * δI) / (m.V / m.R * m.dRdT : ℝ)) - 2 * m.V * δI -
      ((m.V / m.R) ^ 2 * m.dRdT : ℝ) * (-((m.R + R_L) * δI) / (m.V / m.R * m.dRdT : ℝ)),
      -((m.R + R_L) * δI) / (m.V / m.R * m.dRdT : ℝ),
      by rw [mul_div_cancel₀ _ hg]; ring, by ring⟩
  -- the response to a voltage `1` in the loop and a heat input `q`
  have hsol : ∀ f : ℝ, 0 < f → ∀ q : ℂ, ∃ δI δT : ℂ,
      (m.R + R_L) * δI + (m.V / m.R * m.dRdT : ℝ) * δT = 1 ∧
      (m.G + Complex.I * (2 * Real.pi * f : ℝ) * m.C) * δT =
        2 * m.V * δI + ((m.V / m.R) ^ 2 * m.dRdT : ℝ) * δT + q := by
    intro f hf q
    have h := hD f hf
    set K : ℂ := m.G + Complex.I * (2 * Real.pi * f : ℝ) * m.C - ((m.V / m.R) ^ 2 * m.dRdT : ℝ) with hK
    set g : ℂ := ((m.V / m.R * m.dRdT : ℝ) : ℂ)
    set D : ℂ := K * (m.R + R_L) + 2 * m.V * g
    have hKe : (m.G + Complex.I * (2 * Real.pi * f : ℝ) * m.C : ℂ) =
      K + ((m.V / m.R) ^ 2 * m.dRdT : ℝ) := by rw [hK]; ring
    refine ⟨(K - g * q) / D, (2 * m.V + (m.R + R_L) * q) / D, ?_, ?_⟩
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq h]; ring
    · rw [hKe, add_mul, ← sub_eq_zero]
      have : (K * (2 * m.V + (m.R + R_L) * q) - 2 * m.V * (K - g * q)) / D = q := by
        rw [div_eq_iff h]; ring
      linear_combination this
  choose! IJ TJ hJ1 hJ2 using fun f (hf : 0 < f) => hsol f hf (-(m.V / m.R : ℝ))
  choose! IL TL hL1 hL2 using fun f (hf : 0 < f) => hsol f hf 0
  choose pJ TJ' hpJ using fun f : ℝ => hsig (2 * Real.pi * f) (IJ f)
  choose pL TL' hpL using fun f : ℝ => hsig (2 * Real.pi * f) (IL f)
  exact ⟨pJ, pL, ⟨fun f hf => ⟨_, _, _, hpJ f, ⟨hJ1 f hf, by rw [hJ2 f hf]; ring⟩⟩,
    fun f hf => ⟨_, _, _, hpL f, ⟨hL1 f hf, by rw [hL2 f hf]; ring⟩⟩⟩⟩

/-- The noise densities that follow from the balance equations have the form used in the floors. -/
theorem InputReferred.density_eq {m : ETFModel} {z pJ pL : ℝ → ℂ} (h : m.InputReferred z pJ pL)
    {kB T T_L R_L f : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hR : 0 < m.R) (hG : 0 < m.G) (hV : m.V ≠ 0)
    (hd : m.dRdT ≠ 0) (hL : 1 + m.loopGain ≠ 0) (hf : 0 < f) :
    4 * kB * T * m.R * ‖pJ f‖ ^ 2 + 4 * kB * T_L * R_L * ‖pL f‖ ^ 2 =
      m.johnsonNEP kB T ^ 2 * (1 + (2 * Real.pi * f * (m.C / m.G)) ^ 2) +
      m.loadNoiseCoeff kB T_L R_L * ((1 - m.loopGain) ^ 2 + (2 * Real.pi * f * (m.C / m.G)) ^ 2) := by
  obtain ⟨_, _, _, h1, h2⟩ := h.sensor f hf
  obtain ⟨_, _, _, h3, h4⟩ := h.load f hf
  have a := m.johnson_inputReferred_sq hkB hT hR hG hV hd hL one_ne_zero h1 h2
  have b := m.load_inputReferred_sq (kB := kB) (T_L := T_L) (R_L := R_L) hR hG hV hd one_ne_zero h3 h4
  simp only [norm_one, one_pow, div_one] at a b
  rw [a, b]

/-- **The resolution limit, from the circuit and heat-balance equations.** The noise density is at least
the thermal-link noise plus the Johnson noise of the sensor and of the load, each referred to input power
through the balance equations. -/
theorem InputReferred.energy_resolution_floor {m : ETFModel} {z pJ pL : ℝ → ℂ}
    (h : m.InputReferred z pJ pL) {kB T γ T_L R_L : ℝ} {S : ℝ → ℝ} {H : ℝ → ℂ}
    (hkB : 0 < kB) (hT : 0 < T) (hR : 0 < m.R) (hG : 0 < m.G) (hC : 0 < m.C) (hV : m.V ≠ 0)
    (hd : m.dRdT ≠ 0) (hL : 1 + m.loopGain ≠ 0) (hγ : 0 < γ) (hTL : 0 ≤ T_L) (hRL : 0 ≤ R_L)
    (hS : ∀ f, 0 < f → m.phononPSDGamma kB T γ + 4 * kB * T * m.R * ‖pJ f‖ ^ 2 +
      4 * kB * T_L * R_L * ‖pL f‖ ^ 2 ≤ S f)
    (hHm : Measurable H) (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hu : coloredSignal H (fun _ => 1) = 1) :
    m.C / m.G * √((m.johnsonNEP kB T ^ 2 + m.loadNoiseCoeff kB T_L R_L) * (m.phononPSDGamma kB T γ +
      m.johnsonNEP kB T ^ 2 + m.loadNoiseCoeff kB T_L R_L * (1 - m.loopGain) ^ 2)) ≤ coloredVariance S H :=
  m.energy_resolution_floor_with_load hkB hT hG hC hγ (m.johnsonNEP_ne_zero hkB hT hR hG hV hd hL) hTL hRL
    (fun f hf => by
      have := h.density_eq (T_L := T_L) (R_L := R_L) hkB hT hR hG hV hd hL hf
      linarith [hS f hf]) hHm hH hu

/-- **The readout floor, from the circuit and heat-balance equations.** -/
theorem InputReferred.readout_error_floor {m : ETFModel} {z pJ pL : ℝ → ℂ}
    (h : m.InputReferred z pJ pL) {kB T γ T_L R_L E p : ℝ} {S : ℝ → ℝ} {H P : ℝ → ℂ}
    {μ₀ σ t : ℝ} {v : NNReal} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hkB : 0 < kB) (hT : 0 < T) (hR : 0 < m.R) (hG : 0 < m.G) (hC : 0 < m.C) (hV : m.V ≠ 0)
    (hd : m.dRdT ≠ 0) (hL : 1 + m.loopGain ≠ 0) (hγ : 0 < γ) (hTL : 0 ≤ T_L) (hRL : 0 ≤ R_L)
    (hSm : Measurable S) (hPm : Measurable P) (hPE : ∀ f, 0 < f → ‖P f‖ ≤ E)
    (hS : ∀ f, 0 < f → m.phononPSDGamma kB T γ + 4 * kB * T * m.R * ‖pJ f‖ ^ 2 +
      4 * kB * T_L * R_L * ‖pL f‖ ^ 2 ≤ S f)
    (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hσ : 0 < σ) (hσV : σ = √(coloredVariance S H)) (hv : (v : ℝ) = σ ^ 2) :
    p / 2 + (1 - p) * gaussianQ (E / (2 * √(m.C / m.G *
      √((m.johnsonNEP kB T ^ 2 + m.loadNoiseCoeff kB T_L R_L) * (m.phononPSDGamma kB T γ +
        m.johnsonNEP kB T ^ 2 + m.loadNoiseCoeff kB T_L R_L * (1 - m.loopGain) ^ 2))))) ≤
      avgAssignmentError ((gaussianReal μ₀ v).real (Ioi t))
        ((decayedLaw p (gaussianReal μ₀ v) (gaussianReal (μ₀ + coloredSignal H P) v)).real (Ioi t)ᶜ) :=
  m.readout_error_floor hp0 hp1 hkB hT hG hC hγ (m.johnsonNEP_ne_zero hkB hT hR hG hV hd hL) hTL hRL hSm hPm
    hPE (fun f hf => by
      have := h.density_eq (T_L := T_L) (R_L := R_L) hkB hT hR hG hV hd hL hf
      linarith [hS f hf]) hH hσ hσV hv

end ETFModel

end SKEFTHawking.Electrothermal
