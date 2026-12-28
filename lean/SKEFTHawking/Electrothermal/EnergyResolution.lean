import SKEFTHawking.Electrothermal.GeneralLinkFloors
import SKEFTHawking.Detection.ColoredMatchedFilter

/-!
# Energy-resolution limit of a bolometer from its own parameters

* `harmonicBalance_inputReferred`: at angular frequency `ω`, the input power that drives the same
  current as the sensor's Johnson voltage is larger than that voltage by a factor proportional to
  `G + iωC`. It does not depend on the series impedance.
* `johnson_inputReferred_sq`: the sensor's Johnson noise referred to input power therefore has density
  `NEP_J² (1 + (ω C / G)²)`, with `NEP_J` its zero-frequency value.
* `energy_resolution_floor`: every linear filter that returns the energy of an instantaneous deposit
  without bias has variance at least `τ √(NEP_J² (S_ph + NEP_J²))`, with `S_ph` the thermal-link noise
  and `τ = C / G`.

This is the small-signal limit of Irwin and Hilton, *Transition-Edge Sensors* (2005), for noise factor
`ξ = 1`. A current-dependent resistance raises the Johnson noise (`ξ ≥ 1`), so the limit remains a lower
bound when `dRdT` is the slope at constant current. The linearized equations at frequency `ω` are the
definition of the model.
-/

namespace SKEFTHawking.Electrothermal

open SKEFTHawking.Detection MeasureTheory Set

namespace ETFModel

/-- **The linearized circuit and heat balance at angular frequency `ω`**, for complex amplitudes. `z` is
the impedance in series with the sensor, `p` the absorbed signal power and `v` the sensor's Johnson
voltage. At `ω = 0` with real `z` this is `SolvesCoupledNoiseBalance` without load noise. -/
structure SolvesHarmonicBalance (m : ETFModel) (ω : ℝ) (z p v δI δT : ℂ) : Prop where
  loop : (m.R + z) * δI + (m.V / m.R * m.dRdT : ℝ) * δT = v
  heat : (m.G + Complex.I * ω * m.C) * δT
    = p + 2 * m.V * δI + ((m.V / m.R) ^ 2 * m.dRdT : ℝ) * δT - (m.V / m.R : ℝ) * v

/-- At zero frequency and real amplitudes the pair is the static one. -/
theorem solvesHarmonicBalance_zero_iff (m : ETFModel) (R_L p v δI δT : ℝ) :
    m.SolvesHarmonicBalance 0 R_L p v δI δT ↔ m.SolvesCoupledNoiseBalance R_L p v 0 δI δT := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [add_zero]; exact_mod_cast h1
    · simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at h2; exact_mod_cast h2
  · rintro ⟨h1, h2⟩
    rw [add_zero] at h1
    refine ⟨by exact_mod_cast h1, ?_⟩
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]; exact_mod_cast h2

/-- **Referring the sensor's Johnson voltage to input power.** If a signal power `p` and a Johnson
voltage `v` drive the same current, then `I₀ (dR/dT) p = -(G + iωC) v` for every series impedance. -/
theorem harmonicBalance_inputReferred (m : ETFModel) {ω : ℝ} {z p v δI δT δT' : ℂ}
    (hsig : m.SolvesHarmonicBalance ω z p 0 δI δT) (hnoise : m.SolvesHarmonicBalance ω z 0 v δI δT') :
    ((m.V / m.R * m.dRdT : ℝ) : ℂ) * p = -((m.G + Complex.I * ω * m.C) * v) := by
  obtain ⟨h1, h2⟩ := hsig
  obtain ⟨h3, h4⟩ := hnoise
  push_cast at *
  linear_combination ((m.V / m.R : ℂ) * m.dRdT) * (h4 - h2) +
    (m.G + Complex.I * ω * m.C - (m.V / m.R : ℂ) ^ 2 * m.dRdT) * (h1 - h3)

/-- **Input-referred Johnson noise at frequency `ω`.** With voltage density `4 k_B T R`, the power
density `4 k_B T R · |p|² / |v|²` equals `NEP_J² (1 + (ω C / G)²)`. -/
theorem johnson_inputReferred_sq (m : ETFModel) {kB T ω : ℝ} {z p v δI δT δT' : ℂ}
    (hkB : 0 < kB) (hT : 0 < T) (hR : 0 < m.R) (hG : 0 < m.G) (hV : m.V ≠ 0) (hd : m.dRdT ≠ 0)
    (hL : 1 + m.loopGain ≠ 0) (hv : v ≠ 0)
    (hsig : m.SolvesHarmonicBalance ω z p 0 δI δT) (hnoise : m.SolvesHarmonicBalance ω z 0 v δI δT') :
    4 * kB * T * m.R * (‖p‖ ^ 2 / ‖v‖ ^ 2) =
      m.johnsonNEP kB T ^ 2 * (1 + (ω * (m.C / m.G)) ^ 2) := by
  have h := congrArg (fun x : ℂ => ‖x‖ ^ 2) (m.harmonicBalance_inputReferred hsig hnoise)
  have hg : ‖(m.G + Complex.I * ω * m.C : ℂ)‖ ^ 2 = m.G ^ 2 + (ω * m.C) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  simp only [norm_neg, norm_mul, mul_pow, hg, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have hvn : ‖v‖ ^ 2 ≠ 0 := by positivity
  have hp : ‖p‖ ^ 2 / ‖v‖ ^ 2 = (m.G ^ 2 + (ω * m.C) ^ 2) / (m.V / m.R * m.dRdT) ^ 2 := by
    have : m.V / m.R * m.dRdT ≠ 0 := by positivity
    rw [div_eq_div_iff hvn (by positivity)]; linarith
  rw [hp, m.johnsonNEP_sq_eq hR.ne' hG.ne' hL (by unfold johnsonCurrentPSD; positivity)]
  unfold loopGain
  field_simp

/-- **Energy-resolution limit.** If the input-referred noise density `S` is at least the thermal-link
noise plus the sensor's Johnson noise of `johnson_inputReferred_sq`, then every linear filter that
returns the energy of an instantaneous deposit without bias has at least the stated variance. -/
theorem energy_resolution_floor (m : ETFModel) {kB T γ : ℝ} {S : ℝ → ℝ} {H : ℝ → ℂ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hC : 0 < m.C) (hγ : 0 < γ)
    (hJ : m.johnsonNEP kB T ≠ 0)
    (hS : ∀ f, 0 < f → m.phononPSDGamma kB T γ +
      m.johnsonNEP kB T ^ 2 * (1 + (2 * Real.pi * f * (m.C / m.G)) ^ 2) ≤ S f)
    (hHm : Measurable H) (hH : IntegrableOn (fun f => ‖H f‖ ^ 2 * S f) (Ioi 0))
    (hunbiased : coloredSignal H (fun _ => 1) = 1) :
    m.C / m.G * √(m.johnsonNEP kB T ^ 2 * (m.phononPSDGamma kB T γ + m.johnsonNEP kB T ^ 2)) ≤
      coloredVariance S H :=
  resolution_variance_ge_of_psd_ge (m.phononPSDGamma_pos hkB hT hG hγ).le (by positivity)
    (div_pos hC hG) hS hHm hH hunbiased

end ETFModel

end SKEFTHawking.Electrothermal
