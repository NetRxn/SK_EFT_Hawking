import SKEFTHawking.GrapheneNoiseFormula
import SKEFTHawking.QuantumNetwork.QuantumFDTFloor

/-!
# Canonical and scattered noise for one bosonic output mode

We compare the positive-frequency value of one two-sided symmetrized PSD. Its vacuum
calibration is `C = E σ`, where `E = ℏω` and `σ = Re σ(ω)`. The equilibrium observable is
twice the conductance times the canonical oscillator mean energy. On the scattering side the
same calibration multiplies twice the symmetrized second moment. This fixes the factor of two
before comparing the routes (Clerk et al., Rev. Mod. Phys. 82, 1155 (2010), §II).

The model assumes independent input vacua, a bosonic Bogoliubov normalization, a thermal
ratio of squared amplitudes, and a passive loss port in its vacuum. Only the outgoing
single-mode moments are compared. Multichannel current vertices, the geometry that determines
the ratio and transmission, and the identification of a graphene detector require further input.

`E` is in joules and `T` in kelvin, because the SI Boltzmann constant is used. The
equilibrium identities hold for any real `σ`. For `σ ≥ 0` the error from the classical
two-sided PSD `2 k_B T σ` lies between zero and `E² σ / (6 k_B T)` at positive energy
and temperature. The ratio bound requires `σ > 0`.
-/

namespace SKEFTHawking.GrapheneSingleModeNoise

open SKEFTHawking.QuantumNetwork SKEFTHawking.GrapheneNoiseFormula

noncomputable section

-- The SI Boltzmann constant, as in `QuantumFDTFloor`.
local notation "kB_SI" => boltzmannConstant LTMCTUnitChoices.SI

/-- Geometric ratio of adjacent oscillator Boltzmann weights at the specified temperature. -/
def boltzmannRatio (E : ℝ) (T : Temperature) : ℝ := Real.exp (-((T.β kB_SI : ℝ) * E))

/-- Planck occupation in the geometric-ratio convention. -/
def planckOccupation (E : ℝ) (T : Temperature) : ℝ :=
  boltzmannRatio E T / (1 - boltzmannRatio E T)

/-- Calibration of the oscillator's canonical mean energy as a full, symmetrized PSD.
The factor `2 * σ` is the assumed two-sided FDT calibration. -/
def thermalPSD (E σ : ℝ) (T : Temperature) : ℝ := 2 * σ * (qhoEnsemble E).meanEnergy kB_SI T

/-- The one-sided density `quantumJohnsonPSD` is twice the two-sided density `thermalPSD`. -/
theorem quantumJohnsonPSD_eq_two_mul_thermalPSD (E σ : ℝ) (T : Temperature) :
    quantumJohnsonPSD E σ T = 2 * thermalPSD E σ T := by
  unfold quantumJohnsonPSD thermalPSD
  ring

private theorem coth_half {x : ℝ} (hx : 0 < x) :
    Real.cosh (x / 2) / Real.sinh (x / 2) = 1 + 2 * (Real.exp (-x) / (1 - Real.exp (-x))) := by
  have hq : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : 0 < Real.sinh (x / 2) := by
    rw [Real.sinh_eq]
    have := Real.exp_lt_exp.mpr (show -(x / 2) < x / 2 by linarith)
    linarith
  have hcross : Real.exp (-x) * (Real.cosh (x / 2) + Real.sinh (x / 2)) =
      Real.cosh (x / 2) - Real.sinh (x / 2) := by
    rw [Real.cosh_add_sinh, Real.cosh_sub_sinh, ← Real.exp_add]
    congr 1
    ring
  field_simp [hs.ne', (sub_pos.mpr hq).ne']
  linarith only [hcross]

/-- For `E > 0` and `T > 0`, the canonical ensemble computation gives the vacuum
term plus the Planck excess. `σ` may be any real number. -/
theorem thermalPSD_eq_planck {E : ℝ} (σ : ℝ) {T : Temperature} (hE : 0 < E) (hT : 0 < T.val) :
    thermalPSD E σ T = E * σ * (1 + 2 * planckOccupation E T) := by
  rw [thermalPSD, qho_meanEnergy hE hT, coth_half (mul_pos (Temperature.beta_pos kB_SI T hT) hE)]
  unfold planckOccupation boltzmannRatio
  ring

/-- Absolute error of the full two-sided equilibrium PSD relative to its classical
term. The bound also covers zero conductance. -/
theorem thermalPSD_error_bounds {E σ : ℝ} {T : Temperature}
    (hE : 0 < E) (hT : 0 < T.val) (hσ : 0 ≤ σ) :
    0 ≤ thermalPSD E σ T - 2 * ((kB_SI : ℝ) * T.toReal) * σ ∧
      thermalPSD E σ T - 2 * ((kB_SI : ℝ) * T.toReal) * σ ≤
        E ^ 2 * σ / (6 * ((kB_SI : ℝ) * T.toReal)) := by
  let K := (kB_SI : ℝ) * T.toReal
  have hK : 0 < K := mul_pos (BoltzmannConstant.val_pos _) (NNReal.coe_pos.mpr hT)
  let x := E / (2 * K)
  have hx : 0 < x := by unfold x; positivity
  have harg : (T.β kB_SI : ℝ) * E / 2 = x := by
    rw [Temperature.β_toReal]
    change 1 / K * E / 2 = E / (2 * K)
    ring
  have hfactor : thermalPSD E σ T - 2 * K * σ =
      2 * K * σ * (x * Real.cosh x / Real.sinh x - 1) := by
    rw [thermalPSD, qho_meanEnergy hE hT, harg,
      show E / 2 = K * x by unfold x; field_simp]
    ring
  rw [hfactor]
  obtain ⟨hl, hu⟩ := mul_coth_bounds hx
  have hc : 0 ≤ 2 * K * σ := by positivity
  refine ⟨mul_nonneg hc (sub_nonneg.mpr hl), ?_⟩
  calc
    _ ≤ 2 * K * σ * (x ^ 2 / 3) := mul_le_mul_of_nonneg_left (by linarith only [hu]) hc
    _ = E ^ 2 * σ / (6 * K) := by unfold x; field_simp; ring

/-- The full two-sided PSD divided by its classical reference, for positive conductance. -/
theorem thermalPSD_ratio_bounds {E σ : ℝ} {T : Temperature}
    (hE : 0 < E) (hT : 0 < T.val) (hσ : 0 < σ) :
    1 ≤ thermalPSD E σ T / (2 * ((kB_SI : ℝ) * T.toReal) * σ) ∧
      thermalPSD E σ T / (2 * ((kB_SI : ℝ) * T.toReal) * σ) ≤
        1 + (E / (2 * ((kB_SI : ℝ) * T.toReal))) ^ 2 / 3 := by
  have hK : 0 < (kB_SI : ℝ) * T.toReal :=
    mul_pos (BoltzmannConstant.val_pos _) (NNReal.coe_pos.mpr hT)
  obtain ⟨hl, hu⟩ := thermalPSD_error_bounds hE hT hσ.le
  generalize (kB_SI : ℝ) * T.toReal = K at hK hl hu ⊢
  have hc : 0 < 2 * K * σ := by positivity
  refine ⟨(one_le_div hc).mpr (sub_nonneg.mp hl), (div_le_iff₀ hc).mpr ?_⟩
  rw [add_mul, one_mul, add_comm]
  apply sub_le_iff_le_add.mp
  exact hu.trans_eq (by field_simp; ring)

open Filter Topology in
/-- At fixed positive energy, the difference from the classical term tends to zero
as temperature increases without bound. The classical term grows for positive conductance. -/
theorem tendsto_thermalPSD_error_atTop {E σ : ℝ} (hE : 0 < E) (hσ : 0 ≤ σ) :
    Tendsto (fun T : Temperature ↦ thermalPSD E σ T - 2 * ((kB_SI : ℝ) * T.toReal) * σ)
      (comap Temperature.toReal atTop) (𝓝 0) := by
  have ht : Tendsto Temperature.toReal (comap Temperature.toReal atTop) atTop := tendsto_comap
  have hK := ht.const_mul_atTop (BoltzmannConstant.val_pos kB_SI)
  have hu := (hK.const_mul_atTop (by norm_num : (0 : ℝ) < 6)).const_div_atTop (E ^ 2 * σ)
  have hp := ht.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hp] with T hT using (thermalPSD_error_bounds hE (NNReal.coe_pos.mp hT) hσ).1
  · filter_upwards [hp] with T hT using (thermalPSD_error_bounds hE (NNReal.coe_pos.mp hT) hσ).2

/-- Coefficients of a linear bosonic mode operator on `n` independent vacuum input modes. -/
structure LinearMode (n : ℕ) where
  ann : Fin n → ℂ
  cre : Fin n → ℂ

/-- Vacuum moment ⟨b† b⟩ = ‖b|0⟩‖². The creation coefficients are the amplitudes
of the orthonormal one-particle states, and all annihilators kill the vacuum. This is
a definition. No Fock space is constructed. -/
def normalMoment {n : ℕ} (b : LinearMode n) : ℝ := ∑ i, Complex.normSq (b.cre i)

/-- Vacuum moment ⟨b b†⟩ = ‖b†|0⟩‖². Adjoint exchanges the coefficient families,
and conjugation preserves each squared modulus. This is a definition. No Fock space is
constructed. -/
def antiNormalMoment {n : ℕ} (b : LinearMode n) : ℝ := ∑ i, Complex.normSq (b.ann i)

/-- Twice the symmetrized moment, calibrated so that a bare vacuum mode has PSD `C`. -/
def modePSD {n : ℕ} (C : ℝ) (b : LinearMode n) : ℝ :=
  C * (antiNormalMoment b + normalMoment b)

/-- The outgoing mode `α a + β b†` of a two-mode Bogoliubov transformation. -/
def bogoliubov (α β : ℂ) : LinearMode 2 := ⟨![α, 0], ![0, β]⟩

/-- Add an independent vacuum loss port `e` and return the receiver mode `t b + r e`. -/
def receive {n : ℕ} (t r : ℂ) (b : LinearMode n) : LinearMode (n + 1) where
  ann := Fin.cons r (fun i ↦ t * b.ann i)
  cre := Fin.cons 0 (fun i ↦ t * b.cre i)

/-- The ordered source moments sample different vacuum input modes. -/
theorem bogoliubov_moments (α β : ℂ) :
    normalMoment (bogoliubov α β) = Complex.normSq β ∧
    antiNormalMoment (bogoliubov α β) = Complex.normSq α := by
  simp [normalMoment, antiNormalMoment, bogoliubov, Fin.sum_univ_succ]

/-- The loss-port vacuum contributes to the antinormal contraction and has zero occupation. -/
theorem receiver_moments {n : ℕ} (t r : ℂ) (b : LinearMode n) :
    normalMoment (receive t r b) = Complex.normSq t * normalMoment b ∧
    antiNormalMoment (receive t r b) =
      Complex.normSq r + Complex.normSq t * antiNormalMoment b := by
  simp [normalMoment, antiNormalMoment, receive, Fin.sum_univ_succ, Finset.mul_sum]

/-- Source commutator and passive receiver normalization at the level of complex amplitudes. -/
structure Channel where
  α : ℂ
  β : ℂ
  t : ℂ
  r : ℂ
  sourceCCR : Complex.normSq α - Complex.normSq β = 1
  passive : Complex.normSq t + Complex.normSq r = 1

/-- Power transmission Γ = |t|². -/
def Channel.transmission (s : Channel) : ℝ := Complex.normSq s.t

/-- The detected mode after both amplitude transformations. -/
def Channel.output (s : Channel) : LinearMode 3 := receive s.t s.r (bogoliubov s.α s.β)

/-- The channel premises can be realized at every positive oscillator energy and temperature,
for every passive transmission, including a closed receiver. -/
theorem exists_thermal_channel {E Γ : ℝ} {T : Temperature} (hE : 0 < E) (hT : 0 < T.val)
    (hΓ : 0 ≤ Γ) (hΓ' : Γ ≤ 1) : ∃ s : Channel, s.transmission = Γ ∧
    Complex.normSq s.β / Complex.normSq s.α = boltzmannRatio E T := by
  let q := boltzmannRatio E T
  have hq : q < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (Temperature.beta_pos kB_SI T hT) hE))
  have hd := sub_pos.mpr hq
  let n := q / (1 - q)
  have hn : 0 ≤ n := div_nonneg (Real.exp_nonneg _) hd.le
  have hbalance : n * (1 - q) = q := div_mul_cancel₀ q hd.ne'
  have hpower (x : ℝ) (hx : 0 ≤ x) : Complex.normSq (Real.sqrt x : ℂ) = x := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt hx]
  let s : Channel := {
    α := Real.sqrt (1 + n), β := Real.sqrt n, t := Real.sqrt Γ, r := Real.sqrt (1 - Γ)
    sourceCCR := by rw [hpower _ (by linarith), hpower _ hn]; ring
    passive := by rw [hpower _ hΓ, hpower _ (sub_nonneg.mpr hΓ')]; ring }
  refine ⟨s, hpower Γ hΓ, ?_⟩
  change Complex.normSq (Real.sqrt n : ℂ) / Complex.normSq (Real.sqrt (1 + n) : ℂ) = q
  rw [hpower _ hn, hpower _ (by linarith)]
  apply (div_eq_iff (show 1 + n ≠ 0 by linarith)).mpr
  linarith only [hbalance]

/-- The normalized passive output has the unit bosonic commutator. -/
theorem output_commutator (s : Channel) :
    antiNormalMoment s.output - normalMoment s.output = 1 := by
  have hm := receiver_moments s.t s.r (bogoliubov s.α s.β)
  have hb := bogoliubov_moments s.α s.β
  rw [Channel.output, hm.1, hm.2, hb.1, hb.2]
  linear_combination s.passive + Complex.normSq s.t * s.sourceCCR

/-- For `E > 0`, `T > 0` and `|β|²/|α|²` equal to the Boltzmann ratio, the source
CCR fixes the received occupation as `Γ` times the Planck occupation. -/
theorem output_occupation (s : Channel) {E : ℝ} {T : Temperature} (hE : 0 < E) (hT : 0 < T.val)
    (hratio : Complex.normSq s.β / Complex.normSq s.α = boltzmannRatio E T) :
    normalMoment s.output = s.transmission * planckOccupation E T := by
  have ha : 0 < Complex.normSq s.α := by linarith [s.sourceCCR, Complex.normSq_nonneg s.β]
  have hq : boltzmannRatio E T < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (Temperature.beta_pos kB_SI T hT) hE))
  rw [Channel.output, (receiver_moments _ _ _).1, (bogoliubov_moments _ _).1]
  congr 1
  apply (eq_div_iff (sub_pos.mpr hq).ne').mpr
  have hr := (div_eq_iff ha.ne').mp hratio
  linear_combination hr + boltzmannRatio E T * s.sourceCCR

/-- For `E > 0`, `T > 0` and `|β|²/|α|²` equal to the Boltzmann ratio, the output's
full symmetrized PSD exceeds whole-spectrum attenuation by `(1 - Γ) E σ`, the
vacuum noise of the loss port. -/
theorem full_noise_offset (s : Channel) {E : ℝ} (σ : ℝ) {T : Temperature}
    (hE : 0 < E) (hT : 0 < T.val)
    (hratio : Complex.normSq s.β / Complex.normSq s.α = boltzmannRatio E T) :
    modePSD (E * σ) s.output - s.transmission * thermalPSD E σ T =
      (1 - s.transmission) * (E * σ) := by
  rw [modePSD, thermalPSD_eq_planck σ hE hT]
  linear_combination (E * σ) * output_commutator s +
    (2 * E * σ) * output_occupation s hE hT hratio

/-- For `E > 0`, `T > 0` and `|β|²/|α|²` equal to the Boltzmann ratio, subtracting
the vacuum floor `E σ` on both routes gives the transmitted canonical excess, which
equals `hawkingNoisePSD`. That value is the positive-frequency excess of a two-sided
symmetrized PSD. The one-sided excess is twice it, and is the value to compare with
the one-sided `johnsonNyquistPSD`, as `snrPerBin` does. -/
theorem transmitted_excess (s : Channel) {E : ℝ} (σ : ℝ) {T : Temperature}
    (hE : 0 < E) (hT : 0 < T.val)
    (hratio : Complex.normSq s.β / Complex.normSq s.α = boltzmannRatio E T) :
    modePSD (E * σ) s.output - E * σ = s.transmission * (thermalPSD E σ T - E * σ) ∧
    modePSD (E * σ) s.output - E * σ =
      hawkingNoisePSD E σ s.transmission (planckOccupation E T) := by
  have h := full_noise_offset s σ hE hT hratio
  constructor
  · linear_combination h
  · rw [thermalPSD_eq_planck σ hE hT] at h
    unfold hawkingNoisePSD
    linear_combination h

/-- A fully reflecting vacuum port gives the vacuum floor for *every* incident mode.
For positive calibration this distinguishes the full PSD from zero-transmission scaling. -/
theorem zero_transmission_vacuum {n : ℕ} (b : LinearMode n) {r : ℂ} (hr : Complex.normSq r = 1)
    {C : ℝ} (hC : 0 < C) : modePSD C (receive 0 r b) = C ∧ 0 < modePSD C (receive 0 r b) := by
  rw [modePSD, (receiver_moments _ _ _).1, (receiver_moments _ _ _).2]
  simp [hr, hC]

end

end SKEFTHawking.GrapheneSingleModeNoise
