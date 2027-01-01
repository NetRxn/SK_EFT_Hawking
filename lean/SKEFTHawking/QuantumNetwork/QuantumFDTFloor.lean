import SKEFTHawking.QuantumNetwork.FDTNoiseFloor
import Physlib.StatisticalMechanics.CanonicalEnsemble.Basic
import Physlib.StatisticalMechanics.CanonicalEnsemble.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Phase 6AM Wave 4 — quantum (Callen–Welton) fluctuation-dissipation noise floor

The mean energy of a quantum harmonic oscillator, `(ℏω/2)·coth(βℏω/2)`, is derived from a PhysLib
`CanonicalEnsemble` over the levels `Eₙ = ℏω(n + ½)`. It lies strictly between `k_B T` and
`k_B T + ℏω/2`, and strictly above `ℏω/2`.

`quantumJohnsonPSD` is the one-sided symmetrized equilibrium current-noise density `4 σ ⟨E⟩` of a
conductance `σ`. That a conductance has this density is the Callen–Welton relation. It enters as
the definition, and no current operator or response function is constructed here. For the position
of one undamped oscillator, `OscillatorFDT.lean` derives the relation between the symmetrized noise
and the response from the Hamiltonian, with the same factor `coth(βℏω/2)`. That result does not
identify a conductance, so the definition here remains an assumption. The density
takes the place of the classical Johnson–Nyquist density `4 k_B T σ` (`FDTNoiseFloor.lean`). It
already contains the classical noise, so the two are not added.

* `fdt_quantum_noise_floor`: the quantum density exceeds the classical one, by less than the
  zero-point density `2 ℏω σ`.
* `tendsto_quantumJohnsonPSD_zeroPoint`: as the temperature falls to zero, the quantum density
  tends to `2 ℏω σ` and the classical one to zero.
* `fdt_quantum_noise_floor_detector`: the floor with the Hawking excess of a detector, whose
  signal-to-noise ratio is smaller against the quantum density than against the classical one.
* `fdt_noise_floor_amplifier`: the floor with the noise of a phase-insensitive amplifier. The
  Caves bound in the high-gain limit, `A ≥ ℏω/2`, is a hypothesis. At power gain `G` the bound is
  `(ℏω/2)(1 − 1/G)`, which `AmplifierNoiseLimit.lean` derives from the mode commutators.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open MeasureTheory Real Temperature CanonicalEnsemble SKEFTHawking.GrapheneNoiseFormula

/-- The quantum-harmonic-oscillator **canonical ensemble**: microstates `n : ℕ` with energy
`Eₙ = ℏω(n + ½)`, on the counting measure (discrete spectrum), zero degrees of freedom. -/
noncomputable def qhoEnsemble (hbarOmega : ℝ) : CanonicalEnsemble ℕ where
  energy n := hbarOmega * (n + 1 / 2)
  dof := 0
  μ := Measure.count
  energy_measurable := by fun_prop

open scoped BigOperators

/-- Boltzmann weight factorization: `exp(−β·E₀(n+½)) = exp(−βE₀/2)·(exp(−βE₀))ⁿ`. -/
private theorem qho_weight (E0 β : ℝ) (n : ℕ) :
    Real.exp (-β * (E0 * (↑n + 1 / 2)))
      = Real.exp (-(β * E0) / 2) * Real.exp (-(β * E0)) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- For `0 < β·E₀` the geometric ratio `exp(−βE₀) < 1`. -/
private theorem qho_ratio_lt_one {E0 β : ℝ} (h : 0 < β * E0) :
    Real.exp (-(β * E0)) < 1 := by
  rw [Real.exp_lt_one_iff]; linarith

/-- The QHO Boltzmann weights are `count`-integrable (geometric summability). -/
private theorem qho_integrable {E0 β : ℝ} (hβE : 0 < β * E0) :
    Integrable (fun n : ℕ => Real.exp (-β * (E0 * (↑n + 1 / 2)))) Measure.count := by
  rw [integrable_count_iff]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), qho_weight]
  exact (summable_geometric_of_lt_one (Real.exp_nonneg _) (qho_ratio_lt_one hβE)).mul_left _

-- Preserve the SI value formerly built into Physlib’s Constants.kB.
local notation "kB_SI" => boltzmannConstant LTMCTUnitChoices.SI

/-- **QHO partition function** (closed form): `Z = exp(−βℏω/2) / (1 − exp(−βℏω))`. -/
theorem qho_mathematicalPartitionFunction {E0 : ℝ} {T : Temperature}
    (hE0 : 0 < E0) (hT : 0 < T.val) :
    (qhoEnsemble E0).mathematicalPartitionFunction kB_SI T
      = Real.exp (-((T.β kB_SI : ℝ) * E0) / 2) / (1 - Real.exp (-((T.β kB_SI : ℝ) * E0))) := by
  have hβE : 0 < (T.β kB_SI : ℝ) * E0 := mul_pos (Temperature.beta_pos kB_SI T hT) hE0
  rw [mathematicalPartitionFunction_eq_integral]
  show ∫ n : ℕ, Real.exp (-(T.β kB_SI : ℝ) * (E0 * (↑n + 1 / 2))) ∂Measure.count = _
  rw [integral_countable (qho_integrable hβE)]
  have hcount : ∀ x : ℕ, Measure.count.real {x} = 1 :=
    fun x => MeasureTheory.count_real_singleton' (measurableSet_singleton x)
  simp_rw [hcount, one_smul, qho_weight]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) (qho_ratio_lt_one hβE)]
  ring

/-- The energy-weighted Boltzmann sum `n ↦ E₀(n+½)·exp(−βE₀(n+½))` is `count`-integrable
(`(n+½)·rⁿ` summability, `r = exp(−βE₀) < 1`). -/
private theorem qho_energy_integrable {E0 β : ℝ} (hE0 : 0 < E0) (hβE : 0 < β * E0) :
    Integrable
      (fun n : ℕ => E0 * (↑n + 1 / 2) * Real.exp (-β * (E0 * (↑n + 1 / 2)))) Measure.count := by
  have hr : ‖Real.exp (-(β * E0))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact qho_ratio_lt_one hβE
  rw [integrable_count_iff]
  have hnn : ∀ n : ℕ, 0 ≤ E0 * (↑n + 1 / 2) * Real.exp (-β * (E0 * (↑n + 1 / 2))) := by
    intro n; positivity
  simp_rw [Real.norm_eq_abs, fun n => abs_of_nonneg (hnn n), qho_weight]
  have h1 : Summable (fun n : ℕ => (↑n : ℝ) * Real.exp (-(β * E0)) ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 : Summable (fun n : ℕ => Real.exp (-(β * E0)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (qho_ratio_lt_one hβE)
  refine ((h1.add (h2.mul_left (1 / 2))).mul_left (E0 * Real.exp (-(β * E0) / 2))).congr
    (fun n => ?_)
  ring

/-- The Bose–Einstein + zero-point combination equals `½ coth(y/2)` (`coth = cosh/sinh`). -/
private theorem qho_coth_identity {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) / (1 - Real.exp (-y)) + 1 / 2
      = Real.cosh (y / 2) / (2 * Real.sinh (y / 2)) := by
  rw [Real.cosh_eq, Real.sinh_eq, show -y = -(y / 2) + -(y / 2) by ring, Real.exp_add]
  set a := Real.exp (y / 2) with ha
  set b := Real.exp (-(y / 2)) with hb
  have hab : a * b = 1 := by rw [ha, hb, ← Real.exp_add]; simp
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < b := Real.exp_pos _
  have hba : b < a := by rw [ha, hb]; exact Real.exp_lt_exp.mpr (by linarith)
  have hbb : b ^ 2 < 1 := by nlinarith
  have hd1 : 1 - b ^ 2 ≠ 0 := by nlinarith
  have hd2 : a - b ≠ 0 := by linarith
  field_simp
  linear_combination (2 * b) * hab

/-- **QHO mean energy**, with its zero-point part:
`⟨E⟩ = (ℏω/2)·coth(βℏω/2) = (ℏω/2)·cosh(βℏω/2)/sinh(βℏω/2)`, derived from the PhysLib
`CanonicalEnsemble.meanEnergy` of the QHO ensemble (`meanEnergy_eq_ratio_of_integrals` invoked). -/
theorem qho_meanEnergy {E0 : ℝ} {T : Temperature} (hE0 : 0 < E0) (hT : 0 < T.val) :
    (qhoEnsemble E0).meanEnergy kB_SI T
      = E0 / 2 * (Real.cosh ((T.β kB_SI : ℝ) * E0 / 2) / Real.sinh ((T.β kB_SI : ℝ) * E0 / 2)) := by
  have hβE : 0 < (T.β kB_SI : ℝ) * E0 := mul_pos (Temperature.beta_pos kB_SI T hT) hE0
  set β : ℝ := (T.β kB_SI : ℝ) with hβ
  set r : ℝ := Real.exp (-(β * E0)) with hr_def
  have hr1 : r < 1 := qho_ratio_lt_one hβE
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have hrnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have hcount : ∀ x : ℕ, Measure.count.real {x} = 1 :=
    fun x => MeasureTheory.count_real_singleton' (measurableSet_singleton x)
  have hc0 : Real.exp (-(β * E0) / 2) ≠ 0 := (Real.exp_pos _).ne'
  -- the energy-weighted Boltzmann series `∑' (n+½) rⁿ`
  have hsum_nr : ∑' n : ℕ, ((↑n : ℝ) + 1 / 2) * r ^ n = r / (1 - r) ^ 2 + 1 / 2 * (1 - r)⁻¹ := by
    have e1 : ∀ n : ℕ, ((↑n : ℝ) + 1 / 2) * r ^ n = (↑n : ℝ) * r ^ n + 1 / 2 * r ^ n :=
      fun n => by ring
    have hsf : Summable (fun n : ℕ => (↑n : ℝ) * r ^ n) :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 hrnorm).congr (fun n => by simp [pow_one])
    have hsg : Summable (fun n : ℕ => 1 / 2 * r ^ n) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    rw [tsum_congr e1, hsf.tsum_add hsg,
      tsum_coe_mul_geometric_of_norm_lt_one hrnorm, tsum_mul_left,
      tsum_geometric_of_lt_one hr0 hr1]
  rw [meanEnergy_eq_ratio_of_integrals]
  have hden : (∫ n : ℕ, Real.exp (-β * (qhoEnsemble E0).energy n) ∂(qhoEnsemble E0).μ)
      = Real.exp (-(β * E0) / 2) * (1 - r)⁻¹ := by
    show ∫ n : ℕ, Real.exp (-β * (E0 * (↑n + 1 / 2))) ∂Measure.count = _
    rw [integral_countable (qho_integrable hβE)]
    simp_rw [hcount, one_smul, qho_weight]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hnum : (∫ n : ℕ, (qhoEnsemble E0).energy n
        * Real.exp (-β * (qhoEnsemble E0).energy n) ∂(qhoEnsemble E0).μ)
      = E0 * Real.exp (-(β * E0) / 2) * (r / (1 - r) ^ 2 + 1 / 2 * (1 - r)⁻¹) := by
    show ∫ n : ℕ, E0 * (↑n + 1 / 2) * Real.exp (-β * (E0 * (↑n + 1 / 2))) ∂Measure.count = _
    rw [integral_countable (qho_energy_integrable hE0 hβE)]
    simp_rw [hcount, one_smul, qho_weight]
    rw [show (fun n : ℕ => E0 * (↑n + 1 / 2) * (Real.exp (-(β * E0) / 2) * r ^ n))
          = (fun n : ℕ => E0 * Real.exp (-(β * E0) / 2) * (((↑n : ℝ) + 1 / 2) * r ^ n)) from by
        funext n; ring, tsum_mul_left, hsum_nr]
  rw [hnum, hden,
    show E0 / 2 * (Real.cosh (β * E0 / 2) / Real.sinh (β * E0 / 2))
        = E0 * (Real.cosh (β * E0 / 2) / (2 * Real.sinh (β * E0 / 2))) from by ring,
    ← qho_coth_identity hβE, ← hr_def]
  field_simp

/-- The mean energy of the oscillator is larger than its zero-point energy. -/
theorem zeroPoint_lt_qho_meanEnergy {E0 : ℝ} {T : Temperature} (hE0 : 0 < E0) (hT : 0 < T.val) :
    E0 / 2 < (qhoEnsemble E0).meanEnergy kB_SI T := by
  have hx : 0 < (T.β kB_SI : ℝ) * E0 / 2 :=
    half_pos (mul_pos (Temperature.beta_pos kB_SI T hT) hE0)
  rw [qho_meanEnergy hE0 hT]
  exact lt_mul_of_one_lt_right (half_pos hE0)
    ((one_lt_div (Real.sinh_pos_iff.mpr hx)).mpr (Real.sinh_lt_cosh _))

/-- The mean energy is bounded below by the **zero-point energy** `ℏω/2` (`coth ≥ 1`), whereas the
classical value `k_B T` tends to zero with the temperature. -/
theorem qho_meanEnergy_ge_zeroPoint {E0 : ℝ} {T : Temperature} (hE0 : 0 < E0) (hT : 0 < T.val) :
    E0 / 2 ≤ (qhoEnsemble E0).meanEnergy kB_SI T :=
  (zeroPoint_lt_qho_meanEnergy hE0 hT).le

/-- The mean energy is **strictly positive** for every `ℏω > 0`, `T > 0`. -/
theorem qho_meanEnergy_pos {E0 : ℝ} {T : Temperature} (hE0 : 0 < E0) (hT : 0 < T.val) :
    0 < (qhoEnsemble E0).meanEnergy kB_SI T :=
  lt_of_lt_of_le (by linarith : (0 : ℝ) < E0 / 2) (qho_meanEnergy_ge_zeroPoint hE0 hT)

/-! ## The mean energy between its classical and zero-point values -/

/-- `sinh x < x * cosh x` for `x > 0`. -/
private theorem sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : Real.sinh x < x * Real.cosh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (y * Real.sinh y) y :=
    fun y => by
      have h := ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
      refine h.congr_deriv ?_
      simp only [id]
      ring
  have hmono : StrictMonoOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    exact mul_pos hy (Real.sinh_pos_iff.mpr hy)
  have h := hmono Set.self_mem_Ici hx.le hx
  simp only [Real.sinh_zero, zero_mul, sub_zero] at h
  linarith

/-- `x * (cosh x - sinh x) < sinh x` for `x > 0`. -/
private theorem mul_cosh_sub_sinh_lt {x : ℝ} (hx : 0 < x) :
    x * (Real.cosh x - Real.sinh x) < Real.sinh x := by
  rw [Real.cosh_sub_sinh, Real.sinh_eq]
  have h1 : 2 * x + 1 < Real.exp (2 * x) := Real.add_one_lt_exp (by linarith)
  have h2 : Real.exp (2 * x) * Real.exp (-x) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith [mul_lt_mul_of_pos_right h1 (Real.exp_pos (-x))]

/-- `k_B T` is positive at positive temperature. -/
private theorem thermal_pos {T : Temperature} (hT : 0 < T.val) : 0 < (kB_SI : ℝ) * T.toReal :=
  mul_pos (BoltzmannConstant.val_pos _) (NNReal.coe_pos.mpr hT)

/-- The zero-point energy is `k_B T` times the argument of the hyperbolic cotangent. -/
private theorem half_eq_thermal_mul {E0 : ℝ} {T : Temperature} (hT : 0 < T.val) :
    E0 / 2 = (kB_SI : ℝ) * T.toReal * ((T.β kB_SI : ℝ) * E0 / 2) := by
  have h := thermal_pos hT
  rw [Temperature.β_toReal]
  generalize (kB_SI : ℝ) * T.toReal = k at h ⊢
  field_simp

/-- The mean energy of the oscillator is larger than the classical value `k_B T`. -/
theorem thermal_lt_qho_meanEnergy {E0 : ℝ} {T : Temperature} (hE0 : 0 < E0) (hT : 0 < T.val) :
    (kB_SI : ℝ) * T.toReal < (qhoEnsemble E0).meanEnergy kB_SI T := by
  have hx : 0 < (T.β kB_SI : ℝ) * E0 / 2 :=
    half_pos (mul_pos (Temperature.beta_pos kB_SI T hT) hE0)
  have hk := thermal_pos hT
  rw [qho_meanEnergy hE0 hT, half_eq_thermal_mul hT, mul_assoc, ← mul_div_assoc]
  exact lt_mul_of_one_lt_right hk
    ((one_lt_div (Real.sinh_pos_iff.mpr hx)).mpr (sinh_lt_mul_cosh hx))

/-- The mean energy of the oscillator is less than the sum of the classical value `k_B T` and
the zero-point energy. -/
theorem qho_meanEnergy_lt_thermal_add_zeroPoint {E0 : ℝ} {T : Temperature} (hE0 : 0 < E0)
    (hT : 0 < T.val) :
    (qhoEnsemble E0).meanEnergy kB_SI T < (kB_SI : ℝ) * T.toReal + E0 / 2 := by
  have hx : 0 < (T.β kB_SI : ℝ) * E0 / 2 :=
    half_pos (mul_pos (Temperature.beta_pos kB_SI T hT) hE0)
  have hk := thermal_pos hT
  have h : (T.β kB_SI : ℝ) * E0 / 2 *
      (Real.cosh ((T.β kB_SI : ℝ) * E0 / 2) / Real.sinh ((T.β kB_SI : ℝ) * E0 / 2)) <
      1 + (T.β kB_SI : ℝ) * E0 / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ (Real.sinh_pos_iff.mpr hx)]
    linarith [mul_cosh_sub_sinh_lt hx]
  rw [qho_meanEnergy hE0 hT, half_eq_thermal_mul hT, mul_assoc]
  linarith [mul_lt_mul_of_pos_left h hk]

/-! ## One-sided current-noise densities -/

/-- The one-sided symmetrized equilibrium current-noise density `4 σ ⟨E⟩` at the quantum energy
`E0 = ℏω`, where `σ` is the real part of the conductance at the frequency `ω`. It is in
A²/Hz for `E0` in joules and `σ` in siemens. That a conductance has this density is the
Callen–Welton relation, used here as the definition. It takes the place of the classical
`4 k_B T σ` and is not added to it. -/
noncomputable def quantumJohnsonPSD (E0 sigma_Q : ℝ) (T : Temperature) : ℝ :=
  4 * sigma_Q * (qhoEnsemble E0).meanEnergy kB_SI T

/-- **Quantum noise floor.** At one temperature and one conductance, the quantum density is
larger than the classical Johnson–Nyquist density `4 k_B T σ`, by less than the zero-point
density `2 E0 σ`. -/
theorem fdt_quantum_noise_floor {E0 sigma_Q : ℝ} {T : Temperature} (hE0 : 0 < E0)
    (hσ : 0 < sigma_Q) (hT : 0 < T.val) :
    johnsonNyquistPSD ((kB_SI : ℝ) * T.toReal) sigma_Q < quantumJohnsonPSD E0 sigma_Q T ∧
      quantumJohnsonPSD E0 sigma_Q T <
        johnsonNyquistPSD ((kB_SI : ℝ) * T.toReal) sigma_Q + 2 * E0 * sigma_Q := by
  have h1 := mul_lt_mul_of_pos_left (thermal_lt_qho_meanEnergy hE0 hT) hσ
  have h2 := mul_lt_mul_of_pos_left (qho_meanEnergy_lt_thermal_add_zeroPoint hE0 hT) hσ
  unfold quantumJohnsonPSD johnsonNyquistPSD
  constructor <;> linarith

/-- The quantum density is larger than the zero-point density `2 E0 σ` at every positive
temperature. -/
theorem zeroPoint_lt_quantumJohnsonPSD {E0 sigma_Q : ℝ} {T : Temperature} (hE0 : 0 < E0)
    (hσ : 0 < sigma_Q) (hT : 0 < T.val) :
    2 * E0 * sigma_Q < quantumJohnsonPSD E0 sigma_Q T := by
  have h := mul_lt_mul_of_pos_left (zeroPoint_lt_qho_meanEnergy hE0 hT) hσ
  unfold quantumJohnsonPSD
  linarith

open Filter Topology in
/-- As the temperature falls to zero through positive values, the mean energy tends to the
zero-point energy. -/
theorem tendsto_qho_meanEnergy_zeroPoint {E0 : ℝ} (hE0 : 0 < E0) :
    Tendsto (fun T => (qhoEnsemble E0).meanEnergy kB_SI T) (comap Temperature.toReal (𝓝[>] 0))
      (𝓝 (E0 / 2)) := by
  have hc : Tendsto (fun T : Temperature => (kB_SI : ℝ) * T.toReal + E0 / 2)
      (comap Temperature.toReal (𝓝[>] 0)) (𝓝 (E0 / 2)) := by
    have h0 : Continuous fun t : ℝ => (kB_SI : ℝ) * t + E0 / 2 := by fun_prop
    have h := h0.tendsto 0
    rw [mul_zero, zero_add] at h
    exact (h.mono_left nhdsWithin_le_nhds).comp tendsto_comap
  have hpos : ∀ᶠ T : Temperature in comap Temperature.toReal (𝓝[>] 0), 0 < T.val := by
    filter_upwards [preimage_mem_comap (self_mem_nhdsWithin (a := (0 : ℝ)))] with T hT
    exact NNReal.coe_pos.mp hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · filter_upwards [hpos] with T hT using (zeroPoint_lt_qho_meanEnergy hE0 hT).le
  · filter_upwards [hpos] with T hT using (qho_meanEnergy_lt_thermal_add_zeroPoint hE0 hT).le

open Filter Topology in
/-- As the temperature falls to zero through positive values, the quantum density tends to the
zero-point density `2 E0 σ`, while the classical density tends to zero. The conductance may be
any real number. -/
theorem tendsto_quantumJohnsonPSD_zeroPoint {E0 : ℝ} (hE0 : 0 < E0) (sigma_Q : ℝ) :
    Tendsto (quantumJohnsonPSD E0 sigma_Q) (comap Temperature.toReal (𝓝[>] 0))
        (𝓝 (2 * E0 * sigma_Q)) ∧
      Tendsto (fun T : Temperature => johnsonNyquistPSD ((kB_SI : ℝ) * T.toReal) sigma_Q)
        (comap Temperature.toReal (𝓝[>] 0)) (𝓝 0) := by
  constructor
  · have h := (tendsto_qho_meanEnergy_zeroPoint hE0).const_mul (4 * sigma_Q)
    rwa [show 4 * sigma_Q * (E0 / 2) = 2 * E0 * sigma_Q by ring] at h
  · have h0 : Continuous fun t : ℝ => johnsonNyquistPSD ((kB_SI : ℝ) * t) sigma_Q := by
      unfold johnsonNyquistPSD
      fun_prop
    have h := h0.tendsto 0
    rw [show johnsonNyquistPSD ((kB_SI : ℝ) * 0) sigma_Q = 0 by simp [johnsonNyquistPSD]] at h
    exact (h.mono_left nhdsWithin_le_nhds).comp tendsto_comap

/-- **Detector operating point on the quantum density.** The one-sided Hawking excess, twice the
two-sided `hawkingNoisePSD`, is taken to add to the equilibrium density of the background. The
total is larger than the quantum density alone. The ratio of the excess to the quantum density
is smaller than `snrPerBin`, which divides the same excess by the classical density. -/
theorem fdt_quantum_noise_floor_detector {E0 sigma_Q greybody n_H : ℝ} {T : Temperature}
    (hE0 : 0 < E0) (hσ : 0 < sigma_Q) (hT : 0 < T.val) (hg : 0 < greybody) (hn : 0 < n_H) :
    quantumJohnsonPSD E0 sigma_Q T <
        quantumJohnsonPSD E0 sigma_Q T + 2 * hawkingNoisePSD E0 sigma_Q greybody n_H ∧
      2 * hawkingNoisePSD E0 sigma_Q greybody n_H / quantumJohnsonPSD E0 sigma_Q T <
        snrPerBin E0 sigma_Q greybody n_H ((kB_SI : ℝ) * T.toReal) := by
  have hs := mul_pos two_pos (hawkingNoisePSD_pos _ _ _ _ hE0 hσ hg hn)
  exact ⟨lt_add_of_pos_right _ hs, div_lt_div_of_pos_left hs
    (johnsonNyquistPSD_pos _ _ (thermal_pos hT) hσ) (fdt_quantum_noise_floor hE0 hσ hT).1⟩

/-- **Amplifier noise with the Caves bound as a hypothesis.** Let `addedNoise` be the noise
that a phase-insensitive amplifier adds, as an energy referred to its input. Two modelling
assumptions enter the statement. The added noise is uncorrelated with the source noise, so the
densities add, and it becomes a current density with the same factor `4 σ` as the source. The
hypothesis `hcaves` is Caves' bound in the high-gain limit. At power gain `G` the bound is
`(E0 / 2) (1 - 1 / G)`, so an amplifier of low gain need not satisfy `hcaves`. The total is then
larger than the classical density plus `2 E0 σ`, and larger than `4 E0 σ`, which is twice the
zero-point density of the source. -/
theorem fdt_noise_floor_amplifier {E0 sigma_Q addedNoise : ℝ} {T : Temperature} (hE0 : 0 < E0)
    (hσ : 0 < sigma_Q) (hT : 0 < T.val) (hcaves : E0 / 2 ≤ addedNoise) :
    johnsonNyquistPSD ((kB_SI : ℝ) * T.toReal) sigma_Q + 2 * E0 * sigma_Q <
        quantumJohnsonPSD E0 sigma_Q T + 4 * sigma_Q * addedNoise ∧
      4 * E0 * sigma_Q < quantumJohnsonPSD E0 sigma_Q T + 4 * sigma_Q * addedNoise := by
  have h1 := (fdt_quantum_noise_floor hE0 hσ hT).1
  have h2 := zeroPoint_lt_quantumJohnsonPSD hE0 hσ hT
  have h3 := mul_le_mul_of_nonneg_left hcaves hσ.le
  constructor <;> linarith

end SKEFTHawking.QuantumNetwork
