import Mathlib
import SKEFTHawking.EWPhaseTransition

/-!
# Strength of the electroweak transition at leading order

`EWPhaseTransition.finiteTPotential` is
`V(φ, T) = ½(c_T T² − μ²)φ² − ⅓ E T φ³ + ¼ λ φ⁴`. This file derives what the potential says about the
transition.

* `E > 0`: the minimum at `φ = 0` and a second minimum are degenerate exactly when `φ = 2ET/(3λ)` and
  `c_T T² − μ² = 2E²T²/(9λ)` (`degenerate_iff`). Both are then global minima (`isMinOn_degenerate`).
  The ratio of the jump to the temperature is therefore `2E/(3λ)`, a pure number (`transitionStrength`).
  The condition that sphalerons are too slow after the transition is `c < 2E/(3λ)` with `c` between
  about 1.0 and 1.3. The latent heat is `μ²φ²` (`latent_heat`).
* For `2E² < 9λc_T` such a temperature exists, and `φ = 0` is a global minimum exactly at and above it
  (`isMinOn_zero_iff_le`). Otherwise `φ = 0` is never a global minimum, and there is no transition
  (`not_isMinOn_zero`).
* `E = 0`: there is no barrier, but the symmetry still breaks at `T_c`. The minimum grows
  continuously from zero (`isMinOn_of_no_cubic`, `tendsto_minimum`). In this approximation that is a
  continuous transition. A crossover has no transition at all. It is a result of lattice simulations
  and this potential cannot show it.
* With the one-loop cubic term of the W and Z bosons and `λ = m_H²/(2v²)`, the strength is
  `(2m_W³ + m_Z³)/(π v m_H²)` (`strength_sm`). It is below 0.15 at the measured masses
  (`strength_sm_lt`), and above one only for `m_H < 49 GeV` (`higgs_mass_lt_of_strong`).

These numbers use the tree-level `λ` and the unscreened one-loop cubic term. Screening of the
longitudinal modes lowers the cubic term by up to a third, and loop corrections change `λ` at the
transition. `lam_lt_of_strong` allows for both. A strong transition needs `λ < 0.0193` at the
transition, and the tree-level value is 0.13.

The potential is not reliable at the measured Higgs mass. There the lattice finds a crossover, and this
excludes the standard scenario, in which baryon number is made at the walls of expanding bubbles. The
leading-order result agrees with that but does not prove it. Neither excludes other sources of a baryon
asymmetry.
-/

noncomputable section

open Real Filter Topology

namespace SKEFTHawking.ElectroweakTransitionStrength

open EWPhaseTransition

/-- At the temperature where the two minima are degenerate the potential is a perfect square. -/
theorem potential_eq_square (p : EWFiniteTParams) {T : ℝ}
    (hT : thermalMassSq p T = 2 * p.cubic_coeff ^ 2 * T ^ 2 / (9 * p.lam)) (φ : ℝ) :
    finiteTPotential p φ T = p.lam / 4 * φ ^ 2 * (φ - transitionStrength p * T) ^ 2 := by
  have hl := p.lam_pos.ne'
  have h : finiteTPotential p φ T = 1 / 2 * thermalMassSq p T * φ ^ 2
      - 1 / 3 * p.cubic_coeff * T * φ ^ 3 + 1 / 4 * p.lam * φ ^ 4 := rfl
  rw [h, hT, transitionStrength]
  field_simp
  ring

theorem hasDerivAt_potential (p : EWFiniteTParams) (φ T : ℝ) :
    HasDerivAt (fun x => finiteTPotential p x T)
      (thermalMassSq p T * φ - p.cubic_coeff * T * φ ^ 2 + p.lam * φ ^ 3) φ := by
  have h := (((hasDerivAt_pow 2 φ).const_mul (1 / 2 * thermalMassSq p T)).sub
    ((hasDerivAt_pow 3 φ).const_mul (1 / 3 * p.cubic_coeff * T))).add
    ((hasDerivAt_pow 4 φ).const_mul (1 / 4 * p.lam))
  refine (h.congr_deriv ?_)
  push_cast
  ring

/-- **The degenerate minimum.** A stationary point `φ > 0` has the same value as `φ = 0` exactly when
    `φ = (2E/3λ)·T` and the thermal mass has the matching value. -/
theorem degenerate_iff (p : EWFiniteTParams) {φ T : ℝ} (hφ : 0 < φ) :
    (finiteTPotential p φ T = finiteTPotential p 0 T ∧
        deriv (fun x => finiteTPotential p x T) φ = 0) ↔
      (φ = transitionStrength p * T ∧
        thermalMassSq p T = 2 * p.cubic_coeff ^ 2 * T ^ 2 / (9 * p.lam)) := by
  have hl := p.lam_pos.ne'
  have h0 : finiteTPotential p 0 T = 0 := by simp [finiteTPotential]
  have hV : finiteTPotential p φ T = 1 / 2 * thermalMassSq p T * φ ^ 2
      - 1 / 3 * p.cubic_coeff * T * φ ^ 3 + 1 / 4 * p.lam * φ ^ 4 := rfl
  rw [(hasDerivAt_potential p φ T).deriv, h0]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hV] at h1
    have e1 : 1 / 2 * thermalMassSq p T - 1 / 3 * p.cubic_coeff * T * φ + 1 / 4 * p.lam * φ ^ 2 = 0 := by
      refine (mul_eq_zero.1 (?_ : φ ^ 2 * _ = 0)).resolve_left (by positivity)
      linear_combination h1
    have e2 : thermalMassSq p T - p.cubic_coeff * T * φ + p.lam * φ ^ 2 = 0 := by
      refine (mul_eq_zero.1 (?_ : φ * _ = 0)).resolve_left hφ.ne'
      linear_combination h2
    have e3 : 3 * p.lam * φ = 2 * p.cubic_coeff * T := by
      refine mul_left_cancel₀ hφ.ne' ?_
      linear_combination 6 * e2 - 12 * e1
    have hφ' : φ = transitionStrength p * T := by
      rw [transitionStrength]; field_simp; linear_combination e3
    refine ⟨hφ', ?_⟩
    have : thermalMassSq p T = p.cubic_coeff * T * φ - p.lam * φ ^ 2 := by linear_combination e2
    rw [this, hφ', transitionStrength]
    field_simp
    ring
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [potential_eq_square p h2, ← h1]; ring, ?_⟩
    rw [h2, h1, transitionStrength]
    field_simp
    ring

/-- The temperature of the transition exists and lies above `T_c = √(μ²/c_T)`. -/
theorem exists_transition_temperature (p : EWFiniteTParams) (hE : 0 < p.cubic_coeff)
    (h : 2 * p.cubic_coeff ^ 2 < 9 * p.lam * p.thermal_coeff) :
    ∃ T, criticalTemperature p < T ∧
      thermalMassSq p T = 2 * p.cubic_coeff ^ 2 * T ^ 2 / (9 * p.lam) := by
  have hl := p.lam_pos
  have hc := p.thermal_coeff_pos
  set k := 2 * p.cubic_coeff ^ 2 / (9 * p.lam) with hk
  have hk0 : 0 < k := by positivity
  have hk1 : k < p.thermal_coeff := by rw [hk, div_lt_iff₀ (by positivity)]; linarith
  have hd : 0 < p.thermal_coeff - k := sub_pos.2 hk1
  refine ⟨√(p.mu_sq / (p.thermal_coeff - k)), ?_, ?_⟩
  · refine sqrt_lt_sqrt (div_pos p.mu_sq_pos hc).le ?_
    exact div_lt_div_of_pos_left p.mu_sq_pos hd (by linarith)
  · have hs := sq_sqrt (div_pos p.mu_sq_pos hd).le
    have h2 : 2 * p.cubic_coeff ^ 2 * √(p.mu_sq / (p.thermal_coeff - k)) ^ 2 / (9 * p.lam)
        = k * √(p.mu_sq / (p.thermal_coeff - k)) ^ 2 := by rw [hk]; ring
    rw [h2, thermalMassSq, hs]
    field_simp
    ring

theorem hasDerivAt_potential_temperature (p : EWFiniteTParams) (φ T : ℝ) :
    HasDerivAt (fun x => finiteTPotential p φ x)
      (p.thermal_coeff * T * φ ^ 2 - 1 / 3 * p.cubic_coeff * φ ^ 3) T := by
  have h := (((((hasDerivAt_pow 2 T).const_mul p.thermal_coeff).sub_const p.mu_sq).const_mul
    (1 / 2)).mul_const (φ ^ 2)).sub (((hasDerivAt_id T).const_mul (1 / 3 * p.cubic_coeff)).mul_const
    (φ ^ 3)) |>.add_const (1 / 4 * p.lam * φ ^ 4)
  refine (h.congr_deriv ?_)
  push_cast
  ring

/-- **Latent heat.** The two phases have the same free energy at the transition, so the energy
    released is `T·∂V/∂T` at the second minimum (the field `0` contributes nothing). It equals
    `μ²φ²`, which has the dimension of an energy density. The symmetric phase has the higher energy
    density. -/
theorem latent_heat (p : EWFiniteTParams) {T : ℝ}
    (hT : thermalMassSq p T = 2 * p.cubic_coeff ^ 2 * T ^ 2 / (9 * p.lam)) :
    T * deriv (fun x => finiteTPotential p (transitionStrength p * T) x) T =
      p.mu_sq * (transitionStrength p * T) ^ 2 := by
  have hl := p.lam_pos.ne'
  have hm : p.mu_sq = p.thermal_coeff * T ^ 2 - 2 * p.cubic_coeff ^ 2 * T ^ 2 / (9 * p.lam) := by
    rw [← hT, thermalMassSq]; ring
  rw [(hasDerivAt_potential_temperature p _ T).deriv, hm, transitionStrength]
  field_simp
  ring

/-- The potential is the square of `potential_eq_square` plus a mass term that changes sign at the
    transition. -/
theorem potential_eq (p : EWFiniteTParams) (φ T : ℝ) :
    finiteTPotential p φ T =
      1 / 2 * (thermalMassSq p T - 2 * p.cubic_coeff ^ 2 * T ^ 2 / (9 * p.lam)) * φ ^ 2
        + p.lam / 4 * φ ^ 2 * (φ - transitionStrength p * T) ^ 2 := by
  have hl := p.lam_pos.ne'
  have h : finiteTPotential p φ T = 1 / 2 * thermalMassSq p T * φ ^ 2
      - 1 / 3 * p.cubic_coeff * T * φ ^ 3 + 1 / 4 * p.lam * φ ^ 4 := rfl
  rw [h, transitionStrength]
  field_simp
  ring

/-- At the degenerate point both fields are global minima. -/
theorem isMinOn_degenerate (p : EWFiniteTParams) {T : ℝ}
    (hT : thermalMassSq p T = 2 * p.cubic_coeff ^ 2 * T ^ 2 / (9 * p.lam)) :
    IsMinOn (fun φ => finiteTPotential p φ T) Set.univ 0 ∧
      IsMinOn (fun φ => finiteTPotential p φ T) Set.univ (transitionStrength p * T) := by
  have hl := p.lam_pos
  constructor <;> intro φ _ <;>
    simp only [Set.mem_ofPred_eq, potential_eq_square p hT] <;> ring_nf <;>
    nlinarith [show 0 ≤ p.lam / 4 * φ ^ 2 * (φ - transitionStrength p * T) ^ 2 by positivity]

/-- The symmetric phase is the global minimum exactly at or above the degenerate point. -/
theorem isMinOn_zero_iff (p : EWFiniteTParams) (T : ℝ) :
    IsMinOn (fun φ => finiteTPotential p φ T) Set.univ 0 ↔
      2 * p.cubic_coeff ^ 2 * T ^ 2 / (9 * p.lam) ≤ thermalMassSq p T := by
  have hl := p.lam_pos
  have h0 : finiteTPotential p 0 T = 0 := by simp [finiteTPotential]
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    by_cases hs : transitionStrength p * T = 0
    · have hE : p.cubic_coeff * T = 0 := by
        rw [transitionStrength] at hs; field_simp at hs; linarith
      have hk : 2 * p.cubic_coeff ^ 2 * T ^ 2 / (9 * p.lam) = 0 := by
        rw [show 2 * p.cubic_coeff ^ 2 * T ^ 2 = 2 * (p.cubic_coeff * T) ^ 2 by ring, hE]; simp
      have h1 := h (Set.mem_univ √(-thermalMassSq p T / p.lam))
      simp only [Set.mem_ofPred_eq, h0] at h1
      rw [hk] at hc
      rw [potential_eq, hs, hk, sub_zero, sub_zero,
        sq_sqrt (div_pos (neg_pos.2 hc) hl).le] at h1
      have : 1 / 2 * thermalMassSq p T * (-thermalMassSq p T / p.lam)
          + p.lam / 4 * (-thermalMassSq p T / p.lam) * (-thermalMassSq p T / p.lam) = -(thermalMassSq p T ^ 2 / (4 * p.lam)) := by
        field_simp; ring
      rw [this] at h1
      have : 0 < thermalMassSq p T ^ 2 / (4 * p.lam) := by have := hc.ne; positivity
      linarith
    · have h1 := h (Set.mem_univ (transitionStrength p * T))
      simp only [Set.mem_ofPred_eq, h0] at h1
      rw [potential_eq, sub_self] at h1
      have : 0 < (transitionStrength p * T) ^ 2 := by positivity
      nlinarith
  · intro h φ _
    show finiteTPotential p 0 T ≤ finiteTPotential p φ T
    rw [h0, potential_eq]
    have := sub_nonneg.2 h
    positivity

/-- Above the transition temperature the symmetric phase has the lowest free energy, below it not. -/
theorem isMinOn_zero_iff_le (p : EWFiniteTParams)
    (h : 2 * p.cubic_coeff ^ 2 < 9 * p.lam * p.thermal_coeff) {T : ℝ} (hT : 0 ≤ T) :
    IsMinOn (fun φ => finiteTPotential p φ T) Set.univ 0 ↔ transitionTemperature p ≤ T := by
  have hl := p.lam_pos
  have hd : 0 < p.thermal_coeff - 2 * p.cubic_coeff ^ 2 / (9 * p.lam) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  rw [isMinOn_zero_iff, transitionTemperature, sqrt_le_left hT, div_le_iff₀ hd, thermalMassSq,
    show 2 * p.cubic_coeff ^ 2 * T ^ 2 / (9 * p.lam)
      = 2 * p.cubic_coeff ^ 2 / (9 * p.lam) * T ^ 2 by ring]
  constructor <;> intro h <;> linarith

/-- Without that condition the symmetric phase is never the global minimum. -/
theorem not_isMinOn_zero (p : EWFiniteTParams)
    (h : 9 * p.lam * p.thermal_coeff ≤ 2 * p.cubic_coeff ^ 2) (T : ℝ) :
    ¬ IsMinOn (fun φ => finiteTPotential p φ T) Set.univ 0 := by
  have hl := p.lam_pos
  have hm := p.mu_sq_pos
  rw [isMinOn_zero_iff, not_le, thermalMassSq, lt_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg T), mul_pos hm hl]

/-- The latent heat is positive exactly when there is a cubic term. -/
theorem latent_heat_pos_iff (p : EWFiniteTParams) {T : ℝ} (hT : 0 < T) :
    0 < p.mu_sq * (transitionStrength p * T) ^ 2 ↔ 0 < p.cubic_coeff := by
  have hl := p.lam_pos
  have hm := p.mu_sq_pos
  constructor
  · intro h
    refine p.cubic_coeff_nonneg.lt_of_ne' fun h0 => ?_
    simp [transitionStrength, h0] at h
  · intro h
    have : 0 < transitionStrength p := by unfold transitionStrength; positivity
    positivity

theorem thermalMassSq_at_transition (p : EWFiniteTParams)
    (h : 2 * p.cubic_coeff ^ 2 < 9 * p.lam * p.thermal_coeff) :
    thermalMassSq p (transitionTemperature p)
      = 2 * p.cubic_coeff ^ 2 * transitionTemperature p ^ 2 / (9 * p.lam) := by
  have hl := p.lam_pos
  have hd : 0 < p.thermal_coeff - 2 * p.cubic_coeff ^ 2 / (9 * p.lam) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have hs : transitionTemperature p ^ 2
      * (p.thermal_coeff - 2 * p.cubic_coeff ^ 2 / (9 * p.lam)) = p.mu_sq := by
    rw [transitionTemperature, sq_sqrt (div_pos p.mu_sq_pos hd).le, div_mul_cancel₀ _ hd.ne']
  rw [thermalMassSq]
  linear_combination hs

/-- `EWPhaseTransition.latentHeat` is the energy released by the potential at its transition. -/
theorem latentHeat_eq (p : EWFiniteTParams)
    (h : 2 * p.cubic_coeff ^ 2 < 9 * p.lam * p.thermal_coeff) :
    latentHeat p = transitionTemperature p * deriv (fun x => finiteTPotential p
      (transitionStrength p * transitionTemperature p) x) (transitionTemperature p) :=
  (latent_heat p (thermalMassSq_at_transition p h)).symm

/-! ## No cubic term -/

/-- The field at the minimum below `T_c` when there is no cubic term. -/
def minimum (p : EWFiniteTParams) (T : ℝ) : ℝ := √(-thermalMassSq p T / p.lam)

theorem minimum_pos (p : EWFiniteTParams) {T : ℝ} (hT : 0 ≤ T) (h : T < criticalTemperature p) :
    0 < minimum p T :=
  sqrt_pos.2 (div_pos (neg_pos.2 (thermalMassSq_neg_below_T_c p T hT h)) p.lam_pos)

/-- **Without a cubic term the symmetry still breaks below `T_c`.** The minimum is at `minimum p T` for
    every temperature. That is zero above `T_c` and positive below it (`minimum_pos`). -/
theorem isMinOn_of_no_cubic (p : EWFiniteTParams) (hE : p.cubic_coeff = 0) (T : ℝ) :
    IsMinOn (fun φ => finiteTPotential p φ T) Set.univ (minimum p T) := by
  have hl := p.lam_pos
  rcases le_or_gt 0 (thermalMassSq p T) with h | h
  · have : minimum p T = 0 := sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)
    rw [this, isMinOn_zero_iff, hE]
    simpa using h
  · intro φ _
    have hm : p.lam * minimum p T ^ 2 = -thermalMassSq p T := by
      rw [minimum, sq_sqrt (div_pos (neg_pos.2 h) hl).le]; field_simp
    have hV : ∀ x, finiteTPotential p x T =
        p.lam / 4 * (x ^ 2 - minimum p T ^ 2) ^ 2 - p.lam / 4 * minimum p T ^ 4 := fun x => by
      have : finiteTPotential p x T = 1 / 2 * thermalMassSq p T * x ^ 2
        - 1 / 3 * p.cubic_coeff * T * x ^ 3 + 1 / 4 * p.lam * x ^ 4 := rfl
      rw [this, hE]
      linear_combination (1 / 2 * x ^ 2) * hm
    show finiteTPotential p (minimum p T) T ≤ finiteTPotential p φ T
    rw [hV, hV, sub_self]
    have : 0 ≤ p.lam / 4 * (φ ^ 2 - minimum p T ^ 2) ^ 2 := by positivity
    linarith

/-- **The transition is continuous.** The field at the minimum goes to zero at `T_c`. -/
theorem tendsto_minimum (p : EWFiniteTParams) :
    Tendsto (minimum p) (𝓝 (criticalTemperature p)) (𝓝 0) := by
  have hc : Continuous (minimum p) := by
    unfold minimum thermalMassSq
    fun_prop
  have h := hc.tendsto (criticalTemperature p)
  rwa [minimum, thermalMassSq_at_T_c, neg_zero, zero_div, sqrt_zero] at h

/-! ## Standard Model -/

/-- The one-loop cubic coefficient of the W and Z bosons, `E = 3(2m_W³ + m_Z³)/(4πv³)`. The factor 3
    matches the `⅓` in `finiteTPotential`. -/
def gaugeCubic (mW mZ v : ℝ) : ℝ := 3 * (2 * mW ^ 3 + mZ ^ 3) / (4 * π * v ^ 3)

/-- The rounded value in `smBenchmarkParams` agrees with the measured masses. -/
theorem smCubicCoefficient_near : |smCubicCoefficient - gaugeCubic 80.4 91.2 246| < 0.0003 := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d4
  have a : gaugeCubic 80.4 91.2 246 < 0.0289 := by
    rw [gaugeCubic, div_lt_iff₀ (by positivity)]; norm_num; linarith
  have b : 0.0288 < gaugeCubic 80.4 91.2 246 := by
    rw [gaugeCubic, lt_div_iff₀ (by positivity)]; norm_num; linarith
  rw [smCubicCoefficient, abs_lt]
  constructor <;> linarith

/-- **Strength of the transition from the particle masses.** -/
theorem strength_sm (p : EWFiniteTParams) {mW mZ mH v : ℝ} (hv : 0 < v) (hH : 0 < mH)
    (hE : p.cubic_coeff = gaugeCubic mW mZ v) (hl : p.lam = mH ^ 2 / (2 * v ^ 2)) :
    transitionStrength p = (2 * mW ^ 3 + mZ ^ 3) / (π * v * mH ^ 2) := by
  have := pi_pos
  rw [transitionStrength, hE, hl, gaugeCubic]
  field_simp
  ring

/-- At the measured masses, with the tree-level `λ`, the strength is below 0.15. -/
theorem strength_sm_lt (p : EWFiniteTParams) (hE : p.cubic_coeff = gaugeCubic 80.4 91.2 246)
    (hl : p.lam = 125.2 ^ 2 / (2 * 246 ^ 2)) : transitionStrength p < 0.15 := by
  rw [strength_sm p (by norm_num) (by norm_num) hE hl, div_lt_iff₀ (by positivity)]
  have := pi_gt_d2
  nlinarith

/-- In this approximation a strength above one needs a Higgs boson lighter than 49 GeV. -/
theorem higgs_mass_lt_of_strong (p : EWFiniteTParams) {mH : ℝ} (hH : 0 < mH)
    (hE : p.cubic_coeff = gaugeCubic 80.4 91.2 246) (hl : p.lam = mH ^ 2 / (2 * 246 ^ 2))
    (hs : 1 < transitionStrength p) : mH < 49 := by
  rw [strength_sm p (by norm_num) hH hE hl, lt_div_iff₀ (by positivity)] at hs
  by_contra hc
  have h49 : (49 : ℝ) ^ 2 ≤ mH ^ 2 := pow_le_pow_left₀ (by norm_num) (not_lt.1 hc) 2
  have h1 : 3.14 * 246 * 49 ^ 2 ≤ π * 246 * mH ^ 2 := by
    have := pi_gt_d2.le
    gcongr
  norm_num at h1 hs
  linarith

/-- The same bound for a smaller cubic term or a larger quartic coupling. -/
theorem strength_lt_of_le (p : EWFiniteTParams) (hE : p.cubic_coeff ≤ gaugeCubic 80.4 91.2 246)
    (hl : 125.2 ^ 2 / (2 * 246 ^ 2) ≤ p.lam) : transitionStrength p < 0.15 := by
  have hl0 := p.lam_pos
  have h : gaugeCubic 80.4 91.2 246 < 0.02895 := by
    rw [gaugeCubic, div_lt_iff₀ (by positivity)]
    have := pi_gt_d2
    norm_num
    linarith
  rw [transitionStrength, div_lt_iff₀ (by positivity)]
  norm_num at hl h ⊢
  linarith

/-- **A strong transition needs a small quartic coupling.** The bound allows any reduction of the
    cubic term (screening of the longitudinal modes) and any value of the coupling at `T`. -/
theorem lam_lt_of_strong (p : EWFiniteTParams) (hE : p.cubic_coeff ≤ gaugeCubic 80.4 91.2 246)
    (hs : 1 < transitionStrength p) : p.lam < 0.0193 := by
  have hl := p.lam_pos
  rw [transitionStrength, lt_div_iff₀ (by positivity), one_mul] at hs
  have h : gaugeCubic 80.4 91.2 246 < 0.02895 := by
    rw [gaugeCubic, div_lt_iff₀ (by positivity)]
    have := pi_gt_d2
    norm_num
    linarith
  linarith

end SKEFTHawking.ElectroweakTransitionStrength
