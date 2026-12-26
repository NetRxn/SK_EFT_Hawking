import SKEFTHawking.Basic
import SKEFTHawking.GrapheneHawking

/-!
# Graphene Hawking Noise PSD Formula (Phase 5w Wave 10a)

## Physical Content

For a single mode at positive frequency, the modeled two-sided symmetrized
current-noise PSD in excess of vacuum is

    ΔS_I⁽²⁾(ω) = 2 ℏω σ_Q Γ(ω) n_H(ω).

Here σ_Q is the conductance, Γ is the power transmission and n_H is the
incident mode occupation. The product of energy and conductance has units
A²/Hz. Folding the two-sided spectrum onto positive frequencies doubles it.
The per-bin ratio compares this one-sided excess with the one-sided classical
Johnson–Nyquist background at the ambient temperature.

`GrapheneSingleModeNoise.transmitted_excess` relates this expression to a
thermal oscillator and a two-mode bosonic Bogoliubov source with a passive
vacuum loss port. Applying this model to a graphene device requires a mode
identification, a conductance calibration and a transmission model. Historically,
multichannel Landauer–Büttiker noise and the Anantram–Datta scattering
formalism motivated the comparison. The theorem below concerns the specified
single-mode signal and background.

## References

- Blanter & Büttiker, Phys. Rep. 336, 1 (2000) — quantum noise review
- Anantram & Datta, PRB 53, 16390 (1996) — Bogoliubov-de Gennes noise
- Callen & Welton, Phys. Rev. 83, 34 (1951) — FDT
- Lit-Search/Phase-5w/5w-landauer-buttiker-noise.md — multichannel research note
-/

namespace SKEFTHawking.GrapheneNoiseFormula

/-! ## Definitions -/

/-- Two-sided symmetrized excess current-noise PSD for one mode, in A²/Hz
when the inputs are expressed in SI units. -/
noncomputable def hawkingNoisePSD (hbar_omega sigma_Q greybody n_H : ℝ) : ℝ :=
  2 * hbar_omega * sigma_Q * greybody * n_H

/-- One-sided classical Johnson–Nyquist current-noise PSD at ambient temperature. -/
noncomputable def johnsonNyquistPSD (kB_T sigma_Q : ℝ) : ℝ :=
  4 * kB_T * sigma_Q

/-- Positive-frequency PSD ratio after folding the signal to the one-sided convention. -/
noncomputable def snrPerBin (hbar_omega sigma_Q greybody n_H kB_T : ℝ) : ℝ :=
  2 * hawkingNoisePSD hbar_omega sigma_Q greybody n_H /
    johnsonNyquistPSD kB_T sigma_Q

/-! ## Positivity and Monotonicity -/

/-- The Hawking noise PSD is positive when all inputs are positive. -/
theorem hawkingNoisePSD_pos (hbar_omega sigma_Q greybody n_H : ℝ)
    (ho : 0 < hbar_omega) (hs : 0 < sigma_Q)
    (hg : 0 < greybody) (hn : 0 < n_H) :
    0 < hawkingNoisePSD hbar_omega sigma_Q greybody n_H := by
  unfold hawkingNoisePSD; positivity

/-- The Johnson-Nyquist PSD is positive when T and σ_Q are positive. -/
theorem johnsonNyquistPSD_pos (kB_T sigma_Q : ℝ)
    (ht : 0 < kB_T) (hs : 0 < sigma_Q) :
    0 < johnsonNyquistPSD kB_T sigma_Q := by
  unfold johnsonNyquistPSD; positivity

/-- Unit transmission bounds the modeled excess from above at fixed
positive energy, conductance and incident occupation. -/
theorem hawkingNoisePSD_greybody_mono (hbar_omega sigma_Q greybody n_H : ℝ)
    (ho : 0 < hbar_omega) (hs : 0 < sigma_Q) (hn : 0 < n_H)
    (hg1 : greybody ≤ 1) :
    hawkingNoisePSD hbar_omega sigma_Q greybody n_H ≤
    hawkingNoisePSD hbar_omega sigma_Q 1 n_H := by
  unfold hawkingNoisePSD
  have h : 0 < 2 * hbar_omega * sigma_Q * n_H := by positivity
  have := mul_le_mul_of_nonneg_left hg1 h.le
  linarith

/-! ## SNR Structure -/

/-- For nonzero σ_Q and k_BT, the per-bin ratio equals ℏω Γ n_H / (k_BT). -/
theorem snr_sigma_Q_cancels (hbar_omega sigma_Q greybody n_H kB_T : ℝ)
    (hs : sigma_Q ≠ 0) (ht : kB_T ≠ 0) :
    snrPerBin hbar_omega sigma_Q greybody n_H kB_T =
    (hbar_omega * greybody * n_H) / kB_T := by
  unfold snrPerBin hawkingNoisePSD johnsonNyquistPSD
  field_simp
  ring

/-- At fixed frequency, transmission, occupation and ambient temperature,
a common nonzero conductance cancels from the modeled per-bin PSD ratio. -/
theorem snr_independent_of_sigma_Q (hbar_omega sigma_Q1 sigma_Q2 greybody n_H kB_T : ℝ)
    (hs1 : sigma_Q1 ≠ 0) (hs2 : sigma_Q2 ≠ 0) (ht : kB_T ≠ 0) :
    snrPerBin hbar_omega sigma_Q1 greybody n_H kB_T =
    snrPerBin hbar_omega sigma_Q2 greybody n_H kB_T := by
  rw [snr_sigma_Q_cancels _ _ _ _ _ hs1 ht,
      snr_sigma_Q_cancels _ _ _ _ _ hs2 ht]

/-! ## Dimensional Consistency

The following theorem encodes the dimensional analysis that caught
the original error. In SI:

  [ℏω]  = J          = kg·m²/s²
  [σ_Q] = S (siemens) = A²·s³/(kg·m²)
  [Γ]   = 1
  [n_H]  = 1

Product: kg·m²/s² × A²·s³/(kg·m²) = A²·s = A²/Hz  ✓

The old prefactor (2e²/π) had units C² = A²·s², giving
  C² × S × s⁻¹ = A²·s² × A²·s³/(kg·m²) × s⁻¹ = A⁴·s⁴/(kg·m²)
which is NOT A²/Hz.

We formalize this as: the product of unit exponents for mass, length,
time, and current yields exactly [A²·T¹] = [A²/Hz]. -/

/-- Dimensional analysis: the unit exponents of ℏω × σ_Q give A²·s.

    Encode dimensions as (mass, length, time, current) exponent tuples:
      ℏω  → (1, 2, -2, 0)
      σ_Q → (-1, -2, 3, 2)
    Sum:    (0, 0, 1, 2) = A²·s  ✓

    The old e² prefactor would give (0, 0, 2, 2) × (-1, -2, 3, 2) × (0, 0, -1, 0)
    = (-1, -2, 4, 4) ≠ (0, 0, 1, 2).  -/
theorem grapheneNoisePSD_dimensional :
    -- Sum of exponents for (mass, length, time, current):
    -- ℏω: (1, 2, -2, 0)  +  σ_Q: (-1, -2, 3, 2)
    (1 + (-1 : ℤ), 2 + (-2 : ℤ), (-2) + 3, 0 + 2) = ((0 : ℤ), (0 : ℤ), (1 : ℤ), (2 : ℤ)) := by
  norm_num

/-- The old prefactor (e²) has wrong dimensions for a noise PSD.

    e² exponents: (0, 0, 2, 2)  [C² = A²·s²]
    Need: (1, 2, -2, 0)  [J = ℏω]
    These are NOT equal. -/
theorem old_prefactor_wrong_dimensions :
    ((0 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)) ≠ ((1 : ℤ), (2 : ℤ), (-2 : ℤ), (0 : ℤ)) := by
  decide

/-! ## FDT Consistency

For unit transmission the thermal two-sided symmetrized PSD has a vacuum
contribution ℏω σ_Q and a thermal excess 2 ℏω σ_Q n_H. The high-temperature
limit of the full two-sided PSD is 2 k_B T σ_Q, corresponding to the
one-sided classical background 4 k_B T σ_Q. That limit is stated for orientation and
is not proved here. -/

/-- At unit transmission the modeled excess retains the full incident occupation. -/
theorem fdt_consistency (hbar_omega sigma_Q n_H : ℝ) :
    hawkingNoisePSD hbar_omega sigma_Q 1 n_H =
    2 * hbar_omega * sigma_Q * n_H := by
  unfold hawkingNoisePSD; ring

end SKEFTHawking.GrapheneNoiseFormula
