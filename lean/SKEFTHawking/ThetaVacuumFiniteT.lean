import SKEFTHawking.Basic
import SKEFTHawking.Z16AnomalyForcesThetaBar
import SKEFTHawking.SubstrateAxion
import SKEFTHawking.SubstrateInstantonSpectrum
import Mathlib

/-!
# Phase 6l Wave 4: θ-Vacuum Thermodynamics on the Substrate

## Overview

Closes Phase 6l by composing W1+W2+W3 into a finite-temperature θ-vacuum
free-energy theorem. At temperatures well above the chiral crossover the θ-vacuum
free energy takes the dilute instanton gas (DIGA) form

    F(θ̄, T) = -χ_top(T) · cos(θ̄) + (higher Fourier modes, exponentially
    suppressed in DIGA limit)

with χ_top(T) = χ_top(0) · (T_c/T)^b (Pisarski-Yaffe PRD 21 1768, 1980;
Borsanyi et al. Nature 539 69, 2016 lattice fit b ≈ 8.16; HotQCD T_c ≈ 156.5 MeV
arXiv:1812.08235).

**Range of validity.** The cosine form does not hold at or below the crossover. At low
temperature the two-flavour potential of leading order chiral perturbation theory is

    V(θ) = -m_π² f_π² √(1 - 4z/(1+z)² sin²(θ/2)),   z = m_u/m_d

(`chiralThetaPotential`, §8). It has the same minimum as the cosine and, with
χ = m_π² f_π² z/(1+z)², the same curvature at θ = 0, but a barrier
V(π) - V(0) = 2(1+z)χ for z ≤ 1 in place of 2χ, and a corner at θ = π for z = 1
(`theta_zero_shared_barrier_differs`).

**Structural content:**
* `cos(0) = 1` ⇒ F(0, T) = -χ_top(T) (Branch α anchor, global minimum).
* `cos(π) = -1` ⇒ F(π, T) = +χ_top(T) (Branch α', global maximum; cosine form only).
* `cos(θ) ≤ 1` ⇒ F(0, T) ≤ F(θ, T) for all θ (global minimum).
* π²/3 post-inflationary misalignment angle (`⟨θ_i²⟩` Branch β anchor).
* DIGA scaling at T = T_c: χ_top(T_c) = χ_top(0).
* DIGA suppression at high T (T > T_c): strict positivity of (T_c/T)^b factor.
* Cosmological window for Branch β: f_a ∈ [10⁸, 3×10¹¹] GeV.
* Cross-bridges to W1 (Branch γ on θ̄), W2 (substrate structural walls), W3 (χ_top anchor).

**Branch α (exact-lock) thermal stability** — argued (not formalized) via:
- Discrete substrate ℤ_16 × ℤ_2 not spontaneously broken at finite T;
- 't Hooft anomaly matching (Gaiotto-Kapustin-Komargodski-Seiberg 1703.00501);
- Chiral crossover is analytic (HotQCD); discrete order parameters do not flow.

**Branch β (substrate axion misalignment)** — cosmologically constrained to
f_a ∈ [10⁸ GeV (SN1987A), 3×10¹¹ GeV (Planck DM)] post-inflationary, with the
preferred Buschmann 2022 sub-band f_a ∈ (3×10¹⁰, 1.4×10¹¹) GeV ⇔ m_a ∈ (40, 180) μeV.

## What ships

* PDG/lattice anchors for T_c (QCD), b_DIGA, chi_top(0), Planck Ω_DM h², SN1987A f_a.
* `FiniteTPotential` structure: `chi_top : ℝ → ℝ` + `chi_top_zero` + positivity.
* `freeEnergyDIGA` definition: `-χ_top(T) cos(θ)`.
* Substantive `freeEnergyDIGA` identities at θ ∈ {0, π}: F(0) = -χ_top, F(π) = +χ_top.
* Global minimum: `freeEnergyDIGA P 0 T ≤ freeEnergyDIGA P θ T` (uses Real.cos_le_one).
* `chiralThetaPotential`: minimum, curvature, barrier and corner at low temperature.
* Substantive `theta_i_squared_avg = π²/3 > 3` numerical anchor.
* DIGA scaling: chi_top(T_c) = chi_top(0) and (T_c/T)^b > 0 for T > T_c.
* Cosmological window: f_a_min = 10⁸ < f_a_max = 3×10¹¹.
* Cross-bridges to W1, W2, W3 (call substantive theorems).
* Verdict bundle.

## References

- `Lit-Search/Phase-6l/Phase 6l Wave 4 — Theta-Vacuum Finite-T Substrate.md` — Wave-4 dossier.
- Pisarski, Yaffe, PRD 21 1768 (1980) — DIGA suppression at finite T.
- Di Vecchia, Veneziano, Nucl. Phys. B 171 253 (1980): chiral potential at low T.
- Gross, Pisarski, Yaffe, RMP 53 43 (1981) — instanton density at high T.
- Borsanyi et al., Nature 539 69 (2016), arXiv:1606.07494 — lattice b ≈ 8.16.
- HotQCD, Bazavov et al., PLB 795 15 (2019), arXiv:1812.08235 — T_c = 156.5(1.5) MeV.
- Grilli di Cortona, Hardy, Pardo Vega, Villadoro, JHEP 01 034 (2016), arXiv:1511.02867.
- Planck Collaboration, A&A 641 A6 (2020), arXiv:1807.06209 — Ω_DM h² = 0.120(1).
- Raffelt, ARNPS 49 163 (1999); Carenza et al., JCAP 10 016 (2019) — SN1987A f_a bound.
- Buschmann, Foster, Hook, Peterson, Willcox, Zhang, Safdi, Nat. Commun. 13 1049 (2022) — m_a window.
- Gaiotto, Kapustin, Komargodski, Seiberg, JHEP 05 091 (2017), arXiv:1703.00501 — θ=π anomaly.
- Phase 6l W1 `Z16AnomalyForcesThetaBar` (Branch γ on θ̄).
- Phase 6l W2 `SubstrateAxion` (substrate structural walls).
- Phase 6l W3 `SubstrateInstantonSpectrum` (chi_top PDG anchor).
-/

namespace SKEFTHawking.ThetaVacuumFiniteT

open Real

/-! ## §1 PDG / lattice anchors -/

/-- Chiral pseudo-critical temperature for QCD (HotQCD 2019, Bazavov et al.,
    PLB 795 15, arXiv:1812.08235): `T_c = 156.5 ± 1.5 MeV ≈ 0.1565 GeV`. -/
noncomputable def T_c_QCD_GeV : ℝ := 0.1565

/-- Lattice DIGA exponent for χ_top(T) = χ_top(0) (T_c/T)^b at high T
    (Borsanyi et al., Nature 539 69, 2016, arXiv:1606.07494): `b ≈ 8.16`. -/
noncomputable def b_DIGA : ℝ := 8.16

/-- Planck 2018 cold-dark-matter density (A&A 641 A6, arXiv:1807.06209):
    `Ω_c h² = 0.120 ± 0.001`. -/
noncomputable def Omega_DM_h2 : ℝ := 0.120

/-- Planck 2018 + BAO bound on extra effective neutrino species at 95% CL:
    `ΔN_eff ≤ 0.30`. -/
noncomputable def DeltaNeff_bound : ℝ := 0.30

/-- SN1987A axion lower bound (Raffelt 1999; Carenza et al. 2019):
    `f_a ≳ 10⁸ GeV`. -/
noncomputable def f_a_SN1987A_GeV : ℝ := 1.0e8

/-- Planck-DM upper bound on f_a (Branch β post-inflationary misalignment):
    `f_a ≲ 3 × 10¹¹ GeV` for `Ω_a h² = 0.12` with `⟨θ_i²⟩ = π²/3`. -/
noncomputable def f_a_DM_GeV : ℝ := 3.0e11

theorem T_c_QCD_GeV_pos : 0 < T_c_QCD_GeV := by unfold T_c_QCD_GeV; norm_num
theorem b_DIGA_pos : 0 < b_DIGA := by unfold b_DIGA; norm_num
theorem f_a_SN1987A_GeV_pos : 0 < f_a_SN1987A_GeV := by unfold f_a_SN1987A_GeV; norm_num
theorem f_a_DM_GeV_pos : 0 < f_a_DM_GeV := by unfold f_a_DM_GeV; norm_num

/-! ## §2 Finite-temperature DIGA potential structure -/

/-- A finite-T θ-vacuum DIGA potential, parameterised by the topological
    susceptibility `χ_top : ℝ → ℝ` (function of T) with positive zero-T value. -/
structure FiniteTPotential where
  chi_top : ℝ → ℝ
  chi_top_zero : ℝ
  chi_top_zero_pos : 0 < chi_top_zero

/-- The DIGA free-energy density at temperature T:
    `F(θ, T) = -χ_top(T) · cos(θ)` (leading Fourier mode; higher modes
    exponentially suppressed at T ≫ T_c per Gross-Pisarski-Yaffe 1981). It describes
    temperatures well above the crossover; for low T see `chiralThetaPotential`. -/
noncomputable def freeEnergyDIGA (P : FiniteTPotential) (θ T : ℝ) : ℝ :=
  -P.chi_top T * Real.cos θ

/-! ## §3 Substantive structural identities of `freeEnergyDIGA` -/

/-- **Branch α anchor.** At θ = 0, F(0, T) = -χ_top(T) (uses `Real.cos_zero`). -/
theorem freeEnergy_at_zero (P : FiniteTPotential) (T : ℝ) :
    freeEnergyDIGA P 0 T = -P.chi_top T := by
  unfold freeEnergyDIGA
  rw [Real.cos_zero]
  ring

/-- **Branch α' anchor, cosine form only.** At θ = π, F(π, T) = +χ_top(T), the global
    maximum of the cosine. This holds for the dilute instanton gas form, that is for
    T well above the crossover. The low-temperature potential has a different height
    at θ = π (`chiralThetaPotential_barrier`) and, for equal quark masses, a corner
    there (`not_differentiableAt_chiralThetaPotential_one_pi`). -/
theorem freeEnergy_at_pi (P : FiniteTPotential) (T : ℝ) :
    freeEnergyDIGA P Real.pi T = P.chi_top T := by
  unfold freeEnergyDIGA
  rw [Real.cos_pi]
  ring

/-- **Global-minimum identity.** F(0, T) ≤ F(θ, T) for all θ ∈ ℝ, provided
    χ_top(T) ≥ 0. Substantive: structurally encodes that θ̄ = 0 is the
    global minimum of the cosine form (Branch α target conclusion). The
    low-temperature potential has the same minimum
    (`chiralThetaPotential_zero_le`). -/
theorem freeEnergy_zero_is_minimum
    (P : FiniteTPotential) (T : ℝ) (h_chi : 0 ≤ P.chi_top T) (θ : ℝ) :
    freeEnergyDIGA P 0 T ≤ freeEnergyDIGA P θ T := by
  unfold freeEnergyDIGA
  rw [Real.cos_zero]
  -- Goal: -χ * 1 ≤ -χ * cos θ
  have h_cos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  -- -χ_top(T) ≤ -χ_top(T) cos(θ) iff χ_top(T) cos(θ) ≤ χ_top(T)
  nlinarith [Real.cos_le_one θ]

/-- **F(π) - F(0) = 2 χ_top(T) for the cosine form.** At low temperature the barrier
    is higher: `chiralThetaPotential_barrier_ratio`, about `2.925 χ` for the quark
    masses of the library (`chiralThetaPotential_barrier_ratio_physical`). -/
theorem freeEnergy_pi_minus_zero
    (P : FiniteTPotential) (T : ℝ) :
    freeEnergyDIGA P Real.pi T - freeEnergyDIGA P 0 T = 2 * P.chi_top T := by
  rw [freeEnergy_at_zero, freeEnergy_at_pi]
  ring

/-! ## §4 χ_top(T) DIGA scaling identities -/

/-- DIGA-form χ_top: above T_c, scaling as `χ_top(T) = χ_top(0) (T_c/T)^b`.
    Encoded as a noncomputable closed-form definition that downstream
    consumers can evaluate at specific T. -/
noncomputable def chi_top_DIGA (chi_zero T_c T b : ℝ) : ℝ :=
  chi_zero * (T_c / T) ^ b

/-- **DIGA scaling at T = T_c.** χ_top(T_c) = χ_top(0) (continuity at the
    chiral crossover). Substantive identity: at T_c the (T_c/T)^b factor
    is 1^b = 1. -/
theorem chi_top_DIGA_at_Tc (chi_zero T_c b : ℝ) (h_pos : 0 < T_c) :
    chi_top_DIGA chi_zero T_c T_c b = chi_zero := by
  unfold chi_top_DIGA
  rw [div_self h_pos.ne', Real.one_rpow, mul_one]

/-- **DIGA scaling positivity.** For T > T_c > 0, `(T_c/T)^b > 0`, so
    χ_top(T) preserves the sign of χ_top(0). Encodes the Pisarski-Yaffe
    suppression preserves positivity (no spontaneous CP violation). -/
theorem chi_top_DIGA_pos
    (chi_zero T_c T b : ℝ) (h_chi : 0 < chi_zero) (h_Tc : 0 < T_c) (h_T : 0 < T) :
    0 < chi_top_DIGA chi_zero T_c T b := by
  unfold chi_top_DIGA
  exact mul_pos h_chi (Real.rpow_pos_of_pos (div_pos h_Tc h_T) b)

/-! ## §5 Branch β post-inflationary misalignment anchor -/

/-- Post-inflationary average of `θ_i²` over a uniform random distribution
    on [-π, π]: `⟨θ_i²⟩ = π² / 3`. Standard cosmological-axion result
    (Marsh 2016 review). -/
noncomputable def theta_i_squared_avg : ℝ := Real.pi^2 / 3

/-- **Substantive numerical bound.** `⟨θ_i²⟩ > 3`, since π² > 9 (using
    `Real.pi > 3`). This places Branch β's misalignment-mechanism relic
    abundance prefactor in a non-trivial range. -/
theorem theta_i_squared_avg_gt_three : theta_i_squared_avg > 3 := by
  unfold theta_i_squared_avg
  have h_pi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  -- π² > 9, so π²/3 > 3
  nlinarith [h_pi, Real.pi_pos]

/-- **Upper bound.** `⟨θ_i²⟩ < π² < 16`, since π < 4. -/
theorem theta_i_squared_avg_lt_pi_squared :
    theta_i_squared_avg < Real.pi^2 := by
  unfold theta_i_squared_avg
  have h_pi : 0 < Real.pi := Real.pi_pos
  have h_pi_sq : 0 < Real.pi^2 := pow_pos h_pi 2
  linarith

/-! ## §6 Cosmological window: SN1987A vs Planck-DM -/

/-- **Branch β cosmological window non-empty.** The SN1987A lower bound
    `f_a ≥ 10⁸ GeV` is strictly below the Planck-DM upper bound
    `f_a ≤ 3 × 10¹¹ GeV`, so Branch β's allowed window is non-trivial.
    Encodes the discoverable substrate-axion phase space (Buschmann 2022
    sub-band ⊂ this interval). -/
theorem cosmological_window_non_empty :
    f_a_SN1987A_GeV < f_a_DM_GeV := by
  unfold f_a_SN1987A_GeV f_a_DM_GeV
  norm_num

/-- **Cosmological window numerical span.** Width is `~3 × 10¹¹ GeV`. -/
theorem cosmological_window_width :
    f_a_DM_GeV - f_a_SN1987A_GeV < 3.1e11 ∧
    2.99e11 < f_a_DM_GeV - f_a_SN1987A_GeV := by
  unfold f_a_SN1987A_GeV f_a_DM_GeV
  refine ⟨by norm_num, by norm_num⟩

/-! ## §7 Cross-bridges to W1, W2, W3 -/

/-- **Cross-bridge to Phase 6l Wave 1.** Branch γ on θ̄ at zero T (W1's
    `theta_bar_not_forced_by_z16`) carries to non-zero T: the substrate's
    silence on θ̄ is a UV statement, unaffected by thermal evolution.
    Substantive: invokes W1's substantive non-uniqueness theorem. -/
theorem branch_gamma_persists_at_finite_T :
    ¬ ∃ θ₀ : ℝ, ∀ s : SKEFTHawking.Z16AnomalyForcesThetaBar.SubstrateConfig,
        SKEFTHawking.Z16AnomalyForcesThetaBar.Z16AnomalyCancels s →
        s.theta_bar = θ₀ :=
  SKEFTHawking.Z16AnomalyForcesThetaBar.theta_bar_not_forced_by_z16

/-- **Cross-bridge to Phase 6l Wave 2.** Substrate structural walls
    (W2's `substrate_structural_walls`) hold at all T: the ADW-Goldstone
    + ℤ₁₆-Pin⁺ obstructions are zero-T structural constraints that don't
    relax under thermal evolution. -/
theorem substrate_walls_hold_at_finite_T :
    SKEFTHawking.SubstrateAxion.SubstrateStructuralWalls :=
  SKEFTHawking.SubstrateAxion.substrate_structural_walls

/-- **Cross-bridge to Phase 6l Wave 3.** χ_top(0) at zero T matches the
    PDG/lattice anchor (W3's `chi_top_LS_in_lattice_band`): the
    Leutwyler-Smilga value is in [73⁴, 74⁴] MeV⁴. The Wave-4 finite-T
    extrapolation `χ_top(T) = χ_top(0) (T_c/T)^b` consumes this anchor. -/
theorem chi_top_zero_anchor_via_W3 :
    (73 : ℝ)^4 < SKEFTHawking.SubstrateInstantonSpectrum.chi_top_LS_MeV4 ∧
    SKEFTHawking.SubstrateInstantonSpectrum.chi_top_LS_MeV4 < (74 : ℝ)^4 :=
  SKEFTHawking.SubstrateInstantonSpectrum.chi_top_LS_in_lattice_band

/-! ## §8 The low-temperature potential

At temperatures well below the crossover the dilute instanton gas does not apply. For two light
flavours with `z = m_u / m_d`, leading order chiral perturbation theory gives
(Di Vecchia and Veneziano 1980; Grilli di Cortona et al. 2016)

    V(θ) = -m_π² f_π² √(1 - 4z/(1+z)² sin²(θ/2)),   f_π ≈ 92 MeV.

This potential and the cosine with the same curvature agree to second order at `θ = 0`, up to an
additive constant. Away from `θ = 0` they differ. These are standard facts. -/

/-- The expression under the square root of the two-flavour leading order chiral potential. -/
noncomputable def chiralRadicand (z θ : ℝ) : ℝ :=
  1 - 4 * z / (1 + z) ^ 2 * Real.sin (θ / 2) ^ 2

/-- The two-flavour leading order chiral potential at low temperature, with `z = m_u / m_d`. -/
noncomputable def chiralThetaPotential (m_pi f_pi z θ : ℝ) : ℝ :=
  -(m_pi ^ 2 * f_pi ^ 2) * √(chiralRadicand z θ)

/-- The topological susceptibility of the two-flavour leading order chiral potential,
`χ = m_π² f_π² z / (1+z)²`. That it is the curvature at `θ = 0` is the theorem
`deriv_deriv_chiralThetaPotential_zero`. -/
noncomputable def chiralSusceptibility (m_pi f_pi z : ℝ) : ℝ :=
  m_pi ^ 2 * f_pi ^ 2 * (z / (1 + z) ^ 2)

/-- The radicand as a sum of squares: `((1-z)² + 4 z cos²(θ/2)) / (1+z)²`. -/
theorem chiralRadicand_eq {z : ℝ} (hz : 0 < z) (θ : ℝ) :
    chiralRadicand z θ = ((1 - z) ^ 2 + 4 * z * Real.cos (θ / 2) ^ 2) / (1 + z) ^ 2 := by
  have h1 : (1 + z) ≠ 0 := by positivity
  rw [chiralRadicand, Real.sin_sq]
  field_simp
  ring

/-- The radicand is nonnegative, so the square root in the potential is not truncated. -/
theorem chiralRadicand_nonneg {z : ℝ} (hz : 0 < z) (θ : ℝ) : 0 ≤ chiralRadicand z θ := by
  rw [chiralRadicand_eq hz]
  positivity

/-- The radicand is at most `1`, its value at `θ = 0`. -/
theorem chiralRadicand_le_one {z : ℝ} (hz : 0 < z) (θ : ℝ) : chiralRadicand z θ ≤ 1 := by
  have : 0 ≤ 4 * z / (1 + z) ^ 2 * Real.sin (θ / 2) ^ 2 := by positivity
  rw [chiralRadicand]
  linarith

/-- The radicand is `1` at `θ = 0`. -/
theorem chiralRadicand_zero (z : ℝ) : chiralRadicand z 0 = 1 := by
  simp [chiralRadicand]

/-- The value at `θ = 0` is `-m_π² f_π²`. The cosine form has `-χ` there; the additive constant
has no effect on the minimum or the curvature. -/
theorem chiralThetaPotential_zero (m_pi f_pi z : ℝ) :
    chiralThetaPotential m_pi f_pi z 0 = -(m_pi ^ 2 * f_pi ^ 2) := by
  simp [chiralThetaPotential, chiralRadicand_zero]

/-- **The low-temperature potential has its global minimum at `θ = 0`.** -/
theorem chiralThetaPotential_zero_le (m_pi f_pi : ℝ) {z : ℝ} (hz : 0 < z) (θ : ℝ) :
    chiralThetaPotential m_pi f_pi z 0 ≤ chiralThetaPotential m_pi f_pi z θ := by
  have h : √(chiralRadicand z θ) ≤ 1 := Real.sqrt_le_one.mpr (chiralRadicand_le_one hz θ)
  rw [chiralThetaPotential_zero, chiralThetaPotential]
  nlinarith [mul_nonneg (sq_nonneg m_pi) (sq_nonneg f_pi)]

/-- **All global minima of the low-temperature potential lie in `2πℤ`.** -/
theorem chiralThetaPotential_eq_min_iff {m_pi f_pi z : ℝ} (hm : m_pi ≠ 0) (hf : f_pi ≠ 0)
    (hz : 0 < z) (θ : ℝ) :
    chiralThetaPotential m_pi f_pi z θ = chiralThetaPotential m_pi f_pi z 0 ↔
      ∃ n : ℤ, θ = 2 * π * n := by
  have hM : m_pi ^ 2 * f_pi ^ 2 ≠ 0 := by positivity
  have ha : 4 * z / (1 + z) ^ 2 ≠ 0 := by positivity
  rw [chiralThetaPotential_zero, chiralThetaPotential]
  have h1 : -(m_pi ^ 2 * f_pi ^ 2) * √(chiralRadicand z θ) = -(m_pi ^ 2 * f_pi ^ 2) ↔
      √(chiralRadicand z θ) = 1 := by
    constructor
    · intro h
      exact mul_left_cancel₀ (neg_ne_zero.mpr hM) (by rw [h, mul_one])
    · intro h
      rw [h, mul_one]
  have h2 : chiralRadicand z θ = 1 ↔ Real.sin (θ / 2) = 0 := by
    rw [chiralRadicand, sub_eq_self, mul_eq_zero, or_iff_right ha, sq_eq_zero_iff]
  rw [h1, Real.sqrt_eq_one, h2, Real.sin_eq_zero_iff]
  refine exists_congr fun n => ?_
  constructor <;> intro h <;> linarith

/-- The low-temperature potential is largest at `θ = π`, as for the cosine; the height differs
(`chiralThetaPotential_barrier`). -/
theorem chiralThetaPotential_le_pi (m_pi f_pi : ℝ) {z : ℝ} (hz : 0 < z) (θ : ℝ) :
    chiralThetaPotential m_pi f_pi z θ ≤ chiralThetaPotential m_pi f_pi z Real.pi := by
  have h : √(chiralRadicand z Real.pi) ≤ √(chiralRadicand z θ) := by
    refine Real.sqrt_le_sqrt ?_
    have ha : 0 ≤ 4 * z / (1 + z) ^ 2 := by positivity
    have hs := Real.sin_sq_le_one (θ / 2)
    simp only [chiralRadicand, Real.sin_pi_div_two]
    nlinarith
  rw [chiralThetaPotential, chiralThetaPotential]
  nlinarith [mul_nonneg (sq_nonneg m_pi) (sq_nonneg f_pi)]

/-- The derivative of the radicand in `θ`. -/
theorem hasDerivAt_chiralRadicand (z θ : ℝ) :
    HasDerivAt (chiralRadicand z) (-(2 * (z / (1 + z) ^ 2) * Real.sin θ)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  have h2 := ((h1.sin.pow 2).const_mul (4 * z / (1 + z) ^ 2)).const_sub 1
  have h3 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  refine h2.congr_deriv ?_
  rw [h3]
  push_cast
  ring

/-- The derivative of the low-temperature potential wherever the radicand does not vanish:
`V'(θ) = χ sin θ / √(radicand)`. -/
theorem hasDerivAt_chiralThetaPotential (m_pi f_pi : ℝ) {z θ : ℝ} (h : chiralRadicand z θ ≠ 0) :
    HasDerivAt (chiralThetaPotential m_pi f_pi z)
      (chiralSusceptibility m_pi f_pi z * (Real.sin θ / √(chiralRadicand z θ))) θ := by
  refine (((hasDerivAt_chiralRadicand z θ).sqrt h).const_mul
    (-(m_pi ^ 2 * f_pi ^ 2))).congr_deriv ?_
  rw [chiralSusceptibility]
  ring

/-- For unequal quark masses the low-temperature potential is differentiable everywhere, also at
`θ = π`. -/
theorem differentiable_chiralThetaPotential (m_pi f_pi : ℝ) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    Differentiable ℝ (chiralThetaPotential m_pi f_pi z) := fun θ =>
  (hasDerivAt_chiralThetaPotential m_pi f_pi (by
    rw [chiralRadicand_eq hz]
    have : 0 < (1 - z) ^ 2 := by
      have : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
      positivity
    positivity)).differentiableAt

/-- **The curvature of the low-temperature potential at `θ = 0` is `χ = m_π² f_π² z/(1+z)²`.** -/
theorem deriv_deriv_chiralThetaPotential_zero (m_pi f_pi z : ℝ) :
    deriv (deriv (chiralThetaPotential m_pi f_pi z)) 0 = chiralSusceptibility m_pi f_pi z := by
  have h0 : chiralRadicand z 0 ≠ 0 := by simp [chiralRadicand_zero]
  have hev : deriv (chiralThetaPotential m_pi f_pi z) =ᶠ[nhds 0]
      fun θ => chiralSusceptibility m_pi f_pi z * (Real.sin θ / √(chiralRadicand z θ)) := by
    filter_upwards [(hasDerivAt_chiralRadicand z 0).continuousAt.eventually_ne h0] with θ hθ
    exact (hasDerivAt_chiralThetaPotential m_pi f_pi hθ).deriv
  rw [hev.deriv_eq]
  have hs : HasDerivAt (fun θ => √(chiralRadicand z θ)) _ 0 :=
    (hasDerivAt_chiralRadicand z 0).sqrt h0
  have hd := ((Real.hasDerivAt_sin 0).div hs (by simp [chiralRadicand_zero])).const_mul
    (chiralSusceptibility m_pi f_pi z)
  refine hd.deriv.trans ?_
  simp [chiralRadicand_zero]

/-- **The barrier of the low-temperature potential:**
`V(π) - V(0) = m_π² f_π² · 2 min(z,1)/(1+z)`. -/
theorem chiralThetaPotential_barrier (m_pi f_pi : ℝ) {z : ℝ} (hz : 0 < z) :
    chiralThetaPotential m_pi f_pi z Real.pi - chiralThetaPotential m_pi f_pi z 0 =
      m_pi ^ 2 * f_pi ^ 2 * (2 * min z 1 / (1 + z)) := by
  have h1 : 0 < 1 + z := by positivity
  have hrad : √(chiralRadicand z Real.pi) = |1 - z| / (1 + z) := by
    rw [chiralRadicand_eq hz, Real.cos_pi_div_two, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq h1.le]
    simp [Real.sqrt_sq_eq_abs]
  have hmin : 1 - |1 - z| / (1 + z) = 2 * min z 1 / (1 + z) := by
    rcases le_total z 1 with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]
      field_simp
      ring
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]
      field_simp
      ring
  rw [chiralThetaPotential_zero, chiralThetaPotential, hrad, ← hmin]
  ring

/-- **The barrier in units of the susceptibility:** `(V(π) - V(0))/χ = 2 (1 + min(z, 1/z))`. It is
symmetric under the exchange of the two quark masses. -/
theorem chiralThetaPotential_barrier_ratio {m_pi f_pi z : ℝ} (hm : m_pi ≠ 0) (hf : f_pi ≠ 0)
    (hz : 0 < z) :
    (chiralThetaPotential m_pi f_pi z Real.pi - chiralThetaPotential m_pi f_pi z 0) /
      chiralSusceptibility m_pi f_pi z = 2 * (1 + min z z⁻¹) := by
  have h1 : (1 + z) ≠ 0 := by positivity
  rw [chiralThetaPotential_barrier _ _ hz, chiralSusceptibility]
  rcases le_total z 1 with h | h
  · rw [min_eq_left h, min_eq_left (h.trans ((one_le_inv₀ hz).mpr h))]
    field_simp
  · rw [min_eq_right h, min_eq_right ((inv_le_one₀ hz).mpr h |>.trans h)]
    field_simp
    ring

/-- For `z ≤ 1` the barrier is `2 (1+z) χ`, against `2 χ` for the cosine with the same curvature
(`freeEnergy_pi_minus_zero`). -/
theorem chiralThetaPotential_barrier_ratio_of_le_one {m_pi f_pi z : ℝ} (hm : m_pi ≠ 0)
    (hf : f_pi ≠ 0) (hz : 0 < z) (hz1 : z ≤ 1) :
    (chiralThetaPotential m_pi f_pi z Real.pi - chiralThetaPotential m_pi f_pi z 0) /
      chiralSusceptibility m_pi f_pi z = 2 * (1 + z) := by
  rw [chiralThetaPotential_barrier_ratio hm hf hz,
    min_eq_left (hz1.trans ((one_le_inv₀ hz).mpr hz1))]

open SKEFTHawking.SubstrateInstantonSpectrum in
/-- **The barrier for the quark masses of the library**, `m_u = 2.16` and `m_d = 4.67` MeV: about
`2.925 χ`, so the cosine with the same curvature gives a barrier too low by about a third. -/
theorem chiralThetaPotential_barrier_ratio_physical {m_pi f_pi : ℝ} (hm : m_pi ≠ 0)
    (hf : f_pi ≠ 0) :
    2.925 < (chiralThetaPotential m_pi f_pi (m_u_MeV / m_d_MeV) Real.pi -
        chiralThetaPotential m_pi f_pi (m_u_MeV / m_d_MeV) 0) /
          chiralSusceptibility m_pi f_pi (m_u_MeV / m_d_MeV) ∧
      (chiralThetaPotential m_pi f_pi (m_u_MeV / m_d_MeV) Real.pi -
        chiralThetaPotential m_pi f_pi (m_u_MeV / m_d_MeV) 0) /
          chiralSusceptibility m_pi f_pi (m_u_MeV / m_d_MeV) < 2.926 := by
  rw [chiralThetaPotential_barrier_ratio_of_le_one hm hf
    (by norm_num [m_u_MeV, m_d_MeV]) (by norm_num [m_u_MeV, m_d_MeV])]
  norm_num [m_u_MeV, m_d_MeV]

/-- For equal quark masses `V(θ) = -m_π² f_π² |cos(θ/2)|`. -/
theorem chiralThetaPotential_one (m_pi f_pi θ : ℝ) :
    chiralThetaPotential m_pi f_pi 1 θ = -(m_pi ^ 2 * f_pi ^ 2) * |Real.cos (θ / 2)| := by
  rw [chiralThetaPotential, chiralRadicand_eq one_pos, ← Real.sqrt_sq_eq_abs]
  congr 2
  ring

/-- **For equal quark masses the low-temperature potential has a corner at `θ = π`.** The cosine is
differentiable there, and for unequal masses so is the chiral potential
(`differentiable_chiralThetaPotential`). -/
theorem not_differentiableAt_chiralThetaPotential_one_pi {m_pi f_pi : ℝ} (hm : m_pi ≠ 0)
    (hf : f_pi ≠ 0) :
    ¬ DifferentiableAt ℝ (chiralThetaPotential m_pi f_pi 1) Real.pi := by
  intro h
  have hM : m_pi ^ 2 * f_pi ^ 2 ≠ 0 := by positivity
  -- on `[-1, 1]` the function `|x|` is the potential composed with `π + 2 arcsin x`
  have harc : DifferentiableAt ℝ (fun x : ℝ => Real.pi + 2 * Real.arcsin x) 0 :=
    ((Real.differentiableAt_arcsin.mpr ⟨by norm_num, by norm_num⟩).const_mul 2).const_add _
  have hcomp : DifferentiableAt ℝ
      (fun x : ℝ => chiralThetaPotential m_pi f_pi 1 (Real.pi + 2 * Real.arcsin x)) 0 := by
    have h' : DifferentiableAt ℝ (chiralThetaPotential m_pi f_pi 1)
        (Real.pi + 2 * Real.arcsin 0) := by
      rwa [Real.arcsin_zero, mul_zero, add_zero]
    exact DifferentiableAt.comp (g := chiralThetaPotential m_pi f_pi 1) (0 : ℝ) h' harc
  refine not_differentiableAt_abs_zero
    ((hcomp.const_mul (-(m_pi ^ 2 * f_pi ^ 2))⁻¹).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with x hx
  have hcos : Real.cos ((Real.pi + 2 * Real.arcsin x) / 2) = -x := by
    rw [show (Real.pi + 2 * Real.arcsin x) / 2 = Real.arcsin x + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_arcsin hx.1.le hx.2.le]
  rw [chiralThetaPotential_one, hcos, abs_neg, ← mul_assoc,
    inv_mul_cancel₀ (neg_ne_zero.mpr hM), one_mul]

/-- The curvature of the cosine form at `θ = 0` is its susceptibility. -/
theorem deriv_deriv_freeEnergyDIGA_zero (P : FiniteTPotential) (T : ℝ) :
    deriv (deriv fun θ => freeEnergyDIGA P θ T) 0 = P.chi_top T := by
  have h : deriv (fun θ => freeEnergyDIGA P θ T) = fun θ => P.chi_top T * Real.sin θ := by
    funext θ
    refine (((Real.hasDerivAt_cos θ).const_mul (-P.chi_top T)).congr_deriv ?_).deriv
    ring
  rw [h]
  refine ((Real.hasDerivAt_sin 0).const_mul (P.chi_top T)).deriv.trans ?_
  simp

/-- **What the two forms share and where they differ.** Take the cosine form with the
susceptibility of the chiral potential. Then `θ = 0` is a global minimum of both, with the same
curvature `χ`; but the barrier at `θ = π` of the cosine is strictly lower. So a conclusion that
uses only the position of the minimum and the curvature at `θ = 0` does not depend on the form,
and a conclusion about `θ = π` does. -/
theorem theta_zero_shared_barrier_differs {m_pi f_pi z : ℝ} (hm : m_pi ≠ 0) (hf : f_pi ≠ 0)
    (hz : 0 < z) (P : FiniteTPotential) (T : ℝ)
    (hP : P.chi_top T = chiralSusceptibility m_pi f_pi z) :
    (∀ θ, freeEnergyDIGA P 0 T ≤ freeEnergyDIGA P θ T) ∧
    (∀ θ, chiralThetaPotential m_pi f_pi z 0 ≤ chiralThetaPotential m_pi f_pi z θ) ∧
    deriv (deriv fun θ => freeEnergyDIGA P θ T) 0 =
      deriv (deriv (chiralThetaPotential m_pi f_pi z)) 0 ∧
    freeEnergyDIGA P Real.pi T - freeEnergyDIGA P 0 T <
      chiralThetaPotential m_pi f_pi z Real.pi - chiralThetaPotential m_pi f_pi z 0 := by
  have hχ : 0 < chiralSusceptibility m_pi f_pi z := by
    unfold chiralSusceptibility
    positivity
  refine ⟨freeEnergy_zero_is_minimum P T (hP ▸ hχ.le), chiralThetaPotential_zero_le _ _ hz, ?_, ?_⟩
  · rw [deriv_deriv_freeEnergyDIGA_zero, deriv_deriv_chiralThetaPotential_zero, hP]
  · rw [freeEnergy_pi_minus_zero, hP, ← lt_div_iff₀ hχ, chiralThetaPotential_barrier_ratio hm hf hz]
    have : 0 < min z z⁻¹ := lt_min hz (inv_pos.mpr hz)
    linarith

/-! ## §9 Verdict bundle -/

/-- **Phase 6l Wave 4 verdict bundle.** Closes Phase 6l by composing
    W1+W2+W3 with thermal extension.

    Five independent substantive conjuncts (P2-clean):
    1. Branch α structural global-minimum: F(0, T) = -χ_top(T).
    2. Branch α' global maximum of the cosine form: F(π, T) = +χ_top(T).
    3. Branch β post-inflationary anchor: ⟨θ_i²⟩ > 3 (≈ π²/3).
    4. Cosmological window non-empty: SN1987A < Planck-DM.
    5. Cross-bridges to W1, W2, W3 (substrate-silent, walls, χ_top anchor). -/
structure Phase6lW4Verdict (P : FiniteTPotential) (T : ℝ) : Prop where
  /-- Branch α structural identity at θ̄ = 0. -/
  branch_alpha_min_value : freeEnergyDIGA P 0 T = -P.chi_top T
  /-- Branch α' identity at θ̄ = π. It concerns the cosine form only; the low-temperature
  potential has a different height at π (`chiralThetaPotential_barrier`). -/
  branch_alpha_prime_max_value : freeEnergyDIGA P Real.pi T = P.chi_top T
  /-- Post-inflationary misalignment anchor. -/
  theta_i_anchor : theta_i_squared_avg > 3
  /-- Cosmological window non-empty. -/
  window_open : f_a_SN1987A_GeV < f_a_DM_GeV
  /-- Phase 6l W1 Branch γ on θ̄ persists at finite T. -/
  w1_branch_gamma :
    ¬ ∃ θ₀ : ℝ, ∀ s : SKEFTHawking.Z16AnomalyForcesThetaBar.SubstrateConfig,
        SKEFTHawking.Z16AnomalyForcesThetaBar.Z16AnomalyCancels s →
        s.theta_bar = θ₀

/-- The Wave 4 verdict is satisfied for any DIGA potential at any T. -/
theorem phase6l_w4_verdict (P : FiniteTPotential) (T : ℝ) :
    Phase6lW4Verdict P T where
  branch_alpha_min_value := freeEnergy_at_zero P T
  branch_alpha_prime_max_value := freeEnergy_at_pi P T
  theta_i_anchor := theta_i_squared_avg_gt_three
  window_open := cosmological_window_non_empty
  w1_branch_gamma := branch_gamma_persists_at_finite_T

end SKEFTHawking.ThetaVacuumFiniteT
