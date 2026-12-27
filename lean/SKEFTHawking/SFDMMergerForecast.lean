/-
Superfluid dark matter in cluster mergers: compression and lensing estimate

Compression of a Berezhiani–Khoury condensate across a steady plane front, and
the signal-to-noise of the weak-lensing feature it would leave. The front is an
assumption. Berezhiani and Khoury do not derive one, and for the Bullet cluster
they expect dissipation between the superfluid cores to be suppressed
(arXiv:1507.01019, section 9). For infall much faster than sound,
arXiv:2505.23900, section 5.1, treats the collision as scattering of single
particles.

## Contents

1. **Equation of state.** The pressure `(2Λ/3)(2mμ)^{3/2}` gives
   `P = ρ³/(12Λ²m⁶)` and `dP/dρ = 2μ/m` (`condensate_equation_of_state`,
   `condensate_sound_speed_sq`), so the effective index is 3
   (`effectiveIndex_polytropic`).
2. **Velocity threshold.** Infall speed against sound speed for five mergers.
   The outcome depends on which halo supplies the sound speed
   (`merger_regime_depends_on_halo`).
3. **Compression across a front.** The three conservation laws give the ratio
   `(γ+1)M²/((γ-1)M²+2)` (`density_jump_of_conservation`). Mass and momentum
   balance, with a pressure behind the front no lower than that of the cold
   fluid at the same density, give `r(r² + r + 1) ≤ 3M²` (`compression_bound`).
   `M` is the Mach number of the front. It equals infall speed over sound speed
   for a steady bow shock on its axis, and differs for a plane collision.
4. **Compression for a given collision speed.** For the adiabatic ratio of
   index 3, a front that sets the fluid into motion at speed `w` has excess
   `w/√(w² + c²)` (`excess_of_driven_speed`). In general the ratio obeys
   `c²(r³-1)(r-1) ≤ 3w²r` (`compression_bound_driven`).
5. **Signal-to-noise.** Scaling with the size of the feature
   (`lensing_snr_scales`) and the number of clusters for 3σ (`three_sigma_iff`).

## Primary sources

- Berezhiani, Khoury (2015), Theory of dark matter superfluidity, PRD 92, 103510
- Berezhiani, Cintia, De Luca, Khoury (2025), arXiv:2505.23900
-/

import Mathlib
import SKEFTHawking.Basic
import SKEFTHawking.AcousticMetric

namespace SKEFTHawking.SFDMMergerForecast

/-! ## 1. Parameters

Values for `m = 0.6 eV` and `Λ = 0.2 meV`, eq. (46) of arXiv:1507.01019. Sound
speeds are central values.
-/

/-- BK fiducial DM mass (0.6 eV). Units: eV. -/
def m_DM_eV_fiducial : ℚ := 6 / 10

/-- BK fiducial MOND coupling scale (0.2 meV). Units: meV. -/
def Lambda_meV_fiducial : ℚ := 2 / 10

/-- Sound speed at `10¹⁴ M☉` (sub-cluster), in km/s: arXiv:1507.01019, section 9. -/
def c_s_subcluster_kms_fiducial : ℚ := 1400

/-- Sound speed at `10¹³ M☉` (group), in km/s. It follows from the value at
`10¹⁴ M☉` with the scaling `c_s ∝ M^{2/5}` of a condensate with `P ∝ ρ³`. -/
def c_s_group_kms_fiducial : ℚ := 557

/-- Sound speed at `10¹² M☉` (galaxy), in km/s: arXiv:1507.01019, section 11. -/
def c_s_galaxy_kms_fiducial : ℚ := 220

/-- Sound speed at `10¹⁵ M☉` (main cluster), in km/s: arXiv:1507.01019,
section 9, which assumes that a significant part of the halo is condensed. -/
def c_s_main_cluster_kms : ℚ := 3500

/-- Condensate fraction at `10¹⁴ h⁻¹ M☉` (sub-cluster), from eqs. (17) and (18)
of arXiv:1507.01019 at redshift zero. Eq. (18) holds for free particles only. -/
def condensate_frac_subcluster : ℚ := 59 / 100

/-- Condensate fraction at `10¹⁵ M☉` (main cluster): zero, because eq. (17)
gives `T > T_c`. -/
def condensate_frac_main_cluster : ℚ := 0

/-- Condensate fraction at `10¹³ h⁻¹ M☉` (group), from the same equations. -/
def condensate_frac_group : ℚ := 96 / 100

theorem c_s_subcluster_pos : 0 < c_s_subcluster_kms_fiducial := by
  unfold c_s_subcluster_kms_fiducial; norm_num

theorem subcluster_faster_than_group :
    c_s_group_kms_fiducial < c_s_subcluster_kms_fiducial := by
  unfold c_s_subcluster_kms_fiducial c_s_group_kms_fiducial; norm_num

theorem group_faster_than_galaxy :
    c_s_galaxy_kms_fiducial < c_s_group_kms_fiducial := by
  unfold c_s_galaxy_kms_fiducial c_s_group_kms_fiducial; norm_num

/-- The sound speeds increase with halo mass: galaxy < group < sub-cluster. -/
theorem c_s_monotone_in_halo_mass :
    c_s_galaxy_kms_fiducial < c_s_group_kms_fiducial ∧
    c_s_group_kms_fiducial < c_s_subcluster_kms_fiducial := by
  exact ⟨group_faster_than_galaxy, subcluster_faster_than_group⟩

/-! ## 2. Equation of state and sound speed

The pressure of the condensate at chemical potential `μ` is
`(2Λ/3)(2mμ)^{3/2}`, and its density is `m dP/dμ`. Both the cubic equation of
state and the sound speed follow.
-/

/-- Pressure of the condensate at chemical potential `μ`. -/
noncomputable def condensatePressure (Λ m μ : ℝ) : ℝ := 2 * Λ / 3 * Real.sqrt (2 * m * μ) ^ 3

/-- Mass density of the condensate, `m dP/dμ`. -/
noncomputable def condensateDensity (Λ m μ : ℝ) : ℝ := m * deriv (condensatePressure Λ m) μ

/-- The density is `2m²Λ√(2mμ)`. -/
theorem condensateDensity_eq (Λ : ℝ) {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    condensateDensity Λ m μ = 2 * m ^ 2 * Λ * Real.sqrt (2 * m * μ) := by
  have hx : 0 < 2 * m * μ := by positivity
  have h1 : HasDerivAt (fun y : ℝ => 2 * m * y) (2 * m) μ := by
    simpa using (hasDerivAt_id μ).const_mul (2 * m)
  have h2 := ((h1.sqrt hx.ne').pow 3).const_mul (2 * Λ / 3)
  have h3 : deriv (condensatePressure Λ m) μ = _ := h2.deriv
  unfold condensateDensity
  rw [h3]
  have hs : Real.sqrt (2 * m * μ) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  norm_num
  field_simp

/-- The equation of state is `P = ρ³/(12Λ²m⁶)`. -/
theorem condensate_equation_of_state {Λ m μ : ℝ} (hΛ : 0 < Λ) (hm : 0 < m) (hμ : 0 < μ) :
    condensatePressure Λ m μ = 1 / (12 * Λ ^ 2 * m ^ 6) * condensateDensity Λ m μ ^ 3 := by
  rw [condensateDensity_eq Λ hm hμ]
  unfold condensatePressure
  field_simp
  ring

/-- SFDM sound speed squared from BK chemical potential μ and DM mass m:
`c_s² = 2μ/m`. For `μ > 0, m > 0` the sound speed is real and positive. -/
noncomputable def sfdm_sound_speed_sq (mu m : ℝ) : ℝ := 2 * mu / m

/-- The sound speed squared is positive for `μ > 0`, `m > 0`. -/
theorem sfdm_sound_speed_sq_pos {mu m : ℝ} (hmu : 0 < mu) (hm : 0 < m) :
    0 < sfdm_sound_speed_sq mu m := by
  unfold sfdm_sound_speed_sq
  exact div_pos (by linarith) hm

/-- Scaling: doubling μ doubles `c_s²`. -/
theorem sfdm_sound_speed_sq_linear_mu (k mu m : ℝ) (hm : m ≠ 0) :
    sfdm_sound_speed_sq (k * mu) m = k * sfdm_sound_speed_sq mu m := by
  unfold sfdm_sound_speed_sq
  field_simp

/-- Inverse scaling in `m`: halving the DM mass doubles `c_s²`. -/
theorem sfdm_sound_speed_sq_inverse_m (mu m : ℝ) (hm : m ≠ 0) :
    2 * sfdm_sound_speed_sq mu (2 * m) = sfdm_sound_speed_sq mu m := by
  unfold sfdm_sound_speed_sq
  field_simp

/-! ## 3. Velocity threshold

A superfluid moving below its sound speed does not dissipate into phonons. For
merging halos this covers the superfluid components only: Berezhiani and Khoury
expect the normal components to interact and to leave a second mass peak near
the X-ray gas. Condensates with two-body interactions have a threshold as well,
at about 100 km/s (arXiv:1507.01019, footnote 10).
-/

/-- A cluster-merger regime, classified by the Landau criterion:
whether the infall speed exceeds the phonon sound speed. -/
inductive MergerRegime where
  /-- `v_infall < c_s` — the superfluid components pass through each other. -/
  | Subsonic
  /-- `v_infall = c_s` — marginal. -/
  | Sonic
  /-- `v_infall > c_s` — dissipation into phonons is possible. -/
  | Supersonic
  deriving DecidableEq, Inhabited

/-- Classify a merger by Landau criterion. Purely rational arithmetic. -/
def landau_classify (v_infall_kms c_s_kms : ℚ) : MergerRegime :=
  if v_infall_kms < c_s_kms then .Subsonic
  else if v_infall_kms = c_s_kms then .Sonic
  else .Supersonic

/-- An infall slower than sound is subsonic. -/
theorem landau_subsonic (v_infall_kms c_s_kms : ℚ)
    (h : v_infall_kms < c_s_kms) :
    landau_classify v_infall_kms c_s_kms = .Subsonic := by
  unfold landau_classify; simp [h]

/-- An infall faster than sound is supersonic. -/
theorem landau_supersonic (v_infall_kms c_s_kms : ℚ)
    (h : c_s_kms < v_infall_kms) :
    landau_classify v_infall_kms c_s_kms = .Supersonic := by
  unfold landau_classify; simp [not_lt.mpr (le_of_lt h), ne_of_gt h]

/-! ## 4. Five merging clusters

The speed of the Bullet Cluster is the estimate quoted in arXiv:1507.01019,
section 9. The other four are inputs collected for this project, and the
theorems below hold for the values as listed.
-/

/-- A merging cluster with the relative speed of its halos in km/s. -/
structure CanonicalMerger where
  /-- Merger name. -/
  name : String
  /-- Relative speed of the two halos in km/s. -/
  v_infall_kms : ℚ
  deriving Inhabited

/-- Infall speed over the sound speed of the sub-cluster. This is the Mach
number of the front only for a steady bow shock on its axis. For a plane
collision see `front_mach_of_driven_speed`. -/
def CanonicalMerger.speedRatio (merger : CanonicalMerger) : ℚ :=
  merger.v_infall_kms / c_s_subcluster_kms_fiducial

/-- Bullet Cluster (1E 0657-56), `z = 0.296`. -/
def merger_bullet : CanonicalMerger := ⟨"Bullet", 2700⟩

/-- El Gordo (ACT-CL J0102-4915), `z = 0.870`. -/
def merger_el_gordo : CanonicalMerger := ⟨"El Gordo", 2500⟩

/-- Pandora (Abell 2744), `z = 0.308`. -/
def merger_pandora : CanonicalMerger := ⟨"Pandora", 3400⟩

/-- Abell 520, `z = 0.201`. -/
def merger_a520 : CanonicalMerger := ⟨"A520", 2300⟩

/-- MACS J0025.4-1222, `z = 0.586`. -/
def merger_macs_j0025 : CanonicalMerger := ⟨"MACSJ0025", 2000⟩

/-- The five mergers. -/
def canonical_mergers : List CanonicalMerger :=
  [merger_bullet, merger_el_gordo, merger_pandora, merger_a520, merger_macs_j0025]

/-- Each infall speed exceeds the sound speed of the sub-cluster. -/
theorem all_canonical_mergers_supersonic :
    ∀ merger ∈ canonical_mergers, 1 < merger.speedRatio := by
  norm_num [canonical_mergers, CanonicalMerger.speedRatio, c_s_subcluster_kms_fiducial,
    merger_bullet, merger_el_gordo, merger_pandora, merger_a520, merger_macs_j0025]

/-- Pandora has the highest infall speed of the five. -/
theorem pandora_highest_mach :
    ∀ merger ∈ canonical_mergers, merger.speedRatio ≤ merger_pandora.speedRatio := by
  norm_num [canonical_mergers, CanonicalMerger.speedRatio, c_s_subcluster_kms_fiducial,
    merger_bullet, merger_el_gordo, merger_pandora, merger_a520, merger_macs_j0025]

/-- MACS J0025 has the lowest infall speed of the five. -/
theorem macs_j0025_lowest_mach :
    ∀ merger ∈ canonical_mergers, merger_macs_j0025.speedRatio ≤ merger.speedRatio := by
  norm_num [canonical_mergers, CanonicalMerger.speedRatio, c_s_subcluster_kms_fiducial,
    merger_bullet, merger_el_gordo, merger_pandora, merger_a520, merger_macs_j0025]

/-- Each infall is faster than sound in a sub-cluster of `10¹⁴ M☉` and slower
than sound in a condensed main cluster of `10¹⁵ M☉`. The second case is
hypothetical, because `condensate_frac_main_cluster` is zero. -/
theorem merger_regime_depends_on_halo :
    ∀ merger ∈ canonical_mergers,
      landau_classify merger.v_infall_kms c_s_subcluster_kms_fiducial = .Supersonic ∧
      landau_classify merger.v_infall_kms c_s_main_cluster_kms = .Subsonic := by
  norm_num [canonical_mergers, landau_classify, c_s_subcluster_kms_fiducial,
    c_s_main_cluster_kms, merger_bullet, merger_el_gordo, merger_pandora, merger_a520,
    merger_macs_j0025]

/-! ## 5. Compression across a front

A steady plane front moves into a cold condensate. `v₁` and `v₂` are the speeds
of the fluid before and after the front, measured relative to the front, and
`M` is `v₁` over the sound speed ahead of it.

The adiabatic ratio assumes that the heated fluid keeps the index of the cold
one. `compression_bound` assumes less: mass and momentum balance, and a
pressure behind the front no lower than that of the cold fluid at the same
density. It does not cover a fluid whose particles stop repelling each other
once heated, a warm normal component ahead of the front, a dispersive wave
train, or momentum carried away by waves or gravity.
-/

/-- Polytropic pressure `P = K ρⁿ`. -/
noncomputable def polytropicPressure (K : ℝ) (n : ℕ) (ρ : ℝ) : ℝ := K * ρ ^ n

/-- Effective index `ρ P'(ρ) / P(ρ)`, the logarithmic slope of the pressure. -/
noncomputable def effectiveIndex (P : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ * deriv P ρ / P ρ

/-- The slope `dP/dρ` of a polytropic pressure. -/
theorem deriv_polytropicPressure (K : ℝ) (n : ℕ) (ρ : ℝ) :
    deriv (polytropicPressure K n) ρ = K * (n * ρ ^ (n - 1)) := by
  have h : HasDerivAt (polytropicPressure K n) (K * (n * ρ ^ (n - 1))) ρ :=
    (hasDerivAt_pow n ρ).const_mul K
  exact h.deriv

/-- The sound speed of the condensate, `dP/dρ = 2μ/m`. -/
theorem condensate_sound_speed_sq {Λ m μ : ℝ} (hΛ : 0 < Λ) (hm : 0 < m) (hμ : 0 < μ) :
    deriv (polytropicPressure (1 / (12 * Λ ^ 2 * m ^ 6)) 3) (condensateDensity Λ m μ)
      = sfdm_sound_speed_sq μ m := by
  rw [deriv_polytropicPressure, condensateDensity_eq Λ hm hμ]
  norm_num
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  unfold sfdm_sound_speed_sq
  field_simp
  ring

/-- The effective index of `P = K ρⁿ` is `n`: 3 for the Berezhiani–Khoury
condensate. -/
theorem effectiveIndex_polytropic {K ρ : ℝ} (hK : K ≠ 0) (hρ : ρ ≠ 0) (n : ℕ) :
    effectiveIndex (polytropicPressure K n) ρ = n := by
  unfold effectiveIndex
  rw [deriv_polytropicPressure]
  unfold polytropicPressure
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

/-- Adiabatic density ratio `ρ₂/ρ₁` across a front in a fluid of index
`γ`. `mach` is the Mach number of the front. -/
noncomputable def rh_density_jump (mach gamma : ℝ) : ℝ :=
  (gamma + 1) * mach^2 / ((gamma - 1) * mach^2 + 2)

/-- Mass, momentum and energy balance across a compressive front give the
adiabatic ratio, for a fluid with enthalpy `γ/(γ-1) · P/ρ` on both sides. -/
theorem density_jump_of_conservation {γ ρ₁ P₁ P₂ v₁ v₂ r M : ℝ} (hγ : 1 < γ)
    (hρ : 0 < ρ₁) (hP : 0 < P₁) (hr : 1 < r)
    (mass : ρ₁ * v₁ = (r * ρ₁) * v₂)
    (mom : P₁ + ρ₁ * v₁ ^ 2 = P₂ + (r * ρ₁) * v₂ ^ 2)
    (energy : v₁ ^ 2 / 2 + γ / (γ - 1) * (P₁ / ρ₁)
      = v₂ ^ 2 / 2 + γ / (γ - 1) * (P₂ / (r * ρ₁)))
    (mach : ρ₁ * v₁ ^ 2 = M ^ 2 * (γ * P₁)) :
    r = rh_density_jump M γ := by
  have hr0 : 0 < r := by linarith
  have hg : γ - 1 ≠ 0 := by linarith
  have hv : v₁ = r * v₂ := by
    have : ρ₁ * (v₁ - r * v₂) = 0 := by linear_combination mass
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hρ.ne'
    · linarith
  subst hv
  have hP2 : P₂ = P₁ + ρ₁ * (r * v₂) ^ 2 - (r * ρ₁) * v₂ ^ 2 := by linarith
  subst hP2
  field_simp at energy
  have key : P₁ * (r - 1) * (r * ((γ - 1) * M ^ 2 + 2) - (γ + 1) * M ^ 2) = 0 := by
    have hγ0 : γ ≠ 0 := by linarith
    apply mul_left_cancel₀ hγ0
    linear_combination r * energy
      - ((γ - 1) * (r ^ 2 - 1) - 2 * γ * (r - 1)) * mach
  have h1 : P₁ * (r - 1) ≠ 0 := mul_ne_zero hP.ne' (by linarith)
  have h2 := (mul_eq_zero.mp key).resolve_left h1
  have hd : 0 < (γ - 1) * M ^ 2 + 2 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ γ - 1) (sq_nonneg M)
    linarith
  unfold rh_density_jump
  rw [eq_div_iff hd.ne']
  linarith

/-- For `γ = 3` the adiabatic ratio is `2M²/(M²+1)`. -/
theorem rh_density_jump_sfdm (mach : ℝ) :
    rh_density_jump mach 3 = 2 * mach ^ 2 / (mach ^ 2 + 1) := by
  unfold rh_density_jump
  rw [show (3 - 1 : ℝ) * mach ^ 2 + 2 = 2 * (mach ^ 2 + 1) by ring]
  have h : mach ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Mass and momentum balance in a fluid with cold pressure `Kρ³`, solved for
the pressure behind the front. -/
theorem pressure_balance {K ρ₁ P₂ v₁ v₂ r M : ℝ} (hρ : 0 < ρ₁)
    (mass : ρ₁ * v₁ = (r * ρ₁) * v₂)
    (mom : polytropicPressure K 3 ρ₁ + ρ₁ * v₁ ^ 2 = P₂ + (r * ρ₁) * v₂ ^ 2)
    (mach : v₁ ^ 2 = M ^ 2 * deriv (polytropicPressure K 3) ρ₁) :
    K * ρ₁ ^ 3 * (r - 1) * (r * (r ^ 2 + r + 1) - 3 * M ^ 2)
      = r * (polytropicPressure K 3 (r * ρ₁) - P₂) := by
  rw [deriv_polytropicPressure] at mach
  norm_num at mach
  unfold polytropicPressure at mom ⊢
  have hv : v₁ = r * v₂ := by
    have : ρ₁ * (v₁ - r * v₂) = 0 := by linear_combination mass
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hρ.ne'
    · linarith
  have h1 : r * v₂ ^ 2 * r = v₁ ^ 2 := by rw [hv]; ring
  linear_combination (-r) * mom - ρ₁ * h1 + (ρ₁ * (r - 1)) * mach

/-- **Bound on the compression.** If the pressure behind the front is at least
that of the cold fluid at the same density, then `r(r² + r + 1) ≤ 3M²`. No
energy equation is used. -/
theorem compression_bound {K ρ₁ P₂ v₁ v₂ r M : ℝ} (hK : 0 < K) (hρ : 0 < ρ₁) (hr : 1 < r)
    (mass : ρ₁ * v₁ = (r * ρ₁) * v₂)
    (mom : polytropicPressure K 3 ρ₁ + ρ₁ * v₁ ^ 2 = P₂ + (r * ρ₁) * v₂ ^ 2)
    (cold : polytropicPressure K 3 (r * ρ₁) ≤ P₂)
    (mach : v₁ ^ 2 = M ^ 2 * deriv (polytropicPressure K 3) ρ₁) :
    r * (r ^ 2 + r + 1) ≤ 3 * M ^ 2 := by
  have hpos : 0 < K * ρ₁ ^ 3 * (r - 1) := by
    have := sub_pos.mpr hr; positivity
  have key := pressure_balance hρ mass mom mach
  have h2 : r * (polytropicPressure K 3 (r * ρ₁) - P₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  by_contra h
  nlinarith [mul_pos hpos (sub_pos.mpr (not_le.mp h))]

/-- The bound is reached when all heat is lost, so that the fluid behind the
front is cold. -/
theorem compression_eq_of_cold {K ρ₁ v₁ v₂ r M : ℝ} (hK : 0 < K) (hρ : 0 < ρ₁) (hr : 1 < r)
    (mass : ρ₁ * v₁ = (r * ρ₁) * v₂)
    (mom : polytropicPressure K 3 ρ₁ + ρ₁ * v₁ ^ 2
      = polytropicPressure K 3 (r * ρ₁) + (r * ρ₁) * v₂ ^ 2)
    (mach : v₁ ^ 2 = M ^ 2 * deriv (polytropicPressure K 3) ρ₁) :
    r * (r ^ 2 + r + 1) = 3 * M ^ 2 := by
  have hpos : 0 < K * ρ₁ ^ 3 * (r - 1) := by
    have := sub_pos.mpr hr; positivity
  have key := pressure_balance hρ mass mom mach
  rw [sub_self, mul_zero] at key
  linarith [(mul_eq_zero.mp key).resolve_left hpos.ne']

/-- A ratio that obeys the bound lies below every `s` that breaks it. -/
theorem compression_lt_of_bound {r s M : ℝ} (h : r * (r ^ 2 + r + 1) ≤ 3 * M ^ 2)
    (hs : 0 ≤ s) (hM : 3 * M ^ 2 < s * (s ^ 2 + s + 1)) : r < s := by
  by_contra hc
  have hc := not_lt.mp hc
  have : s * (s ^ 2 + s + 1) ≤ r * (r ^ 2 + r + 1) := by
    have hr : 0 ≤ r := hs.trans hc
    gcongr
  linarith

/-- The adiabatic ratio for `γ = 3` obeys the bound. -/
theorem density_jump_three_obeys_bound {M : ℝ} (h : 1 ≤ M) :
    rh_density_jump M 3 * (rh_density_jump M 3 ^ 2 + rh_density_jump M 3 + 1) ≤ 3 * M ^ 2 := by
  have hx : 1 ≤ M ^ 2 := by nlinarith
  rw [rh_density_jump_sfdm]
  generalize M ^ 2 = x at *
  have e : 3 * x - 2 * x / (x + 1) * ((2 * x / (x + 1)) ^ 2 + 2 * x / (x + 1) + 1)
      = x * ((x - 1) ^ 2 * (3 * x + 1)) / (x + 1) ^ 3 := by
    have hd : 0 < x + 1 := by linarith
    field_simp; ring
  have hp : 0 ≤ x * ((x - 1) ^ 2 * (3 * x + 1)) / (x + 1) ^ 3 := by positivity
  linarith

/-- For `M > 1` the ratio of index 2 breaks the bound exactly when
`M⁴ < 6M² + 4`, that is for `M` below about 2.57. -/
theorem density_jump_two_exceeds_bound_iff {M : ℝ} (h1 : 1 < M) :
    3 * M ^ 2 < rh_density_jump M 2 * (rh_density_jump M 2 ^ 2 + rh_density_jump M 2 + 1)
      ↔ M ^ 4 < 6 * M ^ 2 + 4 := by
  have hx : 1 < M ^ 2 := by nlinarith
  have e : rh_density_jump M 2 = 3 * M ^ 2 / (M ^ 2 + 2) := by
    unfold rh_density_jump; norm_num
  rw [e, show M ^ 4 = (M ^ 2) ^ 2 by ring]
  generalize M ^ 2 = x at *
  have hd : 0 < x + 2 := by linarith
  have h : 3 * x / (x + 2) * ((3 * x / (x + 2)) ^ 2 + 3 * x / (x + 2) + 1) - 3 * x
      = 3 * x * (x - 1) / (x + 2) ^ 3 * (6 * x + 4 - x ^ 2) := by
    field_simp; ring
  have hp : 0 < 3 * x * (x - 1) / (x + 2) ^ 3 := by
    have a : 0 < x - 1 := by linarith
    positivity
  rw [← sub_pos, h, mul_pos_iff_of_pos_left hp, sub_pos]

/-- If the pressure behind a steady plane front in a condensate with `P = Kρ³` is
at least that of the cold fluid, the compression lies below the ratio of index 2
for `1 < M` and `M⁴ < 6M² + 4`. Index 2 would need a pressure behind the front
below that of the cold fluid. -/
theorem compression_lt_index_two {K ρ₁ P₂ v₁ v₂ r M : ℝ} (hK : 0 < K) (hρ : 0 < ρ₁)
    (hr : 1 < r)
    (mass : ρ₁ * v₁ = (r * ρ₁) * v₂)
    (mom : polytropicPressure K 3 ρ₁ + ρ₁ * v₁ ^ 2 = P₂ + (r * ρ₁) * v₂ ^ 2)
    (cold : polytropicPressure K 3 (r * ρ₁) ≤ P₂)
    (mach : v₁ ^ 2 = M ^ 2 * deriv (polytropicPressure K 3) ρ₁)
    (h1 : 1 < M) (h2 : M ^ 4 < 6 * M ^ 2 + 4) :
    r < rh_density_jump M 2 := by
  refine compression_lt_of_bound (compression_bound hK hρ hr mass mom cold mach) ?_
    ((density_jump_two_exceeds_bound_iff h1).mpr h2)
  unfold rh_density_jump
  norm_num
  positivity

/-- Normalized density excess `δρ/ρ₀ = ρ₂/ρ₁ - 1`. -/
noncomputable def delta_rho_over_rho0 (mach gamma : ℝ) : ℝ :=
  rh_density_jump mach gamma - 1

/-- For `γ = 3` the excess is `(M² - 1)/(M² + 1)`. -/
theorem delta_rho_sfdm (mach : ℝ) :
    delta_rho_over_rho0 mach 3 = (mach ^ 2 - 1) / (mach ^ 2 + 1) := by
  unfold delta_rho_over_rho0
  rw [rh_density_jump_sfdm]
  have h : mach ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

/-- The excess for `γ = 3` grows with the Mach number. -/
theorem delta_rho_monotone_in_mach_sfdm (M₁ M₂ : ℝ)
    (h1 : 0 ≤ M₁) (h12 : M₁ ≤ M₂) :
    delta_rho_over_rho0 M₁ 3 ≤ delta_rho_over_rho0 M₂ 3 := by
  rw [delta_rho_sfdm, delta_rho_sfdm, div_le_div_iff₀ (by positivity) (by positivity)]
  have : M₁ ^ 2 ≤ M₂ ^ 2 := by gcongr
  nlinarith

/-- Density excess when only the condensed fraction `f_c` is compressed. That the
normal component stays as it was is an assumption. -/
noncomputable def delta_rho_corrected (mach gamma f_c : ℝ) : ℝ :=
  f_c * delta_rho_over_rho0 mach gamma

/-- The corrected excess is non-negative for `M ≥ 1` and `0 ≤ f_c`. -/
theorem delta_rho_corrected_nonneg (mach gamma f_c : ℝ)
    (hM : 1 ≤ mach) (hg : 1 < gamma) (hf : 0 ≤ f_c) :
    0 ≤ delta_rho_corrected mach gamma f_c := by
  unfold delta_rho_corrected delta_rho_over_rho0 rh_density_jump
  have hM2 : 1 ≤ mach^2 := by nlinarith
  have hdenom : 0 < (gamma - 1) * mach^2 + 2 := by nlinarith
  have hnum_ge : (gamma - 1) * mach^2 + 2 ≤ (gamma + 1) * mach^2 := by nlinarith
  -- (γ+1)M²/((γ-1)M² + 2) - 1 = ((γ+1)M² - ((γ-1)M² + 2)) / ((γ-1)M² + 2) = (2M² - 2)/(...)
  have hne : (gamma - 1) * mach ^ 2 + 2 ≠ 0 := ne_of_gt hdenom
  rw [div_sub_one hne]
  apply mul_nonneg hf
  apply div_nonneg
  · nlinarith
  · linarith

/-! ### Compression for a given collision speed

The front sets the condensate into motion at speed `w = v₁ - v₂` relative to the
undisturbed fluid. In plane geometry two equal bodies that collide at relative
speed `u` stop each other, so `w = u/2`, and a much denser partner is hardly
slowed, so `w` is close to `u`. The Mach number of the front then follows from
`w`.

This assumes that each fluid is stopped by the other and that a front forms. The
relations hold for every `w > 0`, also below the velocity threshold of section
3, so they do not show that a front exists.
-/

/-- The front Mach number for the adiabatic ratio of index 3 satisfies
`M² - 1 = 2(w/c)M`. -/
theorem front_mach_of_driven_speed {c w M v₁ v₂ : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hv : v₁ = M * c) (mass : v₁ = rh_density_jump M 3 * v₂) (hw : w = v₁ - v₂) :
    M ^ 2 - 1 = 2 * (w / c) * M := by
  rw [rh_density_jump_sfdm] at mass
  have h2 : v₂ = c * (M ^ 2 + 1) / (2 * M) := by
    rw [hv] at mass
    field_simp at mass ⊢
    linarith
  rw [hw, hv, h2]
  field_simp
  ring

/-- For equal bodies and the adiabatic ratio of index 3, the front Mach number
exceeds infall speed over sound speed. With heat loss it can be lower, once the
ratio passes 2. -/
theorem speed_ratio_lt_front_mach {c u M : ℝ} (hM : 0 < M)
    (h : M ^ 2 - 1 = 2 * (u / 2 / c) * M) : u / c < M := by
  have h' : M * (M - u / c) = 1 := by linear_combination h
  have : 0 < M - u / c := (mul_pos_iff_of_pos_left hM).mp (by rw [h']; exact one_pos)
  linarith

/-- The density excess for index 3 is `w/√(w² + c²)`. -/
theorem excess_of_driven_speed {c w M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (h : M ^ 2 - 1 = 2 * (w / c) * M) :
    delta_rho_over_rho0 M 3 = w / Real.sqrt (w ^ 2 + c ^ 2) := by
  have hw : w = c * (M ^ 2 - 1) / (2 * M) := by
    rw [h]; field_simp
  have hs : Real.sqrt (w ^ 2 + c ^ 2) = c * (M ^ 2 + 1) / (2 * M) := by
    rw [show w ^ 2 + c ^ 2 = (c * (M ^ 2 + 1) / (2 * M)) ^ 2 by rw [hw]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [delta_rho_sfdm, hs, hw]
  field_simp

/-- **Bound for a given collision speed.** Under the hypotheses of
`compression_bound`, with sound speed `c` ahead of the front,
`c²(r³ - 1)(r - 1) ≤ 3w²r`. -/
theorem compression_bound_driven {K ρ₁ P₂ v₁ v₂ r c w : ℝ} (hK : 0 < K) (hρ : 0 < ρ₁)
    (hr : 1 < r) (hc : 0 < c)
    (sound : c ^ 2 = deriv (polytropicPressure K 3) ρ₁)
    (mass : ρ₁ * v₁ = (r * ρ₁) * v₂)
    (mom : polytropicPressure K 3 ρ₁ + ρ₁ * v₁ ^ 2 = P₂ + (r * ρ₁) * v₂ ^ 2)
    (cold : polytropicPressure K 3 (r * ρ₁) ≤ P₂)
    (hw : w = v₁ - v₂) :
    c ^ 2 * ((r ^ 3 - 1) * (r - 1)) ≤ 3 * w ^ 2 * r := by
  have hr0 : 0 < r := by linarith
  have h := compression_bound (M := v₁ / c) hK hρ hr mass mom cold (by
    rw [← sound]; field_simp)
  have hv : v₁ = r * v₂ := by
    have : ρ₁ * (v₁ - r * v₂) = 0 := by linear_combination mass
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hρ.ne')
  have h2 : c ^ 2 * (r * (r ^ 2 + r + 1)) ≤ 3 * v₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h (sq_nonneg c)
    calc _ ≤ _ := this
      _ = _ := by field_simp
  have h3 : r * (c ^ 2 * ((r ^ 3 - 1) * (r - 1))) ≤ r * (3 * w ^ 2 * r) := by
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (r - 1))
    have e : 3 * v₁ ^ 2 * (r - 1) ^ 2 = r * (3 * w ^ 2 * r) := by rw [hw, hv]; ring
    calc _ = c ^ 2 * (r * (r ^ 2 + r + 1)) * (r - 1) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := e
  exact le_of_mul_le_mul_left h3 hr0

/-! ## 6. Signal-to-noise

Shape noise of independent clusters falls as `1/√N`.
-/

/-- Stacked signal-to-noise for `N` independent mergers (each with same
`SNR_single`). Formula: `SNR_stacked = SNR_single · √N`. -/
noncomputable def snr_stacked (snr_single : ℝ) (N : ℕ) : ℝ :=
  snr_single * Real.sqrt (N : ℝ)

/-- **Baseline.** With `N = 1` cluster, the stacked S/N equals the
single-cluster S/N. -/
theorem snr_stacked_single (snr_single : ℝ) :
    snr_stacked snr_single 1 = snr_single := by
  unfold snr_stacked
  simp [Real.sqrt_one]

/-- **Monotone in N.** Stacking more clusters increases the S/N
(modulo sign of single-cluster value). -/
theorem snr_stacked_monotone (snr_single : ℝ) (hs : 0 ≤ snr_single)
    (N₁ N₂ : ℕ) (h : N₁ ≤ N₂) :
    snr_stacked snr_single N₁ ≤ snr_stacked snr_single N₂ := by
  unfold snr_stacked
  have hcast : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcast) hs

/-- **√N scaling, squared form.** `SNR_stacked² = SNR_single² · N`. This
is the form most useful for computing `N_target` from a target S/N. -/
theorem snr_stacked_sq (snr_single : ℝ) (N : ℕ) :
    snr_stacked snr_single N ^ 2 = snr_single ^ 2 * (N : ℝ) := by
  unfold snr_stacked
  have hN : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.zero_le N)
  rw [mul_pow, Real.sq_sqrt hN]

/-- If `SNR_single² · N ≥ 9` then the stack reaches 3σ. See
`three_sigma_iff` for the equivalence. -/
theorem three_sigma_threshold {snr_single : ℝ} (hs : 0 ≤ snr_single)
    (N : ℕ) (hN : 9 ≤ snr_single ^ 2 * (N : ℝ)) :
    3 ≤ snr_stacked snr_single N := by
  have hsq : snr_stacked snr_single N ^ 2 = snr_single ^ 2 * (N : ℝ) :=
    snr_stacked_sq snr_single N
  have hsnr_nonneg : 0 ≤ snr_stacked snr_single N := by
    unfold snr_stacked
    exact mul_nonneg hs (Real.sqrt_nonneg _)
  have hsq_ge : 9 ≤ snr_stacked snr_single N ^ 2 := by
    rw [hsq]; exact hN
  nlinarith [sq_nonneg (snr_stacked snr_single N - 3), hsnr_nonneg]

/-- A stack of `N` equal clusters reaches 3σ exactly when `9 ≤ SNR² N`. -/
theorem three_sigma_iff {snr_single : ℝ} (hs : 0 ≤ snr_single) (N : ℕ) :
    3 ≤ snr_stacked snr_single N ↔ 9 ≤ snr_single ^ 2 * (N : ℝ) := by
  refine ⟨fun h => ?_, three_sigma_threshold hs N⟩
  rw [← snr_stacked_sq]
  nlinarith

/-- Convergence of a region with density excess `δρ` and depth `d` along the
line of sight, for critical surface density `Scr`. -/
noncomputable def slab_convergence (δρ d Scr : ℝ) : ℝ := δρ * d / Scr

/-- Shape-noise signal-to-noise of a convergence `κ` averaged over an area `A`
with `n` source galaxies per unit area and shape noise `σ` per component of the
shear. The noise is white and the halo model is subtracted exactly. -/
noncomputable def lensing_snr (κ n A σ : ℝ) : ℝ := κ * Real.sqrt (n * A) / σ

/-- Enlarging a feature of depth `d` and area `A` by `t` in all three directions
multiplies its signal-to-noise by `t²`: one factor from the depth and one from
the root of the area. With `three_sigma_iff` the number of clusters for 3σ then
falls as `t⁻⁴`. -/
theorem lensing_snr_scales (δρ d A Scr n σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lensing_snr (slab_convergence δρ (t * d) Scr) n (t ^ 2 * A) σ
      = t ^ 2 * lensing_snr (slab_convergence δρ d Scr) n A σ := by
  unfold lensing_snr slab_convergence
  rw [show n * (t ^ 2 * A) = t ^ 2 * (n * A) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

/-! ## 7. Stacking arithmetic for assumed single-cluster values

The theorems of this section are arithmetic for the assumed values 1.03 and
1.00. No calculation in this project gives them: they need a feature
size that no source supplies.
-/

/-- Assumed single-cluster signal-to-noise 0.83. -/
def snr_bullet_euclid : ℚ := 83 / 100

/-- Assumed single-cluster signal-to-noise 1.03. -/
def snr_bullet_roman : ℚ := 103 / 100

/-- Assumed single-cluster signal-to-noise 1.00. -/
def snr_a520_euclid : ℚ := 1

/-- A stack of 30 clusters. -/
def stacking_N_30 : ℕ := 30

/-- A stack of 50 clusters. -/
def stacking_N_50 : ℕ := 50

/-- `1.03² · 18 ≥ 9`. -/
theorem bullet_roman_3sigma_at_N_18 :
    9 ≤ snr_bullet_roman ^ 2 * 18 := by
  norm_num [snr_bullet_roman]

/-- `1.03² · 30 ≥ 16`. -/
theorem bullet_roman_4sigma_at_N_30 :
    16 ≤ snr_bullet_roman ^ 2 * 30 := by
  norm_num [snr_bullet_roman]

/-- `1.03² · 50 ≥ 25`. -/
theorem bullet_roman_5sigma_at_N_50 :
    25 ≤ snr_bullet_roman ^ 2 * 50 := by
  norm_num [snr_bullet_roman]

/-- `1.00² · 30 ≥ 9`. -/
theorem a520_euclid_3sigma_at_N_30 :
    9 ≤ snr_a520_euclid ^ 2 * 30 := by
  norm_num [snr_a520_euclid]

/-- `1.00² · 50 ≥ 25`. -/
theorem a520_euclid_5sigma_at_N_50 :
    25 ≤ snr_a520_euclid ^ 2 * 50 := by
  norm_num [snr_a520_euclid]

/-! ## 8. Dependence on the chemical potential -/

/-- A lower chemical potential gives a lower sound speed. -/
theorem sfdm_mu_decrease_lowers_cs_sq {mu mu' m : ℝ}
    (hm : 0 < m) (hdrop : mu' < mu) :
    sfdm_sound_speed_sq mu' m < sfdm_sound_speed_sq mu m := by
  unfold sfdm_sound_speed_sq
  exact div_lt_div_of_pos_right (by linarith) hm

/-- A lower sound speed gives a higher speed ratio at fixed speed. -/
theorem sfdm_backreaction_raises_mach {v c_s c_s' : ℝ}
    (hv : 0 < v) (hcs : 0 < c_s') (hdrop : c_s' < c_s) :
    v / c_s < v / c_s' := by
  exact div_lt_div_of_pos_left hv hcs hdrop

/-! ## 9. Assumed rule for the offset

Berezhiani and Khoury give a velocity threshold for dissipation. That a
supersonic merger then shows an offset between dark matter and galaxies is an
assumption of this project, written as a table on `MergerRegime`. No offset is
computed.
-/

/-- Assumed rule: an offset appears only in the supersonic regime. -/
def produces_dm_galaxy_offset : MergerRegime → Bool
  | .Subsonic   => false  -- the superfluid components pass through
  | .Sonic      => false  -- marginal
  | .Supersonic => true   -- dissipation is possible

/-- The two values of the assumed rule. This reads the table and derives
nothing about a merger. -/
theorem sfdm_offset_step_function :
    produces_dm_galaxy_offset .Subsonic = false ∧
    produces_dm_galaxy_offset .Supersonic = true := by
  decide

/-- The assumed rule gives no offset at the threshold. -/
theorem sonic_no_offset :
    produces_dm_galaxy_offset .Sonic = false := by decide

end SKEFTHawking.SFDMMergerForecast
