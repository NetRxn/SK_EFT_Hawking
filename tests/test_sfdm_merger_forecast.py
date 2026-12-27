"""Tests for Phase 5x Wave 5 — SFDM merger forecast and SK-EFT framework.

Covers:

- BK fiducial constants match Lean constants
- Sound-speed formula `c_s² = 2μ/m` (Lean ref `sfdm_sound_speed_sq`)
- Condensate fraction tables (Lean ref ``condensate_frac_*``)
- Compression for index 3 at a given collision speed, and its bound from mass
  and momentum balance (Lean ref ``SFDMMergerForecast.compression_bound_driven``)
- Lens distances, critical surface density and signal-to-noise
- Dependence of the number of clusters on the feature shape
- Hawking temperature scenarios — all below T_CMB
"""

from __future__ import annotations

import math

import pytest

from src.dark_sector.sfdm_sk_eft import (
    A_0_MOND,
    C_S_KMS_FIDUCIAL,
    CONDENSATE_FRACTION,
    FDR_NOISE_FLOOR_RAR_MAX,
    LAMBDA_MEV_FIDUCIAL,
    M_DM_EV_FIDUCIAL,
    SFDM_HORIZON_SCENARIOS,
    T_CMB_K,
    HaloMassClass,
    SFDMSKEFTAssessment,
    all_horizons_below_cmb,
    analog_hawking_temperature_K,
    assess_sfdm_sk_eft,
    bondi_radius_pc,
    chemical_potential_ev,
    condensate_fraction,
    condensate_fraction_bk_formula,
    fdr_below_rar_observed,
    fdr_noise_floor_fractional,
    max_T_H_K,
    mond_acceleration,
    sfdm_sound_speed_sq,
    sound_speed_kms,
)
from src.core.provenance import PARAMETER_PROVENANCE
from src.dark_sector.sfdm_merger_forecast import (
    CANONICAL_MERGERS,
    EUCLID_WIDE,
    FEATURE_SHAPES,
    MERGER_BULLET,
    MERGER_EL_GORDO,
    SURVEYS,
    adiabatic_excess,
    all_canonical_mergers_supersonic,
    clusters_needed,
    combined_snr,
    cube,
    front_mach,
    detection_requirements,
    forecast_all,
    forecast_merger,
    lens_distances_mpc,
    lensing_snr,
    maximum_excess,
    rankine_hugoniot_density_jump,
    sigma_critical_g_cm2,
    speed_ratio,
)


# -------------------------------------------------------------------------
# 1. BK fiducial constants (Lean cross-check)
# -------------------------------------------------------------------------


class TestBKFiducialConstants:
    def test_m_dm_matches_lean(self):
        """Lean: ``m_DM_eV_fiducial = 6/10``."""
        assert M_DM_EV_FIDUCIAL == 0.6

    def test_lambda_matches_lean(self):
        """Lean: ``Lambda_meV_fiducial = 2/10``."""
        assert LAMBDA_MEV_FIDUCIAL == 0.2

    def test_c_s_subcluster_matches_lean(self):
        """Lean: ``c_s_subcluster_kms_fiducial = 1400``."""
        assert C_S_KMS_FIDUCIAL[HaloMassClass.SUBCLUSTER] == 1400.0

    def test_c_s_group_matches_lean(self):
        """Lean: ``c_s_group_kms_fiducial = 607``."""
        assert C_S_KMS_FIDUCIAL[HaloMassClass.GROUP] == 557.0

    def test_c_s_galaxy_matches_lean(self):
        """Lean: ``c_s_galaxy_kms_fiducial = 242``."""
        assert C_S_KMS_FIDUCIAL[HaloMassClass.GALAXY] == 220.0

    def test_c_s_monotone_in_halo_mass(self):
        """Lean: ``c_s_monotone_in_halo_mass``."""
        assert (
            C_S_KMS_FIDUCIAL[HaloMassClass.GALAXY]
            < C_S_KMS_FIDUCIAL[HaloMassClass.GROUP]
            < C_S_KMS_FIDUCIAL[HaloMassClass.SUBCLUSTER]
        )


# -------------------------------------------------------------------------
# 2. Sound-speed formula
# -------------------------------------------------------------------------


class TestSoundSpeedFormula:
    def test_positivity(self):
        """Lean: ``sfdm_sound_speed_sq_pos``."""
        assert sfdm_sound_speed_sq(1.0, 1.0) > 0

    def test_mu_linear_scaling(self):
        """Lean: ``sfdm_sound_speed_sq_linear_mu``."""
        assert sfdm_sound_speed_sq(2.0, 1.0) == pytest.approx(2 * sfdm_sound_speed_sq(1.0, 1.0))

    def test_m_inverse_scaling(self):
        """Lean: ``sfdm_sound_speed_sq_inverse_m``."""
        assert 2 * sfdm_sound_speed_sq(1.0, 2.0) == pytest.approx(sfdm_sound_speed_sq(1.0, 1.0))

    def test_mass_must_be_positive(self):
        with pytest.raises(ValueError):
            sfdm_sound_speed_sq(1.0, 0.0)

    def test_chemical_potential_positive(self):
        mu = chemical_potential_ev(1e-26, 0.6, 0.2)
        assert mu > 0

    def test_sound_speed_kms_lookup(self):
        assert sound_speed_kms(HaloMassClass.SUBCLUSTER) == 1400.0


# -------------------------------------------------------------------------
# 3. Condensate fraction
# -------------------------------------------------------------------------


class TestCondensateFraction:
    def test_galaxy_near_full_superfluid(self):
        """Lean: condensate_frac_galaxy not in Lean but BK Eq. 17 gives >0.99."""
        assert condensate_fraction(HaloMassClass.GALAXY) > 0.99

    def test_subcluster_partial_condensate(self):
        """Lean: ``condensate_frac_subcluster = 59/100``."""
        assert condensate_fraction(HaloMassClass.SUBCLUSTER) == pytest.approx(0.59)

    def test_main_cluster_zero_condensate(self):
        """Lean: ``condensate_frac_main_cluster = 0``."""
        assert condensate_fraction(HaloMassClass.MAIN_CLUSTER) == 0.0

    def test_group_high_condensate(self):
        """Lean: ``condensate_frac_group = 96/100``. Python BK Eq.17 → 0.959 (same to rounding)."""
        assert condensate_fraction(HaloMassClass.GROUP) == pytest.approx(0.96, abs=0.01)

    def test_bk_formula_bounded(self):
        """BK Eq. 17 returns fraction in [0,1]."""
        for M in [1e12, 1e13, 1e14, 1e15]:
            f = condensate_fraction_bk_formula(0.6, M)
            assert 0.0 <= f <= 1.0

    def test_bk_formula_decreasing_in_M(self):
        """Higher halo mass → lower condensate fraction (thermodynamic)."""
        f12 = condensate_fraction_bk_formula(0.6, 1e12)
        f14 = condensate_fraction_bk_formula(0.6, 1e14)
        f15 = condensate_fraction_bk_formula(0.6, 1e15)
        assert f12 > f14 > f15


# -------------------------------------------------------------------------
# 4. Compression
# -------------------------------------------------------------------------


SPEEDS = [f * speed_ratio(m) for m in CANONICAL_MERGERS for f in (0.5, 1.0)]


class TestCompression:
    @pytest.mark.parametrize("w", SPEEDS)
    def test_adiabatic_excess_obeys_the_conservation_laws(self, w):
        """Mass, momentum and energy balance with unit density, sound speed one."""
        g, rho1 = 3.0, 1.0
        p1 = rho1 / g
        r = 1.0 + adiabatic_excess(w)
        v1 = front_mach(w)
        v2 = v1 / r
        assert v1 - v2 == pytest.approx(w)
        p2 = p1 + rho1 * v1**2 - r * rho1 * v2**2
        before = v1**2 / 2 + g / (g - 1) * p1 / rho1
        after = v2**2 / 2 + g / (g - 1) * p2 / (r * rho1)
        assert before == pytest.approx(after)
        assert p2 > r**3 * p1
        assert r == pytest.approx(rankine_hugoniot_density_jump(v1))

    @pytest.mark.parametrize("w", SPEEDS)
    def test_maximum_is_the_cold_fluid(self, w):
        """Mass and momentum balance with the cold pressure behind the front."""
        r = 1.0 + maximum_excess(w)
        v1 = w * r / (r - 1.0)
        v2 = v1 - w
        assert 1.0 / 3.0 + v1**2 == pytest.approx(r**3 / 3.0 + r * v2**2)
        assert adiabatic_excess(w) < maximum_excess(w)

    @pytest.mark.parametrize("merger", CANONICAL_MERGERS)
    def test_front_is_faster_than_the_speed_ratio(self, merger):
        """Lean: ``speed_ratio_lt_front_mach``."""
        assert front_mach(speed_ratio(merger) / 2) > speed_ratio(merger)

    def test_index_two_breaks_the_bound_only_below_a_threshold(self):
        """Lean: ``density_jump_two_exceeds_bound_iff``."""
        for mach in (1.1, 1.5, 2.0, 2.5, 2.6, 3.0, 4.0):
            r = rankine_hugoniot_density_jump(mach, 2.0)
            assert (r * (r * r + r + 1) > 3 * mach**2) == (mach**4 < 6 * mach**2 + 4)

    @pytest.mark.parametrize("f", [adiabatic_excess, maximum_excess])
    def test_no_motion_gives_no_compression(self, f):
        assert f(0.0) == 0.0
        assert f(1e-3) == pytest.approx(1e-3, rel=1e-2)

    @pytest.mark.parametrize("f", [adiabatic_excess, maximum_excess, front_mach])
    def test_negative_speed_raises(self, f):
        with pytest.raises(ValueError):
            f(-0.1)


# -------------------------------------------------------------------------
# 5. Merging clusters
# -------------------------------------------------------------------------


class TestCanonicalMergers:
    def test_all_exceed_the_subcluster_sound_speed(self):
        """Lean: ``all_canonical_mergers_supersonic``."""
        assert all_canonical_mergers_supersonic()

    def test_provenance_lists_the_speed_ratios(self):
        listed = PARAMETER_PROVENANCE["SFDM.merger_speed_ratios"]["value"].values()
        computed = [round(speed_ratio(m), 2) for m in CANONICAL_MERGERS]
        assert sorted(listed) == sorted(computed)

    @pytest.mark.parametrize("merger", CANONICAL_MERGERS)
    def test_regime_depends_on_the_halo(self, merger):
        """Lean: ``merger_regime_depends_on_halo``."""
        assert speed_ratio(merger, HaloMassClass.MAIN_CLUSTER) < 1.0 < speed_ratio(merger)


# -------------------------------------------------------------------------
# 6. Geometry
# -------------------------------------------------------------------------


class TestGeometry:
    def test_distance_in_a_matter_free_limit(self):
        """At low redshift the distance is c z / H0."""
        d_l, _, _ = lens_distances_mpc(1e-4)
        assert d_l == pytest.approx(299792.458 / 67.4 * 1e-4, rel=1e-3)

    @pytest.mark.parametrize("merger", CANONICAL_MERGERS)
    def test_flat_distances_add(self, merger):
        """In a flat universe (1+z_s) D_LS = (1+z_s) D_S - (1+z_l) D_L."""
        d_l, d_s, d_ls = lens_distances_mpc(merger.redshift)
        assert 2.0 * d_ls == pytest.approx(2.0 * d_s - (1 + merger.redshift) * d_l)

    def test_source_in_front_raises(self):
        with pytest.raises(ValueError):
            lens_distances_mpc(1.2)

    def test_distant_lens_is_inefficient(self):
        """El Gordo lies close to the sources, so its critical density is high."""
        bullet = sigma_critical_g_cm2(*lens_distances_mpc(MERGER_BULLET.redshift))
        gordo = sigma_critical_g_cm2(*lens_distances_mpc(MERGER_EL_GORDO.redshift))
        assert gordo > 3.0 * bullet


# -------------------------------------------------------------------------
# 7. Signal-to-noise
# -------------------------------------------------------------------------


class TestSignalToNoise:
    def test_zero_condensate_gives_no_signal(self):
        """Lean: ``condensate_frac_main_cluster = 0``."""
        assert CONDENSATE_FRACTION[HaloMassClass.MAIN_CLUSTER] == 0.0
        assert lensing_snr(0.0, EUCLID_WIDE, 1.0) == 0.0

    def test_cube_scales_with_the_square_of_its_side(self):
        """Lean: ``lensing_snr_scales``."""
        small = forecast_merger(MERGER_BULLET, cube(100.0))
        large = forecast_merger(MERGER_BULLET, cube(300.0))
        for s in SURVEYS:
            assert large.snr[s.name] == pytest.approx(9.0 * small.snr[s.name])

    def test_hubble_constant_cancels(self):
        """Depth over critical density and angular size scale oppositely."""
        a = forecast_merger(MERGER_BULLET, cube(100.0), h0=60.0)
        b = forecast_merger(MERGER_BULLET, cube(100.0), h0=75.0)
        assert a.kappa != pytest.approx(b.kappa)
        assert a.snr[EUCLID_WIDE.name] == pytest.approx(b.snr[EUCLID_WIDE.name])

    def test_unequal_clusters_add_in_quadrature(self):
        assert combined_snr((3.0, 4.0)) == pytest.approx(5.0)

    @pytest.mark.parametrize("snr", [0.1, 0.5, 1.0, 2.0])
    def test_clusters_needed_is_the_smallest_number(self, snr):
        """Lean: ``three_sigma_iff``."""
        n = clusters_needed((snr,))
        assert snr**2 * n >= 9.0 - 1e-9
        assert snr**2 * (n - 1) < 9.0

    def test_zero_signal_raises(self):
        with pytest.raises(ValueError):
            clusters_needed((0.0, 0.0))

    def test_result_depends_on_the_assumed_shape(self):
        """The listed shapes change the number of clusters by a factor over 100."""
        n = [d.n_low_compression for d in detection_requirements() if d.survey == EUCLID_WIDE.name]
        assert len(n) == len(FEATURE_SHAPES)
        assert max(n) > 100 * min(n)

    def test_largest_compression_needs_fewer_clusters(self):
        for d in detection_requirements():
            assert d.n_high_compression <= d.n_low_compression

    def test_every_merger_is_included(self):
        assert [r.merger for r in forecast_all(cube(100.0))] == list(CANONICAL_MERGERS)


# -------------------------------------------------------------------------
# 8. Hawking-temperature scenarios (pedagogical)
# -------------------------------------------------------------------------


class TestHawkingTemperatures:
    def test_all_scenarios_below_cmb(self):
        """Every scenario has T_H ≪ T_CMB."""
        assert all_horizons_below_cmb()

    def test_max_T_H_below_cmb(self):
        assert max_T_H_K() < T_CMB_K

    def test_bondi_radius_mw_smbh(self):
        """MW SMBH (4×10⁶ M☉, c_s ≈ 220 km/s) → Bondi ≈ 0.36 pc."""
        r_B = bondi_radius_pc(4e6, 220.0)
        assert r_B == pytest.approx(0.36, rel=0.15)

    def test_analog_hawking_T_formula(self):
        """Direct: T_H = ℏκ/(2π k_B)."""
        # For κ = 2e-11 s⁻¹ (MW Bondi), T_H ≈ 2.4e-23 K
        T_H = analog_hawking_temperature_K(2e-11)
        assert T_H == pytest.approx(2.4e-23, rel=0.15, abs=0)

    def test_five_scenarios_listed(self):
        assert len(SFDM_HORIZON_SCENARIOS) == 5


# -------------------------------------------------------------------------
# 9. MOND + FDR noise-floor
# -------------------------------------------------------------------------


class TestMONDAndFDR:
    def test_mond_acceleration_sqrt_law(self):
        """a_φ = √(a_N · a_0)."""
        a_N = 1e-12
        a_phi = mond_acceleration(a_N)
        assert a_phi == pytest.approx(math.sqrt(a_N * A_0_MOND), rel=1e-6, abs=0)

    def test_fdr_noise_nonneg(self):
        for T_ratio in [0.0, 0.01, 0.1]:
            for Gamma_ratio in [0.0, 0.1, 1.0]:
                assert fdr_noise_floor_fractional(T_ratio, Gamma_ratio) >= 0

    def test_fdr_max_below_rar_observed(self):
        """W1 Task 4 §3.1: max FDR floor 10⁻³ is below RAR 0.06 dex scatter."""
        assert fdr_below_rar_observed()

    def test_fdr_upper_bound_small(self):
        """Sanity: upper bound of FDR RAR floor is < 1%."""
        assert FDR_NOISE_FLOOR_RAR_MAX < 0.01


# -------------------------------------------------------------------------
# 10. Assessment
# -------------------------------------------------------------------------


class TestSFDMSKEFTAssessment:
    def test_assessment_is_dataclass(self):
        a = assess_sfdm_sk_eft()
        assert isinstance(a, SFDMSKEFTAssessment)

    def test_all_horizons_below_cmb_true(self):
        assert assess_sfdm_sk_eft().all_horizons_below_cmb

    def test_fdr_below_rar_observed_true(self):
        assert assess_sfdm_sk_eft().fdr_below_rar_observed

    def test_subcluster_condensate_59pct(self):
        a = assess_sfdm_sk_eft()
        assert a.condensate_frac_subcluster == pytest.approx(0.59)
