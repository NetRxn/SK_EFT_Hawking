"""Phase 5z Wave 2 tests: Majorana-rung seesaw + PMNS structure.

Mirrors the Lean modules MajoranaRung.lean and NeutrinoMixing.lean against
their Python formula equivalents in `src/core/formulas.py`. Embedding III
per Lit-Search/Phase-5z O.3 deep-research verdict (2026-04-25).
"""

from __future__ import annotations

import math

import numpy as np
import pytest

from src.core.constants import EW_PARAMS, MAJORANA_PARAMS
from src.core.formulas import (
    seesaw_neutrino_mass,
    seesaw_m_r_from_observed,
    m_nu_heaviest_from_atmospheric_splitting,
    pmns_unitary_matrix,
    m_beta_beta_effective,
    m_beta_beta_range,
    majorana_rung_z16_compatibility_index,
    majorana_decoupling_suppression,
    weinberg_induced_neutrino_mass,
)

V_HIGGS = EW_PARAMS['V_EW_GEV'] / math.sqrt(2)  # ⟨H⁰⟩, 174.1 GeV


class TestSeesawNeutrinoMass:
    """Type-I seesaw m_ν = y² v² / M_R — algebraic invariants."""

    def test_central_fiducial(self):
        # y = 1, v = 174.1 GeV, M_R = 1e14 GeV → m_ν ≈ 0.30 eV
        m_nu_ev = seesaw_neutrino_mass(1.0, V_HIGGS, 1.0e14) * 1.0e9
        assert m_nu_ev == pytest.approx(0.3031, abs=1e-4)

    def test_same_convention_as_the_top_yukawa(self):
        # y v is the Dirac mass. For the top quark it must be the top mass.
        assert EW_PARAMS['Y_TOP'] * V_HIGGS == pytest.approx(EW_PARAMS['M_TOP_GEV'], rel=1e-3)

    def test_eigenvalue_of_the_mass_matrix(self):
        # The light eigenvalue of [[0, m_D], [m_D, M_R]] is m_D²/M_R up to (m_D/M_R)²
        y, m_r = 0.3, 1.0e6
        light = min(abs(np.linalg.eigvalsh([[0, y * V_HIGGS], [y * V_HIGGS, m_r]])))
        assert seesaw_neutrino_mass(y, V_HIGGS, m_r) == pytest.approx(light, rel=1e-6)

    def test_top_yukawa_at_1e16_gev_is_below_both_splittings(self):
        m_nu_ev = seesaw_neutrino_mass(EW_PARAMS['Y_TOP'], V_HIGGS, 1.0e16) * 1e9
        assert m_nu_ev == pytest.approx(0.00298, abs=1e-5)
        assert m_nu_ev < MAJORANA_PARAMS['M_NU_NEXT_EV']

    def test_M_R_upper_band_matches_observed_with_O1_yukawa(self):
        m_r = seesaw_m_r_from_observed(1.0, V_HIGGS, 0.05e-9)
        assert m_r == pytest.approx(6.06e14, rel=1e-3)

    @pytest.mark.parametrize('bound, y', [('M_R_LOWER_BOUND_GEV', 1.29e-3),
                                          ('M_R_UPPER_BOUND_GEV', 1.29)])
    def test_yukawa_at_the_ends_of_the_scan(self, bound, y):
        # The values quoted in the provenance of the two ends
        m_r = seesaw_m_r_from_observed(y, V_HIGGS, MAJORANA_PARAMS['M_NU_HEAVIEST_EV'] * 1e-9)
        assert m_r == pytest.approx(MAJORANA_PARAMS[bound], rel=1e-2)

    def test_seesaw_inversion_round_trip(self):
        # m_ν → M_R → m_ν round-trip
        y, v, m_nu = 0.5, V_HIGGS, 0.05e-9
        m_r = seesaw_m_r_from_observed(y, v, m_nu)
        m_nu_back = seesaw_neutrino_mass(y, v, m_r)
        assert m_nu_back == pytest.approx(m_nu, rel=1e-12, abs=0)

    def test_seesaw_monotonicity_in_M_R(self):
        # Larger M_R → smaller m_ν (Type-I seesaw signature)
        m_nu_1 = seesaw_neutrino_mass(1.0, V_HIGGS, 1.0e13)
        m_nu_2 = seesaw_neutrino_mass(1.0, V_HIGGS, 1.0e14)
        m_nu_3 = seesaw_neutrino_mass(1.0, V_HIGGS, 1.0e15)
        assert m_nu_1 > m_nu_2 > m_nu_3
        # Factor-of-10 in M_R should give factor-of-10 in m_ν (linear)
        assert m_nu_1 == pytest.approx(10 * m_nu_2, rel=1e-12, abs=0)
        assert m_nu_2 == pytest.approx(10 * m_nu_3, rel=1e-12, abs=0)

    def test_zero_yukawa_gives_zero_mass(self):
        assert seesaw_neutrino_mass(0.0, V_HIGGS, 1e14) == 0.0

    def test_negative_or_zero_M_R_raises(self):
        with pytest.raises(ValueError):
            seesaw_neutrino_mass(1.0, V_HIGGS, 0.0)
        with pytest.raises(ValueError):
            seesaw_neutrino_mass(1.0, V_HIGGS, -1e14)

    def test_zero_or_negative_v_raises(self):
        with pytest.raises(ValueError):
            seesaw_neutrino_mass(1.0, 0.0, 1e14)


class TestNeutrinoMassFromOscillations:
    """Light-neutrino-mass derivation from NuFit-6.0 splittings."""

    def test_m_nu_heaviest_NO_value(self):
        m3 = m_nu_heaviest_from_atmospheric_splitting(
            MAJORANA_PARAMS['DELTA_M_SQ_31_EV2'])
        # NuFit-6.0 best fit Δm²_31 → m₃ ≈ 0.0501 eV
        assert m3 == pytest.approx(MAJORANA_PARAMS['M_NU_HEAVIEST_EV'],
                                   rel=1e-3)

    def test_m_nu_next_value_consistency(self):
        m2 = m_nu_heaviest_from_atmospheric_splitting(
            MAJORANA_PARAMS['DELTA_M_SQ_21_EV2'])
        # m₂ ≈ √Δm²_21 ≈ 8.65 meV
        assert m2 == pytest.approx(MAJORANA_PARAMS['M_NU_NEXT_EV'],
                                   rel=1e-3)

    def test_negative_splitting_raises(self):
        with pytest.raises(ValueError):
            m_nu_heaviest_from_atmospheric_splitting(-1.0e-3)


class TestPMNSUnitarity:
    """PMNS standard parameterization — unitarity, hierarchy."""

    def _u_at_nufit(self):
        """PMNS at NuFit-6.0 best-fit (NO)."""
        return pmns_unitary_matrix(
            np.deg2rad(MAJORANA_PARAMS['THETA_12_DEG']),
            np.deg2rad(MAJORANA_PARAMS['THETA_13_DEG']),
            np.deg2rad(MAJORANA_PARAMS['THETA_23_DEG']),
            np.deg2rad(MAJORANA_PARAMS['DELTA_CP_DEG']),
        )

    def test_unitarity_at_nufit(self):
        U = self._u_at_nufit()
        I = U @ U.conj().T
        assert np.allclose(I, np.eye(3), atol=1e-12)

    def test_unitarity_with_majorana_phases(self):
        U = pmns_unitary_matrix(
            np.deg2rad(33.68), np.deg2rad(8.56), np.deg2rad(43.3),
            np.deg2rad(212), alpha_1=0.7, alpha_2=1.3,
        )
        I = U @ U.conj().T
        assert np.allclose(I, np.eye(3), atol=1e-12)

    def test_U_e3_squared_matches_sin2_theta_13(self):
        U = self._u_at_nufit()
        sin2_t13 = math.sin(np.deg2rad(MAJORANA_PARAMS['THETA_13_DEG'])) ** 2
        assert abs(U[0, 2]) ** 2 == pytest.approx(sin2_t13, rel=1e-12)

    def test_PMNS_hierarchy_normal_ordering(self):
        # NO best-fit hierarchy: |U_e1| > |U_e2| > |U_e3|
        U = self._u_at_nufit()
        assert abs(U[0, 0]) > abs(U[0, 1]) > abs(U[0, 2])

    def test_majorana_phases_dont_change_magnitudes(self):
        # Right-multiplication by diag(α₁/2, α₂/2, 0) is unitary;
        # row magnitudes squared (per element) should match Dirac case
        U_dirac = self._u_at_nufit()
        U_majorana = pmns_unitary_matrix(
            np.deg2rad(33.68), np.deg2rad(8.56), np.deg2rad(43.3),
            np.deg2rad(212), alpha_1=0.7, alpha_2=1.3,
        )
        # For each entry, |U_dirac[i,j]| == |U_majorana[i,j]|
        assert np.allclose(np.abs(U_dirac), np.abs(U_majorana), atol=1e-12)


class TestEffectiveMajoranaMass:
    """0νββ amplitude m_ββ — embedding-agnostic algebraic content."""

    def test_m_bb_NO_with_massless_lightest(self):
        U = pmns_unitary_matrix(
            np.deg2rad(33.68), np.deg2rad(8.56), np.deg2rad(43.3),
            np.deg2rad(212),
        )
        m_bb = m_beta_beta_effective(U, [
            0.0,
            MAJORANA_PARAMS['M_NU_NEXT_EV'],
            MAJORANA_PARAMS['M_NU_HEAVIEST_EV'],
        ])
        assert 1.4e-3 < m_bb < 3.8e-3
        # Below the LEGEND-1000 sensitivity for every choice of phases
        _, hi = m_beta_beta_range(
            np.sin(np.deg2rad(33.68)) ** 2, np.sin(np.deg2rad(8.56)) ** 2,
            [0.0, MAJORANA_PARAMS['M_NU_NEXT_EV'], MAJORANA_PARAMS['M_NU_HEAVIEST_EV']])
        assert m_bb < hi < 1e-3 * MAJORANA_PARAMS['M_BB_LEGEND_MEV_LOWER']

    def test_equal_masses_are_not_excluded_for_every_matrix_element(self):
        # At 0.2 eV the phases can lower m_ββ below the weakest KamLAND-Zen limit.
        s12, s13 = (math.sin(math.radians(MAJORANA_PARAMS[k])) ** 2
                    for k in ('THETA_12_DEG', 'THETA_13_DEG'))
        lo, hi = m_beta_beta_range(s12, s13, [200.0] * 3)
        assert MAJORANA_PARAMS['M_BB_KAMLAND_ZEN_MEV_LOWER'] < lo
        assert lo < MAJORANA_PARAMS['M_BB_KAMLAND_ZEN_MEV_UPPER'] < hi

    def test_legend_covers_inverted_ordering_only_for_most_matrix_elements(self):
        dm32, dm21 = (MAJORANA_PARAMS[k] for k in ('DELTA_M_SQ_32_IO_EV2', 'DELTA_M_SQ_21_EV2'))
        s12, s13 = (math.sin(math.radians(MAJORANA_PARAMS[k])) ** 2
                    for k in ('THETA_12_DEG', 'THETA_13_IO_DEG'))
        lo, hi = m_beta_beta_range(s12, s13, [math.sqrt(dm32 - dm21) * 1e3,
                                              math.sqrt(dm32) * 1e3, 0.0])
        assert lo == pytest.approx(18.4, abs=1.3)  # arXiv:2107.11462
        assert MAJORANA_PARAMS['M_BB_LEGEND_MEV_LOWER'] < lo
        assert lo < MAJORANA_PARAMS['M_BB_LEGEND_MEV_UPPER']
        assert hi == pytest.approx(48.2, abs=0.1)

    @pytest.mark.parametrize('m1', [0.0, 3.0, 40.0])
    def test_range_is_the_envelope_over_the_phases(self, m1):
        p = MAJORANA_PARAMS
        masses = [m1, math.hypot(m1, 1e3 * math.sqrt(p['DELTA_M_SQ_21_EV2'])),
                  math.hypot(m1, 1e3 * math.sqrt(p['DELTA_M_SQ_31_EV2']))]
        angles = [math.radians(p[k]) for k in ('THETA_12_DEG', 'THETA_13_DEG', 'THETA_23_DEG',
                                               'DELTA_CP_DEG')]
        phases = np.linspace(0, 2 * np.pi, 72, endpoint=False)
        values = [m_beta_beta_effective(pmns_unitary_matrix(*angles, a, b), masses)
                  for a in phases for b in phases]
        lo, hi = m_beta_beta_range(math.sin(angles[0]) ** 2, math.sin(angles[1]) ** 2, masses)
        assert lo - 1e-9 <= min(values) <= lo + 0.05 * hi
        assert 0.995 * hi <= max(values) <= hi + 1e-9

    def test_range_rejects_bad_input(self):
        with pytest.raises(ValueError):
            m_beta_beta_range(1.2, 0.02, [0, 1, 2])
        with pytest.raises(ValueError):
            m_beta_beta_range(0.3, 0.02, [-1, 1, 2])

    def test_m_bb_at_equal_masses_without_majorana_phases(self):
        U = pmns_unitary_matrix(
            np.deg2rad(33.68), np.deg2rad(8.56), np.deg2rad(43.3),
            np.deg2rad(212),
        )
        m_bb = m_beta_beta_effective(U, [0.2, 0.2, 0.2])
        # m_ββ should be substantially above the 28 meV most-stringent bound
        assert m_bb > MAJORANA_PARAMS['M_BB_KAMLAND_ZEN_MEV_LOWER'] / 1000.0

    def test_m_bb_invalid_shape_raises(self):
        with pytest.raises(ValueError):
            m_beta_beta_effective(np.eye(3), [0.0, 0.001])  # only 2 masses


class TestZ16Compatibility:
    """ℤ₁₆ singlet-branch index — Embedding III bridge to HiddenSectorClassification."""

    def test_three_nu_R_yields_index_three(self):
        # The Wave-2 Z₁₆ bridge theorem
        assert majorana_rung_z16_compatibility_index(3) == 3

    def test_three_nu_R_saturates_full_anomaly(self):
        # SM-without-ν_R: 45 ≡ -3 mod 16; +3 from ν_R → 48 ≡ 0 mod 16
        sm_anomaly = 45
        n_nu_r = 3
        total_mod16 = (sm_anomaly + n_nu_r) % 16
        assert total_mod16 == 0
        assert majorana_rung_z16_compatibility_index(n_nu_r) + (
            sm_anomaly % 16) == 16  # 3 + 13 = 16

    def test_index_zero_for_no_nu_R(self):
        assert majorana_rung_z16_compatibility_index(0) == 0

    def test_index_periodic_mod_16(self):
        # N = 19 is the next solution in HiddenSectorClassification.all_singlet_solutions_bounded
        assert majorana_rung_z16_compatibility_index(19) == 3
        assert majorana_rung_z16_compatibility_index(35) == 3

    def test_negative_n_raises(self):
        with pytest.raises(ValueError):
            majorana_rung_z16_compatibility_index(-1)


class TestWave2bDecouplingHelpers:
    """Wave 2b numerical estimates that ground paper 21 §6 prose.

    The dim-5 / dim-6 / Weinberg-mass numerical claims in the paper come
    from `(M_W / Λ_ADW)^k` and `v² / Λ_ADW` — these tests verify the
    formulas reproduce the paper-quoted values."""

    def test_dim5_suppression_at_ew_scale(self):
        # Paper 21 §6: dim-5 LNV suppression ≈ 8e-13 at E = M_W = 80 GeV,
        # Λ_ADW = 10^14 GeV
        result = majorana_decoupling_suppression(80.0, 1.0e14, k=1)
        assert result == pytest.approx(8.0e-13, rel=1e-6, abs=0)

    def test_dim6_suppression_at_ew_scale(self):
        # Paper 21 §6: dim-6 generic suppression ≈ 6e-25 at the same point
        result = majorana_decoupling_suppression(80.0, 1.0e14, k=2)
        assert result == pytest.approx(6.4e-25, rel=1e-6, abs=0)

    def test_dim6_tighter_than_dim5_in_decoupling_regime(self):
        # Lean theorem: dim6_tighter_than_dim5_in_decoupling_regime
        d5 = majorana_decoupling_suppression(80.0, 1.0e14, k=1)
        d6 = majorana_decoupling_suppression(80.0, 1.0e14, k=2)
        assert d6 < d5  # at E < Λ, (E/Λ)² < (E/Λ)

    def test_weinberg_induced_neutrino_mass_at_canonical(self):
        # c = 0.1 and Λ = 10^14 GeV give 0.030 eV
        m_nu_ev = weinberg_induced_neutrino_mass(V_HIGGS, 1.0e14) * 1e9
        assert m_nu_ev == pytest.approx(0.0303, rel=1e-3)

    def test_weinberg_operator_agrees_with_the_seesaw(self):
        # Integrating out ν_R gives c/Λ = y²/M_R
        assert weinberg_induced_neutrino_mass(V_HIGGS, 2.0e13, c_wilson=0.09) == pytest.approx(
            seesaw_neutrino_mass(0.3, V_HIGGS, 2.0e13), rel=1e-12, abs=0)

    def test_decoupling_suppression_invalid_k_raises(self):
        with pytest.raises(ValueError):
            majorana_decoupling_suppression(80.0, 1.0e14, k=3)
        with pytest.raises(ValueError):
            majorana_decoupling_suppression(80.0, 1.0e14, k=0)

    def test_decoupling_suppression_negative_inputs_raise(self):
        with pytest.raises(ValueError):
            majorana_decoupling_suppression(-1.0, 1.0e14, k=1)
        with pytest.raises(ValueError):
            majorana_decoupling_suppression(80.0, 0.0, k=1)

    def test_weinberg_negative_inputs_raise(self):
        with pytest.raises(ValueError):
            weinberg_induced_neutrino_mass(0.0, 1.0e14)
        with pytest.raises(ValueError):
            weinberg_induced_neutrino_mass(V_HIGGS, -1.0)


class TestMajoranaRungParametersConsistency:
    """MAJORANA_PARAMS dict invariants — values must be physically sensible."""

    def test_M_R_band_ordered(self):
        assert (MAJORANA_PARAMS['M_R_LOWER_BOUND_GEV']
                < MAJORANA_PARAMS['M_R_FIDUCIAL_GEV']
                < MAJORANA_PARAMS['M_R_UPPER_BOUND_GEV'])

    def test_mass_splittings_consistent_with_NO(self):
        # |Δm²_31| > Δm²_21 (atmospheric > solar)
        assert (MAJORANA_PARAMS['DELTA_M_SQ_31_EV2']
                > MAJORANA_PARAMS['DELTA_M_SQ_21_EV2'])

    def test_mixing_angles_in_first_quadrant(self):
        for key in ('THETA_12_DEG', 'THETA_13_DEG', 'THETA_23_DEG'):
            assert 0 < MAJORANA_PARAMS[key] < 90

    def test_theta_13_smallest(self):
        # Reactor angle is the smallest mixing angle in the SM
        assert MAJORANA_PARAMS['THETA_13_DEG'] < MAJORANA_PARAMS['THETA_12_DEG']
        assert MAJORANA_PARAMS['THETA_13_DEG'] < MAJORANA_PARAMS['THETA_23_DEG']

    def test_angles_reproduce_the_sines_in_the_nufit_table(self):
        # NuFit-6.0, Table 1, IC24 with SK atmospheric data: the sin² column
        for key, sin2 in [('THETA_12_DEG', 0.308), ('THETA_13_DEG', 0.02215),
                          ('THETA_13_IO_DEG', 0.02231), ('THETA_23_DEG', 0.470)]:
            assert math.sin(math.radians(MAJORANA_PARAMS[key])) ** 2 == pytest.approx(
                sin2, rel=3e-3)

    @pytest.mark.parametrize('key, value', [
        # NuFit-6.0, Table 1, IC24 with SK atmospheric data
        ('DELTA_M_SQ_21_EV2', 7.49e-5), ('DELTA_M_SQ_31_EV2', 2.513e-3),
        ('DELTA_M_SQ_32_IO_EV2', 2.484e-3), ('DELTA_CP_DEG', 212),
        # KamLAND-Zen, arXiv:2406.11438, and LEGEND-1000, arXiv:2107.11462
        ('M_BB_KAMLAND_ZEN_MEV_LOWER', 28), ('M_BB_KAMLAND_ZEN_MEV_UPPER', 122),
        ('M_BB_LEGEND_MEV_LOWER', 9), ('M_BB_LEGEND_MEV_UPPER', 21),
    ])
    def test_values_equal_the_published_ones(self, key, value):
        assert MAJORANA_PARAMS[key] == pytest.approx(value, rel=1e-9, abs=0)

    def test_kamland_zen_bound_brackets_legend_reach(self):
        # KamLAND-Zen current bound is above LEGEND-1000 projected reach
        assert (MAJORANA_PARAMS['M_BB_KAMLAND_ZEN_MEV_LOWER']
                > MAJORANA_PARAMS['M_BB_LEGEND_MEV_UPPER'])

    def test_yukawa_band_ordered(self):
        assert (MAJORANA_PARAMS['Y_NU_LOWER']
                < MAJORANA_PARAMS['Y_NU_UPPER'])

    def test_neutrino_mass_anchors_consistent(self):
        # m_ν_heaviest > m_ν_next (NO ordering with m_lightest = 0)
        assert (MAJORANA_PARAMS['M_NU_HEAVIEST_EV']
                > MAJORANA_PARAMS['M_NU_NEXT_EV'])
        # m_ν_heaviest ≈ √Δm²_31
        m3_check = math.sqrt(MAJORANA_PARAMS['DELTA_M_SQ_31_EV2'])
        assert MAJORANA_PARAMS['M_NU_HEAVIEST_EV'] == pytest.approx(
            m3_check, rel=1e-3)
