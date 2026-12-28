"""Phase 5z Wave 1 tests: scalar-rung interpretation."""

from __future__ import annotations

import math

import numpy as np
import pytest

from src.core.constants import EW_PARAMS
from src.core.formulas import (
    mexican_hat_potential,
    mexican_hat_vev,
    higgs_mass_from_vev,
    w_mass_from_vev,
    z_mass_from_vev,
    ew_mass_ratio_cos_theta_w,
    yukawa_overlap_coefficient,
    higgs_mass_from_gap,
    njl_coupling_over_critical,
    njl_excess_coupling,
    scalar_rung_quantitative_match,
)
from src.scalar_rung import (
    anderson_higgs_w_z_masses,
    cos_theta_w_consistency,
    higgs_mass_scan,
    quantitative_match_grid,
    required_excess_coupling,
)


class TestMexicanHat:
    """Tree-level Mexican-hat potential and VEV."""

    def test_potential_at_zero(self):
        # V(0) = 0 by definition
        assert mexican_hat_potential(0.0, 1.0, 1.0) == pytest.approx(0.0)

    def test_potential_negative_at_small_phi(self):
        # V(φ) < 0 for 0 < |φ| < v: the broken phase is energetically favored
        v = mexican_hat_vev(1.0, 1.0)
        small = v * 0.5
        assert mexican_hat_potential(small, 1.0, 1.0) < 0.0

    def test_vev_textbook_relation(self):
        # v² = μ²/λ in the SM textbook convention
        assert mexican_hat_vev(2.0, 0.5) == pytest.approx(2.0)
        assert mexican_hat_vev(1.0, 1.0) == pytest.approx(1.0)

    def test_vev_reproduces_v_ew(self):
        # μ² = λ·v² → v = √(μ²/λ) = v_EW
        v = EW_PARAMS["V_EW_GEV"]
        lam = EW_PARAMS["LAMBDA_SM_HIGGS"]
        mu_sq = lam * v ** 2
        assert mexican_hat_vev(mu_sq, lam) == pytest.approx(v, rel=1e-6)

    def test_higgs_mass_tree_level(self):
        # m_H² = 2μ² ⇒ m_H = √(2μ²)
        v = EW_PARAMS["V_EW_GEV"]
        lam = EW_PARAMS["LAMBDA_SM_HIGGS"]
        mu_sq = lam * v ** 2
        # Reproduces 125.25 GeV within RG running uncertainty
        assert higgs_mass_from_vev(mu_sq, lam) == pytest.approx(
            EW_PARAMS["M_H_GEV"], rel=0.01
        )

    def test_higgs_mass_double_form(self):
        # Equivalent forms: m_H² = 2μ² = 2λv²
        mu_sq = 2.0
        lam = 0.5
        v = math.sqrt(mu_sq / lam)
        assert higgs_mass_from_vev(mu_sq, lam) ** 2 == pytest.approx(2 * mu_sq)
        assert higgs_mass_from_vev(mu_sq, lam) ** 2 == pytest.approx(
            2 * lam * v ** 2
        )

    def test_negative_inputs_rejected(self):
        with pytest.raises(ValueError):
            mexican_hat_vev(-1.0, 1.0)
        with pytest.raises(ValueError):
            higgs_mass_from_vev(1.0, 0.0)


class TestAndersonHiggs:
    """W/Z mass matrix from the scalar-channel VEV."""

    def test_w_mass_at_pdg(self):
        m_w, _ = anderson_higgs_w_z_masses()
        # Tree level against measurement: 80.23 and 80.37 GeV
        assert m_w == pytest.approx(EW_PARAMS["M_W_GEV"], rel=0.002)

    def test_gauge_couplings_follow_from_their_inputs(self):
        # α⁻¹(M_Z) = 127.930 and sin²θ_W, both MS-bar (PDG 2024)
        e_sq, s_sq = 4 * np.pi / 127.930, EW_PARAMS["SIN2_THETA_W"]
        assert EW_PARAMS["G_SU2"] == pytest.approx((e_sq / s_sq) ** 0.5, abs=5e-5)
        assert EW_PARAMS["G_U1Y"] == pytest.approx((e_sq / (1 - s_sq)) ** 0.5, abs=5e-5)

    def test_z_mass_at_pdg(self):
        _, m_z = anderson_higgs_w_z_masses()
        assert m_z == pytest.approx(EW_PARAMS["M_Z_GEV"], rel=0.005)

    def test_cos_theta_w_consistency(self):
        out = cos_theta_w_consistency()
        assert out["abs_error"] < 1e-4

    def test_z_ge_w_always(self):
        # M_Z ≥ M_W for any g, g' ≥ 0 (Lean: zMass_ge_wMass)
        for g in [0.1, 0.5, 1.0, 2.0]:
            for g_prime in [0.0, 0.1, 0.5, 1.0]:
                m_w = w_mass_from_vev(g, 1.0)
                m_z = z_mass_from_vev(g, g_prime, 1.0)
                assert m_z >= m_w - 1e-12

    def test_z_strictly_greater_when_g_prime_pos(self):
        # When g' > 0, M_Z > M_W strictly (Lean: wMass_lt_zMass_of_g'_pos)
        m_w = w_mass_from_vev(1.0, 1.0)
        m_z = z_mass_from_vev(1.0, 0.5, 1.0)
        assert m_z > m_w

    def test_w_z_ratio_uses_cos_theta_w(self):
        # M_W/M_Z = cos θ_W (Lean: wMass_div_zMass)
        g = EW_PARAMS["G_SU2"]
        g_prime = EW_PARAMS["G_U1Y"]
        v = 1.0
        ratio = w_mass_from_vev(g, v) / z_mass_from_vev(g, g_prime, v)
        cos_tw = ew_mass_ratio_cos_theta_w(g, g_prime)
        assert ratio == pytest.approx(cos_tw, rel=1e-12)


class TestYukawaOverlap:
    """Stand-in Yukawa overlap (Lean: yukawaCoupling_*)."""

    def test_linear_in_overlap(self):
        # y(α) = α · normalization (Lean: yukawaCoupling_additive)
        norm = 1.0
        for alpha in [0.0, 0.1, 0.5, 1.0]:
            assert yukawa_overlap_coefficient(alpha, vev=1.0,
                                               normalization=norm) == pytest.approx(alpha * norm)

    def test_zero_overlap_zero_coupling(self):
        # y_f = 0 ⇔ overlap = 0 (Lean: yukawaCoupling_eq_zero_iff)
        assert yukawa_overlap_coefficient(0.0, vev=1.0,
                                           normalization=1.0) == 0.0

    def test_top_yukawa_unity_natural(self):
        # Top Yukawa near unity is the natural overlap-density value
        y_top = EW_PARAMS["Y_TOP"]
        assert 0.5 < y_top < 1.5


class TestHiggsMassFromGap:
    """m_H = 2m with m from the mean-field gap equation."""

    @pytest.mark.parametrize("ratio", [1e-14, 1e-6, 1e-2, 0.5, 1.0, 3.0])
    def test_mass_solves_the_gap_equation_integral(self, ratio):
        """The closed form against the momentum integral it comes from, at 60 digits.

        Lean: LeptonNumberPairing.gap_iff_coupling
        """
        mp = pytest.importorskip("mpmath")
        with mp.workdps(60):
            m = mp.mpf(ratio)
            # Λ = 1. The integral of k³/(k² + m²) over [0, 1] is 1/2 at m = 0.
            integral = mp.quad(lambda k: k ** 3 / (k ** 2 + m ** 2), [0, m, 1] if m < 1 else [0, 1])
            excess = float((mp.mpf(1) / 2 - integral) / integral)
        assert njl_excess_coupling(ratio, 1.0) == pytest.approx(excess, rel=1e-10, abs=0)

    def test_no_condensate_at_or_below_the_critical_coupling(self):
        assert higgs_mass_from_gap(0.0, 1e3) == 0.0
        assert higgs_mass_from_gap(-0.1, 1e3) == 0.0
        assert higgs_mass_from_gap(1e-9, 1e3) > 0.0

    def test_mass_equals_cutoff_at_known_coupling(self):
        # z = 1: G/G_c = 1/(1 − ln 2)
        assert njl_coupling_over_critical(1.0, 1.0) == pytest.approx(1 / (1 - np.log(2)))

    @pytest.mark.parametrize("lambda_uv", [1e3, 1e4, 1e16, 1e19])
    def test_round_trip(self, lambda_uv):
        excess = required_excess_coupling(lambda_uv)
        assert higgs_mass_from_gap(excess, lambda_uv) == pytest.approx(EW_PARAMS["M_H_GEV"], rel=1e-9)

    def test_required_tuning(self):
        assert required_excess_coupling(1e3) == pytest.approx(2.22e-2, rel=5e-3, abs=0)
        assert required_excess_coupling(1e4) == pytest.approx(3.98e-4, rel=5e-3, abs=0)
        assert required_excess_coupling(1e16) == pytest.approx(2.56e-27, rel=5e-3, abs=0)

    def test_invalid_inputs_rejected(self):
        with pytest.raises(ValueError):
            njl_excess_coupling(0.0, 1e3)
        with pytest.raises(ValueError):
            njl_excess_coupling(1.0, -1.0)
        with pytest.raises(ValueError):
            njl_excess_coupling(float("nan"), 1e3)
        with pytest.raises(ValueError):
            higgs_mass_from_gap(0.1, 0.0)
        with pytest.raises(ValueError):
            higgs_mass_from_gap(1e12, 1.0)

    def test_match_predicate(self):
        # Lean: ScalarRungInterpretation.scalar_rung_match_excludes_far_predictions
        m_h = EW_PARAMS["M_H_GEV"]
        assert scalar_rung_quantitative_match(m_h, m_h, 0.5)
        assert not scalar_rung_quantitative_match(0.0, m_h, 0.5)


class TestParameterScans:
    """Grids over the cutoff and the excess coupling."""

    def test_scan_shape_and_monotonicity(self):
        lam = np.array([1e3, 1e4, 1e5])
        excess = np.array([-0.1, 1e-3, 1e-2])
        out = higgs_mass_scan(lam, excess)
        assert out.shape == (3, 3)
        assert (out[:, 0] == 0).all()
        assert (np.diff(out[:, 1:], axis=0) > 0).all()
        assert (np.diff(out, axis=1) > 0).all()

    def test_match_grid_finds_only_the_tuned_cell(self):
        lam = np.array([1e4])
        excess = np.array([-1e-2, required_excess_coupling(1e4), 1e-2])
        match = quantitative_match_grid(lam, excess)
        assert match.dtype == bool
        assert match.tolist() == [[False, True, False]]

    def test_match_grid_defaults(self):
        # The default band is 50% around the observed mass
        lam = 1e4
        m_h = EW_PARAMS["M_H_GEV"]
        excess = np.array([required_excess_coupling(lam, f * m_h) for f in (0.45, 0.55, 1.45, 1.55)])
        assert quantitative_match_grid(np.array([lam]), excess).tolist() == [[False, True, True, False]]
        assert scalar_rung_quantitative_match(1.45 * m_h) and not scalar_rung_quantitative_match(1.55 * m_h)


