"""Tests for top-quark condensation: minimal model and Hill's extended bound state."""

from __future__ import annotations

import math

import numpy as np
import pytest
from scipy.linalg import eigh_tridiagonal

from src.core.constants import EW_PARAMS, TOP_CONDENSATION
from src.core.formulas import (
    bilocal_quartic_estimate,
    one_loop_gauge_couplings_sq,
    one_loop_top_higgs_running,
    pagels_stokar_vev_sq,
    quark_loop_couplings_sq,
)
from src.scalar_rung import (
    bilocal_coupling,
    bilocal_excess,
    bilocal_scale,
    bilocal_yukawa,
    compositeness_masses,
    higgs_mass_from_vanishing_quartic,
    quark_loop_masses,
)

# Cvetič 1999, Table I: cutoff, quark-loop (m_t, m_H), one-loop running (m_t, m_H), in GeV
TABLE_I = [
    (1e19, 143, 289.5, 218, 239),
    (1e17, 153, 309, 223, 246),
    (1e15, 165, 333, 229, 256),
    (1e13, 179.5, 364, 237, 268),
    (1e11, 200, 406, 248, 285),
    (1e9, 228, 468, 264, 310),
    (1e7, 276, 571.5, 293, 354),
    (1e5, 378, 814.5, 360, 455),
    (1e4, 519, 1235, 455, 605),
]


class TestMinimalModel:
    @pytest.mark.parametrize("cutoff,m_t,m_h,_t,_h", TABLE_I)
    def test_quark_loop_table(self, cutoff, m_t, m_h, _t, _h):
        assert quark_loop_masses(cutoff) == pytest.approx((m_t, m_h), abs=0.55)

    @pytest.mark.parametrize("cutoff,_t,_h,m_t,m_h", TABLE_I)
    def test_one_loop_table(self, cutoff, _t, _h, m_t, m_h):
        assert compositeness_masses(cutoff) == pytest.approx((m_t, m_h), rel=0.01)

    def test_quark_loop_ratio_is_two(self):
        # m_H = 2 m_t up to the running between the two scales
        m_t, m_h = quark_loop_masses(1e19)
        assert 2.0 < m_h / m_t < 2.03

    def test_both_masses_exceed_experiment(self):
        for cutoff in np.logspace(4, 19, 6):
            m_t, m_h = compositeness_masses(cutoff)
            assert m_t > 1.2 * EW_PARAMS["M_TOP_GEV"] and m_h > 1.8 * EW_PARAMS["M_H_GEV"]

    def test_rejects_low_cutoff(self):
        with pytest.raises(ValueError):
            compositeness_masses(1e3)
        with pytest.raises(ValueError):
            quark_loop_couplings_sq(100.0, 50.0)


class TestRunning:
    def test_gauge_couplings_at_m_z(self):
        g = (0.127, 0.446, 1.44)
        assert one_loop_gauge_couplings_sq(91.0, g, 91.0) == pytest.approx(g)
        up = one_loop_gauge_couplings_sq(1e4, g, 91.0)
        # d(1/g²)/d ln μ = −b/8π²
        slope = [(1 / u - 1 / a) / math.log(1e4 / 91.0) * 8 * math.pi ** 2 for u, a in zip(up, g)]
        assert slope == pytest.approx([-41 / 6, 19 / 6, 7])

    def test_gauge_inputs(self):
        # Cvetič, after Eq. (2.20)
        assert [TOP_CONDENSATION[k] for k in ("G1_SQ_MZ", "G2_SQ_MZ", "G3_SQ_MZ")] == [
            0.127, 0.446, 1.44]

    def test_yukawa_only(self):
        d_y, d_lam = one_loop_top_higgs_running(1.0, 0.0, (0.0, 0.0, 0.0))
        k = 16 * math.pi ** 2
        assert d_y == pytest.approx(9 / k) and d_lam == pytest.approx(-12 / k)

    def test_gauge_terms(self):
        k = 16 * math.pi ** 2
        d_y, d_lam = one_loop_top_higgs_running(1.0, 1.0, (0.1, 0.2, 0.3))
        assert d_y * k == pytest.approx(9 - 2 * (2.4 + 0.45 + 17 / 120))
        assert d_lam * k == pytest.approx(12 - 2.1 + 0.09 + 0.03 + 0.0075)


class TestExtendedBoundState:
    def test_critical_coupling(self):
        # Hill, Eq. (87)
        assert bilocal_coupling(0.0) == pytest.approx(1.06940, abs=5e-6)

    def test_scale_is_six_tev(self):
        # Hill, Eqs. (114) and (122): 5.9 TeV by an estimate, 5.23 TeV with a fit
        assert bilocal_scale(1.0, 88.0) == pytest.approx(5.99e3, rel=2e-3)

    def test_default_mass_parameter_is_m_h_over_root_two(self):
        assert bilocal_scale() == pytest.approx(
            bilocal_scale(1.0, 88.0) * EW_PARAMS["M_H_GEV"] / math.sqrt(2) / 88.0)
        assert bilocal_scale() == pytest.approx(6.03e3, rel=2e-3)

    def test_eigenvalue_equation(self):
        # u″ = (μ² − c e^(−2r)/r) u on a grid, lowest eigenvalue −μ²
        mu, n, r_max = 0.1, 4000, 60.0
        s = np.linspace(0, 1, n + 2)[1:-1]
        r, h = r_max * s ** 2, 1 / (n + 1)
        # u = √(r′) w turns the equation in s into a symmetric matrix
        dr = 2 * r_max * s
        half = 2 * r_max * np.linspace(h / 2, 1 - h / 2, n + 1)
        diag = (1 / half[:-1] + 1 / half[1:]) / h ** 2 / dr
        off = -1 / half[1:-1] / h ** 2 / np.sqrt(dr[:-1] * dr[1:])
        c = math.pi * bilocal_coupling(mu)
        low = eigh_tridiagonal(diag - c * np.exp(-2 * r) / r, off, select="i",
                               select_range=(0, 0))[0][0]
        assert low == pytest.approx(-mu ** 2, rel=0.01)

    def test_yukawa_grows_like_the_square_root(self):
        assert bilocal_yukawa(0.004) / bilocal_yukawa(0.001) == pytest.approx(2.0, rel=0.01)

    def test_tuning_is_linear(self):
        assert bilocal_excess(0.01) == pytest.approx(6.742e-3, rel=1e-3)
        assert bilocal_excess(0.02) / bilocal_excess(0.01) == pytest.approx(2.0, rel=0.01)

    def test_quartic_estimate(self):
        # Hill, Eq. (131): 0.23; and the equation it solves
        lam = bilocal_quartic_estimate(1.0, 6000 / 88)
        assert lam == pytest.approx(0.23, abs=0.001)
        c = 3 / (4 * math.pi ** 2) * math.log(6000 / 88)
        assert lam == pytest.approx((1 - lam - lam ** 2) * c)
        for g in (0.7, 1.3):
            lam = bilocal_quartic_estimate(g, 6000 / 88)
            assert lam == pytest.approx((g ** 4 - g ** 2 * lam - lam ** 2) * c)

    def test_higgs_mass_with_gauge_couplings(self):
        # Running top mass of 163 GeV, and the pole mass, which gives too much
        assert higgs_mass_from_vanishing_quartic(6e3, 163.0) == pytest.approx(98.5, abs=0.5)
        assert higgs_mass_from_vanishing_quartic(6e3) == pytest.approx(109.8, abs=0.5)

    def test_quartic_without_gauge_couplings(self):
        # A constant Yukawa coupling of 1: dλ/dt = 12(λ² + λ − 1)/16π² has a closed solution
        lam, t, dt = 0.0, math.log(6e3), -1e-4
        while t > math.log(123.0):
            lam += dt * one_loop_top_higgs_running(1.0, lam, (0.0, 0.0, 0.0))[1]
            t += dt
        x = lambda y: math.log((y + (1 + math.sqrt(5)) / 2) / ((math.sqrt(5) - 1) / 2 - y))
        assert (x(lam) - x(0.0)) / math.sqrt(5) == pytest.approx(
            12 / (16 * math.pi ** 2) * math.log(6e3 / 123.0), rel=1e-3)
        # Integrated, the estimate of Eq. (131) becomes 0.267, or a Higgs mass of 127 GeV
        assert lam > bilocal_quartic_estimate(1.0, 6e3 / 123.0)

    def test_rejects_bad_input(self):
        with pytest.raises(ValueError):
            bilocal_coupling(0.5)
        with pytest.raises(ValueError):
            bilocal_yukawa(0.0)
        with pytest.raises(ValueError):
            bilocal_quartic_estimate(1.0, 0.5)
        with pytest.raises(ValueError):
            higgs_mass_from_vanishing_quartic(100.0)
        with pytest.raises(ValueError):
            higgs_mass_from_vanishing_quartic(6e3, 100.0)
        for g_y in (0.05, 3.0):
            with pytest.raises(ValueError):
                bilocal_scale(g_y)
        with pytest.raises(ValueError):
            quark_loop_masses(1e3)


class TestPagelsStokar:
    def test_electroweak_scale(self):
        # The quark-loop top mass at 10^19 GeV reproduces v
        assert pagels_stokar_vev_sq(3, 143.4, 1e19) == pytest.approx(246.2 ** 2, rel=2e-3)

    def test_grows_with_the_cutoff(self):
        assert pagels_stokar_vev_sq(3, 173.0, 1e19) > pagels_stokar_vev_sq(3, 173.0, 1e15)

    def test_rejects_nonpositive(self):
        for args in ((0, 173.0, 1e19), (3, 0.0, 1e19), (3, 173.0, 100.0)):
            with pytest.raises(ValueError):
                pagels_stokar_vev_sq(*args)
