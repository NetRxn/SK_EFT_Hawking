"""Tests for electroweak baryogenesis and the separate Z₁₆ condition.

Mirrors ``EWBaryogenesisChiralityWall.lean`` and ``SphaleronEquilibrium.lean``.
"""

from __future__ import annotations

import numpy as np
import pytest

from src.core.constants import EW_PARAMS, EWBG_PARAMS
from src.core.formulas import (
    ewbg_viable,
    sphaleron_suppression,
    z16_anomaly_nonzero,
)
from src.ew_baryogenesis.bridge_check import SMEWBGVerdict
from src.ew_baryogenesis import (
    sm_ewbg_verdict,
    sm_no_nu_R_z16_anomaly,
    sm_with_3nu_R_z16_anomaly,
    sphaleron_baryon_fraction,
    sphaleron_decoupling_threshold,
    sphalerons_decoupled,
    wall_cracked,
    wall_intact,
)


# ════════════════════════════════════════════════════════════════════
# §1: Sphaleron suppression
# ════════════════════════════════════════════════════════════════════


class TestSphaleronSuppression:
    def test_positive(self):
        """Lean: sphaleronSuppression_pos."""
        assert sphaleron_suppression(100.0, 100.0) > 0
        assert sphaleron_suppression(0.0, 100.0) == pytest.approx(1.0)
        assert sphaleron_suppression(1000.0, 100.0) > 0  # exp(-10) ≈ 4.5e-5

    def test_le_one_in_broken_phase(self):
        """Lean: sphaleronSuppression_le_one (v/T ≥ 0)."""
        for v, T in [(50.0, 100.0), (100.0, 100.0), (200.0, 100.0)]:
            assert sphaleron_suppression(v, T) <= 1.0

    def test_decreases_with_v(self):
        """Larger v at fixed T → stronger suppression."""
        assert sphaleron_suppression(200.0, 100.0) < sphaleron_suppression(100.0, 100.0)

    def test_decoupling_threshold_one(self):
        """Cohen-Kaplan-Nelson: threshold = 1.0."""
        assert sphaleron_decoupling_threshold() == pytest.approx(1.0)

    def test_decoupling_predicate(self):
        """Lean: SphaleronsDecoupled."""
        # v=200, T=100 → v/T = 2 > 1, decoupled
        assert sphalerons_decoupled(200.0, 100.0)
        # v=50, T=100 → v/T = 0.5 < 1, not decoupled
        assert not sphalerons_decoupled(50.0, 100.0)

    def test_decoupling_at_threshold(self):
        """At v/T = 1, sphalerons are *not* strictly decoupled (strict >)."""
        assert not sphalerons_decoupled(100.0, 100.0)


# ════════════════════════════════════════════════════════════════════
# §2: The Z₁₆ class
# ════════════════════════════════════════════════════════════════════


class TestChiralityWall:
    def test_sm_no_nu_R_wall_intact(self):
        """Lean: sm_no_nu_R_wall_intact (45 ≡ 13 mod 16, ≠ 0)."""
        a = sm_no_nu_R_z16_anomaly()
        assert a == 13
        assert wall_intact(a)
        assert not wall_cracked(a)
        assert z16_anomaly_nonzero(a)

    def test_sm_with_3nu_R_wall_cracks(self):
        """Lean: sm_with_3nu_R_wall_cracks (48 ≡ 0 mod 16)."""
        a = sm_with_3nu_R_z16_anomaly()
        assert a == 0
        assert wall_cracked(a)
        assert not wall_intact(a)
        assert not z16_anomaly_nonzero(a)

    def test_canonical_representative_45_eq_13(self):
        """45 mod 16 = 13 ≡ -3 (sm_no_nu_R_anomaly_eq_neg_three bridge)."""
        assert 45 % 16 == 13
        assert z16_anomaly_nonzero(45) == z16_anomaly_nonzero(13)

    def test_chirality_wall_decidable(self):
        """Wall is intact OR cracked, never both (wall_intact_or_cracked)."""
        for a in range(16):
            intact = wall_intact(a)
            cracked = wall_cracked(a)
            assert intact != cracked  # exactly one


# ════════════════════════════════════════════════════════════════════
# §3: Both conditions together
# ════════════════════════════════════════════════════════════════════


SM_BENCH = dict(E=0.029, mu_sq=7744.0, lam=0.13, c_T=0.4)


class TestEWBGViability:
    def test_needs_both(self):
        """Lean: ewbg_forbidden_iff_wall_intact_or_not_viable."""
        strong = {**SM_BENCH, 'E': 0.3}
        for n in (0, 48):
            assert ewbg_viable(n, **strong)
        for n in (13, 45):
            assert not ewbg_viable(n, **strong)

    def test_no_cubic_term(self):
        """Lean: ewbg_forbidden_if_transition_crossover."""
        for n in (0, 13, 45, 48):
            assert not ewbg_viable(n, **{**SM_BENCH, 'E': 0.0})

    def test_benchmark_too_weak(self):
        """Lean: sm_benchmark_not_viable."""
        for n in (0, 48):
            assert not ewbg_viable(n, **SM_BENCH)


# ════════════════════════════════════════════════════════════════════
# §4: The lattice endpoint
# ════════════════════════════════════════════════════════════════════


class TestKLRSOvershoot:
    def test_sm_m_h_exceeds_klrs_threshold(self):
        """Lean: sm_klrs_overshoot_ratio_gt_threshold.
        SM m_H = 125.20 GeV, KLRS threshold = 72.4 GeV.
        Ratio > 1.5.
        """
        m_h = EW_PARAMS['M_H_GEV']
        m_h_klrs = EWBG_PARAMS['KLRS_M_H_CROSSOVER_THRESHOLD_GEV']
        assert m_h > m_h_klrs
        assert m_h / m_h_klrs > 1.5

    def test_overshoot_ratio_exact(self):
        """The overshoot ratio = 125.20/72.4 ≈ 1.729."""
        ratio = EWBG_PARAMS['M_H_OVERSHOOT_RATIO']
        assert ratio == pytest.approx(125.20 / 72.4)
        assert ratio > 1.7

    def test_klrs_uncertainty_below_overshoot(self):
        """The KLRS uncertainty (1.7 GeV) is much smaller than the
        overshoot (125.20 - 72.4 = 52.8 GeV)."""
        sigma = EWBG_PARAMS['KLRS_M_H_CROSSOVER_UNCERTAINTY_GEV']
        overshoot = EW_PARAMS['M_H_GEV'] - EWBG_PARAMS['KLRS_M_H_CROSSOVER_THRESHOLD_GEV']
        assert overshoot > 30 * sigma  # SM is many sigma above threshold


# ════════════════════════════════════════════════════════════════════
# §5: The Standard Model
# ════════════════════════════════════════════════════════════════════


class TestSMEWBGVerdict:
    def test_transition_is_the_reason(self):
        """Lean: sm_ewbg_forbidden_of_lattice_endpoint."""
        v = sm_ewbg_verdict()
        assert v.lattice_crossover
        assert v.leading_order_strength == pytest.approx(0.148, abs=0.001)
        assert v.leading_order_strength < v.threshold
        assert not v.baryogenesis_possible

    def test_anomaly_is_recorded_separately(self):
        v = sm_ewbg_verdict()
        assert not v.z16_cancels_without_nu_R
        assert v.z16_cancels_with_3nu_R

    def test_anomaly_does_not_enter_the_verdict(self):
        """A model without the crossover and with a strong transition passes,
        whatever its Z₁₆ class is."""
        for cancels in (False, True):
            v = SMEWBGVerdict(cancels, cancels, False, 1.2, 1.0, 0.5)
            assert v.baryogenesis_possible

    def test_constants(self):
        assert EWBG_PARAMS['SM_Z16_ANOMALY_NO_NU_R'] == 45 % 16
        assert EWBG_PARAMS['SM_Z16_ANOMALY_WITH_3NU_R'] == 48 % 16
        assert EWBG_PARAMS['SM_M_H_GEV'] == EW_PARAMS['M_H_GEV']


# ════════════════════════════════════════════════════════════════════
# §6: Baryons from B-L
# ════════════════════════════════════════════════════════════════════


def _solve_equilibrium(N, m, x):
    """Solve the equilibrium conditions numerically for B-L = 1.

    The unknowns are the potentials of q, u, d, l, e, h and w.
    """
    y = 3.0 * x ** 2
    A = np.array([
        [1, -1, 0, 0, 0, 1, 0],
        [1, 0, -1, 0, 0, -1, 0],
        [0, 0, 0, 1, -1, -1, 0],
        [3, 0, 0, 1, 0, 0, 0],
        [N, 2 * N, -N, -N, -N, 2 * m + y, -y / 2],
        [0, 0, 0, 0, 0, -y, (2 * N + m + 4) + y / 2],
        [2 * N, N, N, -2 * N, -N, 0, 0],
    ], dtype=float)
    q, u, d, *_ = np.linalg.solve(A, [0, 0, 0, 0, 0, 0, 1.0])
    return N * (2 * q + u + d)


class TestSphaleronConversion:
    def test_symmetric_phase(self):
        """Lean: baryon_eq_sm, fraction_zero."""
        assert sphaleron_baryon_fraction() == pytest.approx(28 / 79)
        assert sphaleron_baryon_fraction(3, 2) == pytest.approx(32 / 92)

    @pytest.mark.parametrize("x", [0.0, 0.3, 1.0, 4.0])
    @pytest.mark.parametrize("N,m", [(3, 1), (3, 2), (4, 1)])
    def test_solves_the_equilibrium_conditions(self, N, m, x):
        """Lean: baryon_eq_at."""
        assert sphaleron_baryon_fraction(N, m, x) == pytest.approx(
            _solve_equilibrium(N, m, x))

    @pytest.mark.parametrize("x", [0.0, 0.3, 1.0, 4.0])
    @pytest.mark.parametrize("n", [1, 3, 4])
    def test_matches_the_published_formula(self, n, x):
        """chi(x) of Burnier, Laine and Shaposhnikov, hep-ph/0511246."""
        chi = (4 * (5 + 12 * n + 4 * n ** 2 + (9 + 6 * n) * x ** 2)
               / (65 + 136 * n + 44 * n ** 2 + (117 + 72 * n) * x ** 2))
        assert sphaleron_baryon_fraction(n, 1, x) == pytest.approx(chi)

    def test_range(self):
        """Lean: fraction_sm_mem."""
        values = [sphaleron_baryon_fraction(x=x) for x in np.linspace(0, 100, 400)]
        assert all(12 / 37 < f <= 28 / 79 for f in values)
        assert values[-1] == pytest.approx(12 / 37, abs=1e-4)
