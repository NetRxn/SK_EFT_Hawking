"""Phase 5z Wave 3 tests: EW phase transition on the scalar rung.

Tests for the finite-T effective potential, transition-order classifier,
and EW baryogenesis viability marker.
"""

from __future__ import annotations

import math

import numpy as np
import pytest
from scipy.integrate import quad

from src.core.formulas import (
    ew_finite_t_potential,
    ew_thermal_mass_sq,
    ew_critical_temperature,
    ew_gauge_cubic,
    ew_latent_heat,
    ew_transition_strength,
    ew_transition_temperature,
)
from src.ew_phase_transition import (
    finite_t_potential,
    thermal_mass_sq,
    critical_temperature,
    latent_heat,
    transition_strength,
    transition_temperature,
    is_first_order_ew,
    is_continuous_ew,
    transition_order_grid,
    is_baryogenesis_viable,
    sphaleron_decoupling_threshold,
)


# Lean: smBenchmarkParams. mu^2 = (88 GeV)^2, lam = 0.13, c_T = 0.4, E = 0.029
SM_BENCHMARK = {
    "mu_sq": 88.0 ** 2,    # 7744 GeV^2
    "lam": 0.13,
    "c_T": 0.4,
    "E": 0.029,
}


class TestFiniteTPotential:
    """The high-T expansion V_T(phi, T)."""

    def test_potential_at_origin_is_zero(self):
        for T in [0.0, 50.0, 100.0, 150.0]:
            v = ew_finite_t_potential(0.0, T, **SM_BENCHMARK)
            assert v == pytest.approx(0.0, abs=1e-12)

    def test_zero_T_recovers_mexican_hat(self):
        # At T = 0: V = -(1/2) mu^2 phi^2 + (1/4) lam phi^4
        phi = 100.0
        v = ew_finite_t_potential(phi, 0.0, **SM_BENCHMARK)
        expected = -0.5 * SM_BENCHMARK["mu_sq"] * phi ** 2 + \
                    0.25 * SM_BENCHMARK["lam"] * phi ** 4
        assert v == pytest.approx(expected, rel=1e-12)

    def test_potential_finite_at_phi_T(self):
        v = ew_finite_t_potential(150.0, 200.0, **SM_BENCHMARK)
        assert math.isfinite(v)

    def test_thermal_mass_sq_zero_at_T_c(self):
        T_c = ew_critical_temperature(SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        m_sq = ew_thermal_mass_sq(T_c, SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        assert m_sq == pytest.approx(0.0, abs=1e-9)

    def test_thermal_mass_sq_negative_below_T_c(self):
        T_c = ew_critical_temperature(SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        m_sq = ew_thermal_mass_sq(0.5 * T_c, SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        assert m_sq < 0

    def test_thermal_mass_sq_positive_above_T_c(self):
        T_c = ew_critical_temperature(SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        m_sq = ew_thermal_mass_sq(2.0 * T_c, SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        assert m_sq > 0


class TestCriticalTemperature:
    """Critical temperature `T_c = sqrt(mu^2 / c_T)`."""

    def test_positive(self):
        T_c = ew_critical_temperature(SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        assert T_c > 0

    def test_value_at_sm_benchmark(self):
        T_c = ew_critical_temperature(SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        # T_c = 88 / sqrt(0.4) ≈ 139.13 GeV (consistent with SM EWPT lit)
        assert T_c == pytest.approx(139.13, abs=0.5)

    def test_rejects_nonpositive(self):
        with pytest.raises(ValueError):
            ew_critical_temperature(0.0, 0.4)
        with pytest.raises(ValueError):
            ew_critical_temperature(7744.0, -0.1)

    def test_scales_with_sqrt_mu(self):
        # T_c ~ sqrt(mu^2) → if mu_sq doubles, T_c grows by sqrt(2)
        T_c1 = ew_critical_temperature(7744.0, 0.4)
        T_c2 = ew_critical_temperature(2 * 7744.0, 0.4)
        assert T_c2 / T_c1 == pytest.approx(math.sqrt(2.0), rel=1e-12)


def _numeric_transition(p):
    """Transition found from the potential alone, without the formulas."""
    def depth(T):
        phi = np.linspace(1e-3, 3.0, 60001) * T
        V = (0.5 * (p["c_T"] * T ** 2 - p["mu_sq"]) * phi ** 2
             - p["E"] * T * phi ** 3 / 3.0 + 0.25 * p["lam"] * phi ** 4)
        k = int(np.argmin(V))
        return V[k], phi[k]
    lo = ew_critical_temperature(p["mu_sq"], p["c_T"])
    hi = 2.0 * lo
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        lo, hi = (mid, hi) if depth(mid)[0] < 0 else (lo, mid)
    return lo, depth(lo)[1]


STRONG = {**SM_BENCHMARK, "E": 0.3}


class TestTransition:
    """Strength and temperature against the potential itself."""

    @pytest.mark.parametrize("p", [SM_BENCHMARK, STRONG])
    def test_matches_potential(self, p):
        T, phi = _numeric_transition(p)
        assert ew_transition_temperature(**p) == pytest.approx(T, rel=1e-5)
        assert ew_transition_strength(p["E"], p["lam"]) == pytest.approx(phi / T, rel=1e-3)

    def test_no_cubic_term(self):
        p = {**SM_BENCHMARK, "E": 0.0}
        assert ew_transition_strength(0.0, p["lam"]) == 0.0
        assert ew_transition_temperature(**p) == pytest.approx(
            ew_critical_temperature(p["mu_sq"], p["c_T"]))

    def test_rejects_large_cubic(self):
        with pytest.raises(ValueError):
            ew_transition_temperature(5.0, 7744.0, 0.13, 0.4)

    def test_gauge_cubic(self):
        # Lean: smCubicCoefficient_near
        E = ew_gauge_cubic(80.4, 91.2, 246.0)
        assert abs(E - SM_BENCHMARK["E"]) < 3e-4

    def test_gauge_cubic_from_thermal_integral(self):
        """The cubic term is the `y^3` term of the one-loop boson integral, with `y = m/T`.

        One boson adds `T^4/(2 pi^2) J(y)` to the potential. The other terms of `J` up to
        `y^4` are subtracted here. W and Z have 6 and 3 states, and `E` is defined by
        `-(1/3) E T phi^3`.
        """
        y = 0.05
        integral, _ = quad(lambda x: x ** 2 * np.log(-np.expm1(-np.hypot(x, y))), 0, 60,
                           points=[y, 1.0], epsabs=1e-13, epsrel=1e-13, limit=400)
        log_a = 2 * np.log(4 * np.pi) - 2 * np.euler_gamma + 1.5
        other = (-np.pi ** 4 / 45 + np.pi ** 2 / 12 * y ** 2
                 - y ** 4 / 32 * (2 * np.log(y) - log_a))
        per_state = -(integral - other) / y ** 3 / (2 * np.pi ** 2)
        m_W, m_Z, v = 80.4, 91.2, 246.0
        expected = 3 * per_state * (6 * m_W ** 3 + 3 * m_Z ** 3) / v ** 3
        assert ew_gauge_cubic(m_W, m_Z, v) == pytest.approx(expected, rel=1e-4)

    def test_standard_model_strength(self):
        # Lean: strength_sm_lt, higgs_mass_lt_of_strong
        E = ew_gauge_cubic(80.4, 91.2, 246.0)
        assert ew_transition_strength(E, 125.2 ** 2 / (2 * 246.0 ** 2)) < 0.15
        assert ew_transition_strength(E, 49.0 ** 2 / (2 * 246.0 ** 2)) < 1.0
        assert ew_transition_strength(E, 48.0 ** 2 / (2 * 246.0 ** 2)) > 1.0


class TestLatentHeat:
    """Latent heat `T d(Delta V)/dT` at the transition."""

    @pytest.mark.parametrize("p", [SM_BENCHMARK, STRONG])
    def test_matches_potential(self, p):
        # Lean: latentHeat_eq
        T = ew_transition_temperature(**p)
        phi = ew_transition_strength(p["E"], p["lam"]) * T
        h = 1e-4 * T
        slope = (ew_finite_t_potential(phi, T + h, **p)
                 - ew_finite_t_potential(phi, T - h, **p)) / (2 * h)
        assert ew_latent_heat(**p) == pytest.approx(T * slope, rel=1e-5)

    @pytest.mark.parametrize("k", [2.0, 1000.0])
    def test_is_an_energy_density(self, k):
        # In units k times smaller every energy grows by k.
        p = SM_BENCHMARK
        scaled = {**p, "mu_sq": k ** 2 * p["mu_sq"]}
        assert ew_latent_heat(**scaled) == pytest.approx(
            k ** 4 * ew_latent_heat(**p), rel=1e-12)

    def test_zero_without_cubic_term(self):
        assert ew_latent_heat(0.0, 7744.0, 0.13, 0.4) == 0.0

    def test_rejects_nonpositive(self):
        with pytest.raises(ValueError):
            ew_latent_heat(0.01, 0.0, 0.13, 0.4)


class TestTransitionOrderClassifier:
    """First-order and continuous transitions."""

    def test_first_order_at_positive_E(self):
        assert is_first_order_ew(0.01) is True
        assert is_first_order_ew(0.5) is True
        assert is_first_order_ew(1e-10) is True

    def test_continuous_at_zero_E(self):
        assert is_continuous_ew(0.0) is True

    def test_disjoint(self):
        for E in [0.01, 0.1, 1.0]:
            assert not (is_first_order_ew(E) and is_continuous_ew(E))

    def test_grid_classifier(self):
        E_range = np.array([0.0, 0.005, 0.01, 0.05, 0.1])
        result = transition_order_grid(E_range)
        # Only E > 0 are first-order
        assert result.tolist() == [False, True, True, True, True]

    def test_grid_with_threshold(self):
        E_range = np.array([0.001, 0.01, 0.1])
        result = transition_order_grid(E_range, threshold=0.05)
        # Only E > 0.05 returns True
        assert result.tolist() == [False, False, True]


class TestBaryogenesisViability:
    """Baryogenesis viability marker (sphaleron decoupling)."""

    def test_threshold_value(self):
        assert sphaleron_decoupling_threshold() == 1.0

    def test_crossover_excludes_baryogenesis(self):
        # E = 0 → not viable
        assert is_baryogenesis_viable(0.0, **{k: v for k, v in SM_BENCHMARK.items()
                                              if k != "E"}) is False

    def test_negative_E_excluded(self):
        # Defensively reject negative E (not physical at LO)
        assert is_baryogenesis_viable(-0.01, **{k: v for k, v in SM_BENCHMARK.items()
                                                if k != "E"}) is False

    def test_sm_benchmark_too_weak(self):
        # Lean: sm_benchmark_not_viable
        assert is_baryogenesis_viable(**SM_BENCHMARK) is False

    def test_boundary(self):
        # v/T = 2E/(3 lam) exceeds 1 for E > 3 lam / 2
        edge = 1.5 * SM_BENCHMARK["lam"]
        assert is_baryogenesis_viable(**{**SM_BENCHMARK, "E": 1.01 * edge}) is True
        assert is_baryogenesis_viable(**{**SM_BENCHMARK, "E": 0.99 * edge}) is False

    @pytest.mark.parametrize("E", [0.029, 0.19, 0.2, 0.4])
    @pytest.mark.parametrize("k", [1e-3, 1.0, 1e3])
    def test_does_not_depend_on_the_unit_of_energy(self, E, k):
        p = {**SM_BENCHMARK, "E": E}
        assert is_baryogenesis_viable(**{**p, "mu_sq": k ** 2 * p["mu_sq"]}) \
            == is_baryogenesis_viable(**p)

    def test_fails_without_a_transition(self):
        # For 2E^2 >= 9 lam c_T the broken phase is stable at every temperature
        # (Lean: not_isMinOn_zero), although 2E/(3 lam) is above 1.
        edge = math.sqrt(4.5 * SM_BENCHMARK["lam"] * SM_BENCHMARK["c_T"])
        below = {**SM_BENCHMARK, "E": 0.99 * edge}
        above = {**SM_BENCHMARK, "E": 1.01 * edge}
        assert is_baryogenesis_viable(**below) is True
        assert ew_transition_temperature(**below) > 0
        assert is_baryogenesis_viable(**above) is False
        with pytest.raises(ValueError):
            ew_transition_temperature(**above)

    def test_threshold_override(self):
        assert is_baryogenesis_viable(**SM_BENCHMARK, threshold=0.1) is True


class TestLeanCrossReferences:
    """Cross-validate Lean theorems against numerics."""

    def test_lean_thm_critical_temperature_pos(self):
        # Lean: criticalTemperature_pos
        T_c = ew_critical_temperature(SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        assert T_c > 0

    def test_lean_thm_thermalMassSq_at_T_c(self):
        # Lean: thermalMassSq_at_T_c
        T_c = ew_critical_temperature(SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        m_sq = ew_thermal_mass_sq(T_c, SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        assert abs(m_sq) < 1e-9

    def test_lean_thm_thermalMassSq_neg_below_T_c(self):
        # Lean: thermalMassSq_neg_below_T_c
        T_c = ew_critical_temperature(SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        for ratio in [0.1, 0.5, 0.99]:
            m_sq = ew_thermal_mass_sq(ratio * T_c, SM_BENCHMARK["mu_sq"],
                                       SM_BENCHMARK["c_T"])
            assert m_sq < 0

    def test_lean_thm_first_order_and_crossover_disjoint(self):
        # Lean: first_order_and_crossover_disjoint
        for E in [0.0, 1e-10, 0.001, 1.0]:
            assert not (is_first_order_ew(E) and is_continuous_ew(E))

    def test_lean_thm_crossover_has_zero_latent_heat(self):
        # Lean: crossover_has_zero_latent_heat
        L = ew_latent_heat(0.0, SM_BENCHMARK["mu_sq"], SM_BENCHMARK["lam"],
                           SM_BENCHMARK["c_T"])
        assert L == 0.0

    def test_lean_thm_first_order_has_positive_latent_heat(self):
        # Lean: first_order_has_positive_latent_heat (needs 2 E^2 < 9 lam c_T)
        for E in [0.001, 0.01, 0.1, 0.4]:
            L = ew_latent_heat(E, SM_BENCHMARK["mu_sq"], SM_BENCHMARK["lam"],
                               SM_BENCHMARK["c_T"])
            assert L > 0

    def test_lean_thm_crossover_excludes_baryogenesis(self):
        # Lean: crossover_excludes_baryogenesis
        # E = 0 + any threshold → not viable
        assert is_baryogenesis_viable(0.0, **{k: v for k, v in SM_BENCHMARK.items()
                                              if k != "E"}, threshold=0.01) is False
        assert is_baryogenesis_viable(0.0, **{k: v for k, v in SM_BENCHMARK.items()
                                              if k != "E"}, threshold=10.0) is False


class TestModuleWrappers:
    """Sanity checks for the src/ew_phase_transition/ wrappers."""

    def test_potential_wrapper_matches_canonical(self):
        v_canonical = ew_finite_t_potential(100.0, 100.0, **SM_BENCHMARK)
        v_wrapper = finite_t_potential(100.0, 100.0, **SM_BENCHMARK)
        assert v_canonical == pytest.approx(v_wrapper, rel=1e-12)

    def test_thermal_mass_wrapper_matches_canonical(self):
        m_canonical = ew_thermal_mass_sq(100.0, SM_BENCHMARK["mu_sq"],
                                          SM_BENCHMARK["c_T"])
        m_wrapper = thermal_mass_sq(100.0, SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        assert m_canonical == m_wrapper

    def test_critical_temp_wrapper_matches_canonical(self):
        T_canonical = ew_critical_temperature(SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        T_wrapper = critical_temperature(SM_BENCHMARK["mu_sq"], SM_BENCHMARK["c_T"])
        assert T_canonical == T_wrapper

    def test_latent_heat_wrapper_matches_canonical(self):
        L_canonical = ew_latent_heat(SM_BENCHMARK["E"], SM_BENCHMARK["mu_sq"],
                                      SM_BENCHMARK["lam"], SM_BENCHMARK["c_T"])
        L_wrapper = latent_heat(SM_BENCHMARK["E"], SM_BENCHMARK["mu_sq"],
                                 SM_BENCHMARK["lam"], SM_BENCHMARK["c_T"])
        assert L_canonical == L_wrapper

    def test_transition_wrappers_match_canonical(self):
        p = SM_BENCHMARK
        assert transition_strength(p["E"], p["lam"]) == ew_transition_strength(p["E"], p["lam"])
        assert transition_temperature(**p) == ew_transition_temperature(**p)
