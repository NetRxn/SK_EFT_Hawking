"""Published phonon damping rates against independent forms of the same results."""
import numpy as np
import pytest

from src.core.constants import HBAR, K_B
from src.core.formulas import beliaev_rate, landau_damping_function, landau_rate

M = 1.44e-25
A = 5.2e-9
N = 1.0e20


def _sound(n, a, m):
    return HBAR / m * np.sqrt(4 * np.pi * a * n)


class TestLandauDampingFunction:
    def test_high_temperature_limit(self):
        assert landau_damping_function(200.0) == pytest.approx(
            0.75 * np.pi**1.5 * 200, rel=0.02)

    def test_low_temperature_limit(self):
        tau = 0.01
        assert landau_damping_function(tau) == pytest.approx(
            0.6 * np.pi**4.5 * tau**4, rel=0.01, abs=0)

    def test_linear_law_is_about_twice_too_large_at_tau_one(self):
        """The statement of the source below its Eq. (20)."""
        ratio = 0.75 * np.pi**1.5 / landau_damping_function(1.0)
        assert 1.7 < ratio < 2.3

    def test_increasing(self):
        values = [landau_damping_function(t) for t in (0.05, 0.2, 1, 5, 20)]
        assert values == sorted(values)


class TestRates:
    def test_landau_matches_the_linear_law(self):
        """Γ/ω = (3π/8) k_B T a / (ħc), Giorgini Eq. (51)."""
        c = _sound(N, A, M)
        T = 300 * M * c**2 / K_B
        k = 1e4
        assert landau_rate(N, A, M, T, k) / (c * k) == pytest.approx(
            3 * np.pi / 8 * K_B * T * A / (HBAR * c), rel=0.02)

    def test_landau_is_linear_in_k(self):
        assert landau_rate(N, A, M, 1e-7, 2e4) == pytest.approx(
            2 * landau_rate(N, A, M, 1e-7, 1e4), rel=1e-12, abs=0)

    def test_beliaev_in_terms_of_the_gas_parameter(self):
        """Γ/ω = (3/640π)(4π)^{3/2} √(na³) (kξ)⁴ with ξ = ħ/mc."""
        c = _sound(N, A, M)
        k = 0.05 * M * c / HBAR
        expected = 3 / (640 * np.pi) * (4 * np.pi)**1.5 * np.sqrt(N * A**3) * 0.05**4
        assert beliaev_rate(N, M, k) / (c * k) == pytest.approx(expected, rel=1e-9, abs=0)

    def test_beliaev_goes_with_the_fifth_power(self):
        assert beliaev_rate(N, M, 2e4) == pytest.approx(
            32 * beliaev_rate(N, M, 1e4), rel=1e-12, abs=0)
