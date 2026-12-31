"""Direct regression coverage for src/second_order/coefficients.py.

The ordinary verification selector maps source modules to same-stem test files.
These cases measure the legacy coefficient formula itself; public spectrum
consumers remain exercised in tests/test_second_order.py.
"""

import numpy as np
import pytest
from src.second_order.coefficients import (
    FirstOrderCoeffs,
    SecondOrderCoeffs,
    FullCoeffs,
    hawking_correction_second_order,
)
from src.core.formulas import second_order_correction


class TestLegacySecondOrderCoefficients:
    """Conditional algebra of the legacy correction, not a physical KMS claim."""

    @staticmethod
    def coeffs(g21, g22):
        return FullCoeffs(FirstOrderCoeffs(0.0, 0.0), SecondOrderCoeffs(g21, g22))

    def test_strict_model_sound_shell_cancellation_and_legacy_gradient(self):
        omega = np.array([-2.7, -0.5, 0.0, 0.5, 1.3, 3.2])
        coeffs = self.coeffs(0.001, -0.001)
        for gradient in (0.0, 0.7, 2.0):
            result = hawking_correction_second_order(omega, coeffs, 1.7, 0.37, gradient)
            np.testing.assert_array_equal(result, np.zeros_like(omega))

    @pytest.mark.parametrize("length,time", [(1000.0, 1.0), (1e6, 0.001), (0.01, 60.0)])
    @pytest.mark.parametrize("explicit_k", [False, True])
    def test_independent_channels_unit_covariance(self, length, time, explicit_k):
        # Length and time numeric-coordinate changes, independent signed coefficients.
        omega, cs, kappa, gradient = 2.3, 0.6, 1.7, 0.4
        k = 3.0 if explicit_k else omega / cs
        g21, g22 = 0.002, -0.0007
        expected = (g21 * k**3 + g22 * omega**2 * k / cs**2) / kappa
        coeffs = self.coeffs(g21 * length**3 / time, g22 * length**3 / time)
        kwargs = {"k": k / length} if explicit_k else {}
        actual = hawking_correction_second_order(
            omega / time, coeffs, kappa / time, cs * length / time,
            gradient / time, **kwargs,
        )
        assert actual == pytest.approx(expected, rel=2e-14)

    def test_off_shell_branch_sign_and_bogoliubov_identity(self):
        cs, kappa, xi, gamma = 0.61, 1.9, 0.23, 0.002
        # Independent exact identity on the uniform/comoving dispersion branch:
        # ω²/c_s² = k² + ξ² k⁴ -> δ₂ = -γ ξ² k⁵/κ in the strict model.
        k = np.array([-1.7, -0.8, 0.0, 0.8, 1.7])
        omega = cs * k * np.sqrt(1 + xi**2 * k**2)
        coeffs = self.coeffs(gamma, -gamma)
        result = hawking_correction_second_order(omega, coeffs, kappa, cs, k=k)
        expected = -gamma * xi**2 * k**5 / kappa
        np.testing.assert_allclose(result, expected, rtol=2e-14, atol=1e-18)
        np.testing.assert_array_equal(result, -result[::-1])
        # Prevent a repair that always forces k=ω/c_s or drops either term.
        assert np.any(result != 0)
        unrestricted = self.coeffs(0.002, 0.0004)
        np.testing.assert_allclose(
            hawking_correction_second_order(omega, unrestricted, kappa, cs, k=k),
            second_order_correction(k, omega, cs, 0.002, 0.0004, kappa),
        )

    def test_canonical_scaled_products_avoid_eager_power_overflow(self):
        # Keep the representable mixed-channel result available when (ω/c_s)²
        # by itself overflows. The coefficient-weighted product is finite.
        actual = second_order_correction(1e-10, 1e154, 0.1, 0.0, 1e-308, 1.0)
        assert actual == pytest.approx(1e-8, rel=2e-14, abs=0.0)
        # Weighted multiplication also avoids overflowing an int64 k² before
        # applying a floating-point transport coefficient.
        k = np.array([2**32, -(2**32)], dtype=np.int64)
        np.testing.assert_array_equal(
            second_order_correction(k, 0.0, 1.0, 1.0, 0.0, 1.0),
            k.astype(float)**3,
        )
