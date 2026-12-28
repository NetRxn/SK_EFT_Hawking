"""Acoustic metric, horizon and surface gravity of a Dirac fluid."""

import numpy as np
import pytest

from src.core.formulas import (
    dirac_fluid_horizon_velocity,
    dirac_fluid_metric,
    dirac_fluid_sound_speed,
    dirac_fluid_surface_gravity,
)

V_F = 1.0e6
C_S = V_F / np.sqrt(2)


def ray(v, sign):
    """Velocity of a sound ray from the null condition of the metric."""
    g = dirac_fluid_metric(v, V_F)
    a, b, c = g[1, 1], 2 * g[0, 1], g[0, 0]
    return V_F * (-b + sign * np.sqrt(b**2 - 4 * a * c)) / (2 * a)


def test_the_horizon_lies_at_the_speed_of_sound():
    assert dirac_fluid_sound_speed(V_F) == pytest.approx(C_S)
    assert dirac_fluid_horizon_velocity(V_F) == pytest.approx(C_S)
    assert dirac_fluid_metric(C_S, V_F)[0, 0] == pytest.approx(0, abs=1e-12)
    assert dirac_fluid_metric(0.9 * C_S, V_F)[0, 0] < 0 < dirac_fluid_metric(1.1 * C_S, V_F)[0, 0]


@pytest.mark.parametrize("fraction", [0.0, 0.3, 0.9, 1.0, 1.2])
def test_the_metric_is_symmetric_with_determinant_minus_c_squared(fraction):
    g = dirac_fluid_metric(fraction * C_S, V_F)
    assert np.array_equal(g, g.T)
    assert np.linalg.det(g) == pytest.approx(-0.5)
    assert np.sum(np.linalg.eigvalsh(g) < 0) == 1
    assert np.array_equal(g[2], [0, 0, 1])


@pytest.mark.parametrize("fraction", [0.0, 0.3, 0.9, 1.2])
def test_sound_rays_add_velocities_relativistically(fraction):
    v = fraction * C_S
    assert ray(v, 1) == pytest.approx((v + C_S) / (1 + v * C_S / V_F**2))
    assert ray(v, -1) == pytest.approx((v - C_S) / (1 - v * C_S / V_F**2))


def test_the_surface_gravity_is_the_gradient_of_the_slow_ray():
    gradient, step = 2.0e12, 1e-12
    numeric = (ray(C_S + gradient * step, -1) - ray(C_S - gradient * step, -1)) / (2 * step)
    assert dirac_fluid_surface_gravity(gradient) == pytest.approx(numeric, rel=1e-6)
    assert dirac_fluid_surface_gravity(-gradient) == 2 * gradient
