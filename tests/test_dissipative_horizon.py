"""The Hawking temperature of a damped field, against the published curves and the first-order formula."""
import numpy as np
import pytest
import sympy

from src.core.formulas import dissipative_temperature_shift, moving_gas_temperature_shift
from src.core.transonic_background import heidelberg_K39, solve_transonic_background, steinhauer_Rb87, trento_spin_sonic
from src.wkb.dissipative_horizon import (
    condensate_expansion,
    condensate_profile,
    local_friction_temperature,
    low_frequency_temperature,
    tanh_profile,
)


def slope(profile, t_env=0.0):
    """Derivative with respect to gamma at gamma = 0, from two values."""
    a, b = (
        (low_frequency_temperature(profile, g, t_env, points=2**13) - 1) / g for g in (1e-3, 2e-3)
    )
    return 2 * a - b


def occupation_change(temperature, omega=0.011):
    """(n - n_H)/n_H at omega/kappa, the quantity plotted, from n + 1/2 = T/(T_H) (n_H + 1/2)."""
    n_hawking = 1 / np.expm1(2 * np.pi * omega)
    return (temperature * (n_hawking + 0.5) - 0.5) / n_hawking - 1


def test_no_damping_gives_the_hawking_temperature():
    assert low_frequency_temperature(tanh_profile(0.5), 1e-5) == pytest.approx(1, abs=1e-4)


@pytest.mark.parametrize("height", [0.5, 0.8])
@pytest.mark.parametrize("t_env", [0.0, 1.0, 3.0])
def test_first_order_formula_for_a_step(height, t_env):
    expected = dissipative_temperature_shift(1, 1, 1, w3=-2 / height**2, t_env=t_env)
    assert slope(tanh_profile(height), t_env) == pytest.approx(expected, abs=0.02)


@pytest.mark.parametrize("w2, w3", [(0.857, -4.08), (-1.5, -3.125), (0.0, 0.0)])
def test_first_order_formula_for_other_profiles(w2, w3):
    def profile(x):
        return x + w2 * x**2 / 2 + w3 * x**3 / 6

    a, b = (
        (low_frequency_temperature(profile, g, half_width=9 * np.sqrt(g)) - 1) / g for g in (2.5e-4, 5e-4)
    )
    assert 2 * a - b == pytest.approx(dissipative_temperature_shift(1, 1, 1, w2=w2, w3=w3), abs=0.02)


@pytest.mark.parametrize("lambda_sq, published", [(0.1, -0.065), (0.2, -0.125), (0.3, -0.178), (0.4, -0.227)])
def test_cold_environment_matches_robertson_parentani_fig_6(lambda_sq, published):
    """D = 0.5 and gamma kappa = lambda^2 D^2. The published values are read from the plot."""
    value = low_frequency_temperature(tanh_profile(0.5), lambda_sq * 0.25, t_env=2 * np.pi * 0.01)
    assert occupation_change(value) == pytest.approx(published, abs=0.005)


@pytest.mark.parametrize("lambda_sq, published", [(0.1, 0.285), (0.2, 0.49), (0.3, 0.63), (0.4, 0.76)])
def test_warm_environment_matches_robertson_parentani_fig_9(lambda_sq, published):
    """The environment has T = pi kappa/2, which is pi^2 Hawking temperatures."""
    value = low_frequency_temperature(tanh_profile(0.5), lambda_sq * 0.25, t_env=np.pi**2)
    assert occupation_change(value) == pytest.approx(published, abs=0.015)


FLOWS = [(steinhauer_Rb87, -4.13), (heidelberg_K39, -4.66), (trento_spin_sonic, -2.83)]


@pytest.mark.parametrize("build", [f for f, _ in FLOWS])
def test_condensate_slope_is_the_surface_gravity_of_the_solver(build):
    params = build()
    mach = params.velocity_upstream / params.sound_speed_upstream
    kappa = condensate_expansion(mach)[0] * params.sound_speed_upstream / (30 * params.healing_length)
    assert solve_transonic_background(params).surface_gravity == pytest.approx(kappa, rel=2e-3)


@pytest.mark.parametrize("build", [f for f, _ in FLOWS])
def test_condensate_profile_has_the_stated_derivatives(build):
    params = build()
    mach = params.velocity_upstream / params.sound_speed_upstream
    _, w2, w3 = condensate_expansion(mach)
    y = np.linspace(-0.05, 0.05, 41)
    fit = np.polynomial.Polynomial.fit(y, condensate_profile(mach)(y), 6).convert().coef
    assert fit[0] == pytest.approx(0, abs=1e-6)
    assert fit[1] == pytest.approx(1, abs=1e-4)
    assert 2 * fit[2] == pytest.approx(w2, rel=1e-2)
    assert 6 * fit[3] == pytest.approx(w3, rel=2e-2)


@pytest.mark.parametrize("build, cold", FLOWS)
def test_condensate_flows_cool_with_a_cold_environment(build, cold):
    params = build()
    mach = params.velocity_upstream / params.sound_speed_upstream
    _, w2, w3 = condensate_expansion(mach)
    assert dissipative_temperature_shift(1, 1, 1, w2, w3) == pytest.approx(cold, abs=0.01)
    a, b = ((low_frequency_temperature(condensate_profile(mach), g) - 1) / g for g in (2.5e-4, 5e-4))
    assert 2 * a - b == pytest.approx(cold, abs=0.08)


def test_hot_environment_limit():
    """For a hot environment the temperature is T_env sqrt(gamma kappa / (pi c^2)), without the Hawking part."""
    value = low_frequency_temperature(tanh_profile(0.5), 1e-3, t_env=1e4)
    assert value == pytest.approx(1e4 * np.sqrt(1e-3 / np.pi), rel=0.02)


def test_sign_changes_at_the_stated_environment_temperature():
    height = 0.5
    t = 2 / height * np.sqrt(1 - height**2 / 8)
    w3 = -2 / height**2
    assert dissipative_temperature_shift(1, 1, 1, w3=w3, t_env=t) == pytest.approx(0, abs=1e-12)
    assert slope(tanh_profile(height), 0.9 * t) < 0 < slope(tanh_profile(height), 1.1 * t)


def test_shift_has_no_dimension():
    """Lengths scaled by 10 and times by 7 leave the shift unchanged."""
    a = dissipative_temperature_shift(2e-9, 5.0, 1e-3, w3=-8, t_env=2)
    b = dissipative_temperature_shift(2e-9 * 100 / 7, 5.0 / 7, 1e-3 * 10 / 7, w3=-8, t_env=2)
    assert a == pytest.approx(b, rel=1e-12)


def test_rejects_bad_input():
    with pytest.raises(ValueError):
        tanh_profile(1.2)
    with pytest.raises(ValueError):
        low_frequency_temperature(tanh_profile(0.5), -1)
    with pytest.raises(ValueError):
        low_frequency_temperature(tanh_profile(0.5), 0.01, t_env=-1)
    with pytest.raises(ValueError):
        low_frequency_temperature(tanh_profile(0.5), 0.1, half_width=0.1)


def test_an_array_of_gas_temperatures_gives_the_separate_results():
    profile, gas = condensate_profile(0.765), np.array([0.0, 2.0, 50.0])
    separate = [low_frequency_temperature(profile, 1e-3, float(t)) for t in gas]
    assert low_frequency_temperature(profile, 1e-3, gas) == pytest.approx(separate, rel=1e-12)


def test_hot_gas_limit():
    """T_eff approaches T_gas sqrt(Gamma_H/(pi kappa)) when the thermal term dominates."""
    gamma, gas = 1e-3, 3000.0
    result = low_frequency_temperature(condensate_profile(0.765), gamma, gas)
    assert result == pytest.approx(gas * np.sqrt(gamma / np.pi), rel=0.02)


def uneven_step(left, right):
    """``v + c`` between ``-left`` and ``right`` with slope 1 at 0, and its second and third derivative."""
    a = 1 / left + 1 / right
    w2 = 1 / left - 1 / right
    w3 = a**2 - 6 / (left * right)
    return (lambda x: np.expm1(np.clip(a * x, None, 600)) / (np.exp(np.clip(a * x, None, 600)) / right + 1 / left)), w2, w3


@pytest.mark.parametrize("left, right", [(0.8, 0.4), (0.3, 0.7)])
def test_uneven_step_has_the_stated_derivatives(left, right):
    profile, w2, w3 = uneven_step(left, right)
    y = np.linspace(-0.05, 0.05, 41)
    fit = np.polynomial.Polynomial.fit(y, profile(y), 7).convert().coef
    assert [fit[1], 2 * fit[2], 6 * fit[3]] == pytest.approx([1, w2, w3], rel=1e-3)


#: Noise that acts through d_x psi_a, through D_t psi_a, through both independently, and through a sum of both.
NOISE = [((1, 0),), ((0, 1),), ((1, 0), (0, 2)), ((1, -0.6),), ((0.8, 0.3), (-0.2, 1))]


@pytest.mark.parametrize("noise", NOISE[:3])
@pytest.mark.parametrize("left, right", [(0.5, 0.5), (0.8, 0.4), (0.3, 0.7)])
def test_shift_does_not_depend_on_the_form_of_the_friction(left, right, noise):
    """Local friction in both forms gives the constant of the factorized equation if the gas moves along."""
    profile, w2, w3 = uneven_step(left, right)
    g = 1e-5
    value = (local_friction_temperature(profile, g, noise=noise) - 1) / g
    assert value == pytest.approx(dissipative_temperature_shift(1, 1, 1, w2, w3), abs=5e-3)


@pytest.mark.parametrize("velocity", [-1.2, -0.5])
@pytest.mark.parametrize("left, right", [(0.5, 0.5), (0.8, 0.4), (0.3, 0.7)])
@pytest.mark.parametrize("t_gas, noise", [(2.0, NOISE[0]), *((0.0, n) for n in NOISE)])
def test_gas_with_its_own_velocity(velocity, left, right, t_gas, noise):
    profile, w2, w3 = uneven_step(left, right)
    g = 1e-5
    value = (local_friction_temperature(profile, g, t_gas, gas_velocity=velocity, noise=noise) - 1) / g
    assert value == pytest.approx(moving_gas_temperature_shift(1, 1, 1, velocity, w2, w3, t_gas), abs=5e-3)


@pytest.mark.parametrize("velocity, noise, gamma, expected", [
    (-1.0, NOISE[0], 0.05, 0.87682), (-1.0, NOISE[1], 0.05, 0.87752), (-0.7, NOISE[0], 0.005, 0.99071),
    (None, NOISE[0], 0.05, 0.88104)])
def test_agrees_with_the_wave_equation_at_finite_frequency(velocity, noise, gamma, expected):
    """The expected values come from an independent solution of the full equation at omega = 0.01 kappa, D = 0.5."""
    value = local_friction_temperature(tanh_profile(0.5), gamma, gas_velocity=velocity, noise=noise)
    assert value == pytest.approx(expected, abs=1e-4)


def test_hot_gas_with_its_own_velocity():
    value = local_friction_temperature(tanh_profile(0.5), 1e-3, 1e4, gas_velocity=-0.5)
    assert value == pytest.approx(1e4 * np.sqrt(1e-3 / (0.5 * np.pi)), rel=0.02)


@pytest.mark.parametrize("kwargs", [{"gas_velocity": 0.0}, {"gas_velocity": 0.3}, {"noise": ((1, 1),)}, {"t_gas": -1.0}])
def test_local_friction_rejects_bad_input(kwargs):
    with pytest.raises(ValueError):
        local_friction_temperature(tanh_profile(0.5), 1e-3, **kwargs)


@pytest.mark.parametrize("velocity", [-0.3, -1.0, -2.5])
def test_the_shift_is_a_difference_of_schwarzian_derivatives(velocity):
    y = sympy.Symbol("y")

    def schwarzian(f):
        d1, d2, d3 = (sympy.diff(f, y, n) for n in (1, 2, 3))
        return float((d3 / d1 - sympy.Rational(3, 2) * (d2 / d1) ** 2).subs(y, 0))

    w2, w3, t_gas = 0.7, -4.0, 1.9
    profile = y + sympy.Rational(7, 20) * y**2 - sympy.Rational(2, 3) * y**3
    clock = sympy.exp(sympy.Float(t_gas / abs(velocity)) * y)
    expected = abs(velocity) / 3 * (schwarzian(profile) - schwarzian(clock))
    assert moving_gas_temperature_shift(1, 1, 1, velocity, w2, w3, t_gas) == pytest.approx(expected)
    # A step and the thermal map that are related by a fractional linear map cancel.
    assert moving_gas_temperature_shift(1, 1, 1, velocity, 0.0, -2 / 0.5**2, 2 * abs(velocity) / 0.5) == pytest.approx(0)
