"""Finite-frequency spectrum of a damped horizon and the share the environment supplies."""
import numpy as np
import pytest
from scipy.integrate import solve_ivp

from src.core.formulas import dissipative_temperature_shift
from src.wkb.damped_spectrum import absorption_exponent, emitted_quanta, outgoing_wave


def planck(omega):
    return 1 / np.expm1(2 * np.pi * omega)


@pytest.mark.parametrize("gamma", [0.0025, 0.01, 0.05])
def test_environment_supplies_the_whole_outgoing_wave(gamma):
    """The share does not become small with gamma, unlike 2 Gamma_H / kappa."""
    wave = outgoing_wave(0.2, gamma, detector=0.1)
    assert wave.share == pytest.approx(1, abs=1e-3)
    assert wave.incoming < 1e-4


@pytest.mark.parametrize("height", [0.4, 0.5, 0.7])
def test_low_frequency_limit_is_the_temperature_shift(height):
    gamma, omega = 0.0025, 0.03
    temperature = 2 * np.pi * omega / np.log1p(1 / emitted_quanta(omega, gamma, height=height))
    expected = dissipative_temperature_shift(1.0, 1.0, 1.0, 0.0, -2 / height**2)
    assert (temperature - 1) / gamma == pytest.approx(expected, rel=0.05)


def test_no_floor_at_high_frequency():
    """At fixed gamma the emission stays below the Planck law. The old estimate was a constant 0.01 here."""
    for omega in (0.5, 1.0, 1.25):
        assert 0 < emitted_quanta(omega, 0.01, step=0.002) < planck(omega)


def test_excess_is_proportional_to_the_damping_at_the_detector():
    ends = np.array([0.03, 0.1, 0.3])
    quanta = np.array([outgoing_wave(1.0, 0.01, detector=f).quanta for f in ends])
    slope, offset = np.polyfit(ends, quanta, 1)
    assert np.allclose(quanta, offset + slope * ends, rtol=0, atol=5e-5)
    assert offset < planck(1.0) < quanta[1]


def test_abrupt_end_of_the_damping_creates_quanta():
    omega, planck = 1.25, 1 / np.expm1(2.5 * np.pi)
    slow = emitted_quanta(omega, 0.01, fade_width=0.25, length=8.0, step=0.002)
    slower = emitted_quanta(omega, 0.01, fade_width=0.4, length=8.0, step=0.002)
    abrupt = emitted_quanta(omega, 0.01, fade_width=0.05, length=8.0, step=0.002)
    assert slow == pytest.approx(slower, rel=0.02)
    assert slow < planck < abrupt / 2


def test_warm_environment_adds_quanta():
    cold, warm = (outgoing_wave(0.1, 0.0025, detector=0.1, t_env=t) for t in (0.0, 0.5))
    assert warm.share == cold.share
    assert warm.quanta > cold.quanta


def test_absorption_exponent_agrees_with_the_ray():
    height, xi, gamma, start = 0.5, 0.05, 1e-4, -2.0

    def flow(x):
        return -1 + height * np.tanh(x / height)

    def ray(_t, y):
        x, k, _ = y
        root = np.sqrt(1 + (k * xi) ** 2 / 4)
        return [-(flow(x) + root + (k * xi) ** 2 / 4 / root), k / np.cosh(x / height) ** 2, 2 * gamma * k**2]

    def leave(_t, y):
        return y[0] - start

    leave.terminal = True
    omega = 1e-3
    path = solve_ivp(ray, (0, 200), [1.0, omega / (1 + flow(1.0)), 0], events=leave, rtol=1e-10, atol=1e-12)
    assert path.y[0, -1] == pytest.approx(start)
    assert absorption_exponent(gamma, xi, flow, start) == pytest.approx(path.y[2, -1], rel=1e-4)


@pytest.mark.parametrize("kwargs", [{"omega": 0}, {"gamma": 0}, {"height": 1.0}, {"detector": 0}, {"t_env": -1}])
def test_rejects_bad_input(kwargs):
    arguments = {"omega": 0.2, "gamma": 0.01} | kwargs
    with pytest.raises(ValueError):
        outgoing_wave(arguments.pop("omega"), arguments.pop("gamma"), **arguments)


def test_absorption_needs_the_supersonic_side():
    with pytest.raises(ValueError):
        absorption_exponent(1e-4, 0.05, lambda x: x - 1, 1.0)
