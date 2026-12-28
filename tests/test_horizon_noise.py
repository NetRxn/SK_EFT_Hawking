"""Temperature of the sound from a horizon in a hot damped fluid, and the conditions for the graphene nozzle."""
import math

import numpy as np
import pytest

from src.core.constants import HBAR, K_B
from src.graphene.horizon_noise import (
    _kinetic_mode, coldest_fluid, dirac_fluid_sound_temperature, electron_liquid_viscosity,
    fermi_liquid_sound_temperature, fermi_temperature, highest_electron_temperature, kinetic_sound_temperature,
    noise_ratio_bound, outgoing_sound_temperature, reflected_share, scattering_constant, sound_decay)
from src.wkb.damped_spectrum import outgoing_temperature, outgoing_wave

T_H = 1 / (2 * math.pi)
C, KAPPA = 4.4e5, 2.0e12


@pytest.mark.parametrize("damping", [lambda k: 0.01 * k**2, lambda k: 0.2 * k**1.5, lambda k: 0.03 * k**4])
def test_cold_fluid_gives_the_hawking_temperature_for_every_damping_law(damping):
    assert outgoing_temperature(0.0, damping) == pytest.approx(T_H, rel=1e-6)


@pytest.mark.parametrize("power", [1.5, 2.0, 3.0])
def test_hot_limit_for_a_power_law(power):
    g, hot = 0.01, 1e6
    expected = hot / math.pi * (2 * g / power) ** (1 / power) * math.gamma(1 - 1 / power)
    assert outgoing_temperature(hot, lambda k: g * k**power) == pytest.approx(expected, rel=1e-3)


@pytest.mark.parametrize("t_env", [0.1, 1.0, 5.0, 50.0])
def test_bounds(t_env):
    g = 0.02
    fluid = t_env * math.sqrt(g / math.pi)
    assert max(T_H, fluid) < outgoing_temperature(t_env, lambda k: g * k**2) < T_H + fluid


@pytest.mark.parametrize("t_env", [10 * T_H, 60 * T_H])
def test_agrees_with_the_wave_equation(t_env):
    g, omega = 0.0025, 0.02
    quanta = outgoing_wave(omega, g, t_env=t_env, detector=0.1).quanta
    solved = omega / math.log1p(1 / quanta)
    assert solved == pytest.approx(outgoing_temperature(t_env, lambda k: g * k**2), rel=0.01)


def test_rejects_a_wave_that_is_not_absorbed():
    with pytest.raises(ValueError):
        outgoing_temperature(1.0, lambda k: 0.01 * k**2 / (1 + k**2) ** 1.5)


def test_graphene_nozzle_at_150_kelvin():
    hawking = HBAR * KAPPA / (2 * math.pi * K_B)
    nu = electron_liquid_viscosity(C, 100e-9)
    assert nu == pytest.approx(1.56e-2, rel=0.01)
    assert hawking == pytest.approx(2.43, rel=0.01)
    assert outgoing_sound_temperature(150.0, nu, KAPPA, C) == pytest.approx(24.1, rel=0.01)
    assert outgoing_sound_temperature(150.0, 6.3e-3, KAPPA, C) == pytest.approx(15.4, rel=0.01)
    limit = highest_electron_temperature(nu, KAPPA, C)
    assert limit == pytest.approx(15.2, rel=0.01)
    assert hawking < outgoing_sound_temperature(limit, nu, KAPPA, C) < 2 * hawking


def test_cooling_a_fermi_liquid_does_not_reveal_the_hawking_temperature():
    hawking, t_fermi = HBAR * KAPPA / (2 * math.pi * K_B), fermi_temperature(1e16, C)
    a = scattering_constant(100e-9, 150.0, t_fermi, C)
    assert t_fermi == pytest.approx(421, rel=0.01) and a == pytest.approx(1.12, rel=0.01)
    expected = fermi_liquid_sound_temperature(hawking, t_fermi, a)
    for t_electron in (75.0, 150.0, 300.0):
        l_ee = a * HBAR * math.sqrt(2) * C * t_fermi / (K_B * t_electron**2)
        value = outgoing_sound_temperature(t_electron, electron_liquid_viscosity(C, l_ee), KAPPA, C)
        assert value == pytest.approx(expected, rel=0.01) and value > 9 * hawking


@pytest.mark.parametrize("hawking", [0.1, 0.5, 2.43])
def test_noise_exceeds_the_hawking_temperature_in_every_degenerate_electron_fluid(hawking):
    t_fermi, a = 421.0, 1.12
    gradient = 2 * math.pi * K_B * hawking / HBAR
    coldest = coldest_fluid(hawking, t_fermi, a)
    l_ee = a * HBAR * math.sqrt(2) * C * t_fermi / (K_B * coldest**2)
    assert math.sqrt(2 * gradient / electron_liquid_viscosity(C, l_ee)) * l_ee == pytest.approx(1)
    assert coldest < t_fermi
    sound = fermi_liquid_sound_temperature(hawking, t_fermi, a)
    assert sound / hawking > a * math.sqrt(8 * math.pi)
    assert sound == pytest.approx(coldest / math.sqrt(32 * math.pi))


def test_neutral_dirac_fluid():
    hawking, t_electron, ratio, v = 1.0, 100.0, 4.0, 1e6
    gradient, c = 2 * math.pi * K_B * hawking / HBAR, v / math.sqrt(2)
    nu = ratio * HBAR * v**2 / (4 * math.pi * K_B * t_electron)
    fluid = t_electron * math.sqrt(nu * gradient / (2 * math.pi * c**2))
    assert dirac_fluid_sound_temperature(hawking, t_electron, ratio) == pytest.approx(fluid)
    assert fluid < outgoing_sound_temperature(t_electron, nu, gradient, c) < fluid + hawking


def test_friction_at_high_bias_stops_the_sound():
    for friction in (3.1e12, 7.7e12):
        for frequency in (1.6e11, 1.27e12):
            for mach in (0.0, 0.3, 0.5):
                decay, wavelength = sound_decay(frequency, friction, C, mach)
                assert decay < 0.28 * wavelength
    decay, wavelength = sound_decay(1e13, 1e10, C)
    assert decay == pytest.approx(2 * C / 1e10, rel=1e-3) and wavelength == pytest.approx(2 * math.pi * C / 1e13, rel=1e-3)


def test_friction_proportional_to_the_density():
    frequency, friction, mach = 6.5e10, 7.7e12, 0.5
    decay, wavelength = sound_decay(frequency, friction, C, mach, density_law=True)
    k = 2 * math.pi / wavelength * np.array([1, -1]) + 1j / decay
    shifted = frequency + mach * C * k
    assert min(abs(shifted**2 + 1j * friction * frequency - C**2 * k**2)) < 1e-9 * abs(C * k[0]) ** 2
    assert decay == pytest.approx(0.76e-6, rel=0.02) and decay < wavelength
    assert sound_decay(frequency, friction, C) == pytest.approx(sound_decay(frequency, friction, C, density_law=True))


@pytest.mark.parametrize("viscosity", [1e-4, 0.0156, 3.0])
def test_a_viscous_fluid_hides_the_hawking_temperature_unless_collisions_are_fast(viscosity):
    hawking, t_electron = HBAR * KAPPA / (2 * math.pi * K_B), 90.0
    fluid = t_electron * math.sqrt(viscosity * KAPPA / (2 * math.pi * C**2))
    shortest = math.sqrt(viscosity / (2 * KAPPA))
    assert noise_ratio_bound(t_electron, shortest, C) == pytest.approx(fluid / hawking)
    planck = C * HBAR / (K_B * t_electron)
    assert noise_ratio_bound(t_electron, 0.2820948 * planck, C) == pytest.approx(1)


def test_sound_of_kinetic_theory():
    k, frequency, damping = _kinetic_mode()
    assert damping[0] == pytest.approx(k[0] ** 2 / 8, rel=1e-3)
    assert frequency[0] == pytest.approx(k[0] / math.sqrt(2), rel=1e-3)
    assert (np.diff(damping) > 0).all() and (damping <= k**2 / 8).all()
    assert 0.95 < frequency[-1] / k[-1] < 1


def test_cooling_below_the_fluid_window_lowers_the_noise():
    t_fermi = fermi_temperature(1e16, C)
    a = scattering_constant(100e-9, 150.0, t_fermi, C)
    gradient = 2 * math.pi * K_B * 0.5 / HBAR
    values = [kinetic_sound_temperature(t, a * HBAR * math.sqrt(2) * C * t_fermi / (K_B * t**2), gradient, C)
              for t in (3.0, 15.0, 60.0, 150.0, 1000.0)]
    assert values == sorted(values)
    assert values[3] == pytest.approx(10.4, rel=0.01)
    assert values[4] == pytest.approx(fermi_liquid_sound_temperature(0.5, t_fermi, a), rel=0.02)


def test_reflection_of_thermal_sound():
    assert reflected_share(0.5) == pytest.approx(1 / 9)
    assert reflected_share(0.5, stiff=False) == pytest.approx(0.04)
    assert reflected_share(1.0) == 0 and reflected_share(0.0) == 1
