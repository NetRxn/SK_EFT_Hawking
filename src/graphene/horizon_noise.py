"""Sound that leaves a sonic horizon in a hot electron fluid, with viscosity and loss of momentum to the lattice.

These points decide whether the Hawking temperature ``T_H = hbar kappa / (2 pi k_B)`` can be seen in the sound:

* The electrons damp the sound and heat it. With the kinematic viscosity ``nu`` the amplitude rate is ``nu k^2 / 2``
  (two dimensions, no bulk viscosity), and the sound leaves with ``T_e sqrt(nu kappa / (2 pi c^2))`` or more.
* In a Fermi liquid with ``l_ee`` proportional to ``1/T_e^2`` this value does not depend on ``T_e``. It is
  ``sqrt(a T_H T_F / 2)``, the geometric mean of the Hawking and Fermi temperatures up to a number.
* Sound has to reach a detector. Friction with the rate ``Gamma_mr`` damps it at all wavelengths.

All quantities are in SI units.
"""
from __future__ import annotations

from functools import lru_cache

import numpy as np

from src.core.constants import HBAR, K_B
from src.wkb.damped_spectrum import outgoing_temperature


def electron_liquid_viscosity(sound_speed: float, l_ee: float) -> float:
    """Kinematic viscosity ``v_F l_ee / 4`` of a two-dimensional Fermi liquid with ``v_F = sqrt(2) c``.

    Source: Geurs et al., arXiv:2509.16321, ``eta = m* n v_F l_ee / 4``.
    """
    return np.sqrt(2) * sound_speed * l_ee / 4


def fermi_temperature(density: float, sound_speed: float) -> float:
    """Fermi temperature of a parabolic band with four flavors (bilayer graphene), from ``v_F = sqrt(2) c``.

    ``k_F = sqrt(pi n)`` and ``E_F = hbar k_F v_F / 2``. The mass is ``hbar k_F / v_F``.
    """
    return HBAR * float(np.sqrt(np.pi * density)) * np.sqrt(2) * sound_speed / (2 * K_B)


def scattering_constant(l_ee: float, t_electron: float, t_fermi: float, sound_speed: float) -> float:
    """The number ``a`` in ``l_ee = a hbar v_F T_F / (k_B T_e^2)``, from one measured length.

    This is the scaling of a Fermi liquid. A logarithm of ``T_F / T_e`` in two dimensions is part of ``a``.
    """
    return l_ee * K_B * t_electron**2 / (HBAR * np.sqrt(2) * sound_speed * t_fermi)


def fermi_liquid_sound_temperature(t_hawking: float, t_fermi: float, a: float) -> float:
    """``sqrt(a T_H T_F / 2)``: noise of a hot Fermi liquid in the outgoing sound, for every electron temperature."""
    return float(np.sqrt(a * t_hawking * t_fermi / 2))


def coldest_fluid(t_hawking: float, t_fermi: float, a: float) -> float:
    """Electron temperature ``sqrt(16 pi a T_H T_F)`` at which the waves that take up the noise have ``k l_ee = 1``.

    They have ``k = sqrt(2 kappa / nu)``, where the absorption exponent is 1. A colder Fermi liquid is not a fluid for
    them. In every degenerate liquid above this value ``T_out / T_H`` is larger than ``a sqrt(8 pi)``.
    """
    return float(np.sqrt(16 * np.pi * a * t_hawking * t_fermi))


def dirac_fluid_sound_temperature(t_hawking: float, t_electron: float, ratio: float) -> float:
    """``sqrt(r T_H T_e / (2 pi))``: the same noise in a neutral Dirac fluid with ``eta/s = r hbar / (4 pi k_B)``.

    ``c = v / sqrt(2)`` and ``nu = r hbar v^2 / (4 pi k_B T_e)``.
    """
    return float(np.sqrt(ratio * t_hawking * t_electron / (2 * np.pi)))


def outgoing_sound_temperature(t_electron: float, viscosity: float, gradient: float, sound_speed: float) -> float:
    """Temperature of the outgoing sound at low frequency, to leading order in ``viscosity * gradient / c^2``."""
    unit = HBAR * gradient / K_B
    g = viscosity * gradient / (2 * sound_speed**2)
    return unit * outgoing_temperature(t_electron / unit, lambda k: g * k**2)


@lru_cache
def _kinetic_mode() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """``k l_ee``, frequency and damping rate of sound in units of ``v_F / l_ee`` from the linear Boltzmann equation.

    Circular Fermi surface, one relaxation time for all harmonics except density and momentum, no Landau interaction.
    The mode is followed from ``k l_ee -> 0``, where its frequency is ``k / sqrt(2)`` and its rate ``k^2 / 8``.
    """
    order, grid = 80, np.geomspace(0.02, 12, 240)
    harmonic = np.arange(-order, order + 1)
    decay = -1j * np.diag((abs(harmonic) > 1).astype(float))
    hop = (np.eye(2 * order + 1, k=1) + np.eye(2 * order + 1, k=-1)) / 2
    mode = [grid[0] / np.sqrt(2) - 1j * grid[0] ** 2 / 8]
    for last, k in zip(np.concatenate([[grid[0]], grid]), grid):
        roots = np.linalg.eigvals(decay + k * hop)
        mode.append(roots[np.argmin(abs(roots - mode[-1] * k / last))])
    return grid, np.real(mode[1:]), -np.imag(mode[1:])


def kinetic_sound_temperature(t_electron: float, l_ee: float, gradient: float, sound_speed: float) -> float:
    """Temperature of the outgoing sound with the frequency and damping of sound from kinetic theory.

    ``v_F = sqrt(2) c``. The viscosity of this theory is ``v_F l_ee / 4``.
    """
    grid, frequency, damping = _kinetic_mode()
    fermi = np.sqrt(2) * sound_speed
    k = np.exp(np.linspace(np.log(1e-7), np.log(1e60), 400001))
    small, large = k < grid[0], k > grid[-1]
    rate = np.where(small, k**2 / 8, np.interp(k, grid, damping)) * fermi / l_ee
    omega = np.where(small, k / np.sqrt(2), np.where(large, k * frequency[-1] / grid[-1],
                                                    np.interp(k, grid, frequency))) * fermi / l_ee
    step = np.log(k[1] / k[0])
    absorbed = 2 / gradient * np.concatenate([[0.0], np.cumsum((rate[1:] + rate[:-1]) / 2) * step])
    left = np.exp(-absorbed)
    coth = 1 / np.tanh(np.minimum(HBAR * omega / (2 * K_B * t_electron), 300.0))
    total = ((left[:-1] - left[1:]) * (coth[1:] + coth[:-1]) / 2).sum() + left[-1]
    return float(HBAR * gradient / (2 * np.pi * K_B) * total)


def highest_electron_temperature(viscosity: float, gradient: float, sound_speed: float) -> float:
    """Electron temperature at which the noise of the viscous fluid alone gives the outgoing sound the value ``T_H``.

    ``T_e = (hbar c / k_B) sqrt(kappa / (2 pi nu))``. The Hawking temperature is visible only well below it.
    """
    return HBAR * sound_speed / K_B * float(np.sqrt(gradient / (2 * np.pi * viscosity)))


def sound_decay(frequency: float, friction: float, sound_speed: float, mach: float = 0.0,
                density_law: bool = False) -> tuple[float, float]:
    """Decay length of the amplitude and wavelength of sound that runs against a uniform flow with friction.

    Constant friction gives ``w^2 + i Gamma_mr w = c^2 k^2`` with ``w = omega + v k`` and ``v = mach c``. Friction
    proportional to the density (``density_law``) gives ``w^2 + i Gamma_mr omega = c^2 k^2``.
    """
    if not 0 <= mach < 1:
        raise ValueError("the sound has to run against a subsonic flow")
    drag = 0.0 if density_law else 1j * friction * mach
    roots = np.roots([mach**2 - 1, 2 * frequency * mach + drag, frequency**2 + 1j * friction * frequency])
    k = next(r for r in roots if r.imag > 0) / sound_speed
    return float(1 / k.imag), float(2 * np.pi / abs(k.real))


def noise_ratio_bound(t_electron: float, length: float, sound_speed: float) -> float:
    """Lower bound of ``T_f / T_H`` in a viscous fluid: ``2 sqrt(pi) k_B T_e l / (hbar c)``.

    ``T_f / T_H = 2 sqrt(pi) k_B T_e / (hbar c k_d)`` holds exactly for ``Gamma = nu k^2 / 2``, with the wave number
    ``k_d = sqrt(2 kappa / nu)`` of the waves that take up the noise. Viscosity describes them if ``k_d l < 1``.
    """
    return 2 * float(np.sqrt(np.pi)) * K_B * t_electron * length / (HBAR * sound_speed)


def reflected_share(mach: float, stiff: bool = True) -> float:
    """Share of the quanta of low-frequency sound, running with the flow, that a horizon nozzle reflects.

    ``mach`` is the Mach number far away. ``stiff`` means a constant sound velocity. Otherwise ``c^2`` is proportional
    to the density, and Bernoulli's law gives ``c_h^2 / c^2 = (2 + mach^2) / 3`` at the horizon.
    """
    change = 1.0 if stiff else 3 / (2 + mach**2)
    offset = mach * (1 - change)
    return ((1 - mach + offset) / (1 + mach - offset)) ** 2
