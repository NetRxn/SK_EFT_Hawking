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


def outgoing_sound_temperature(t_electron: float, viscosity: float, gradient: float, sound_speed: float,
                               l_ee: float = 0.0) -> float:
    """Temperature of the outgoing sound at low frequency, to leading order in ``viscosity * gradient / c^2``.

    With ``l_ee > 0`` the damping saturates as ``nu k^2 / (2 (1 + (k l_ee)^2))``.
    """
    unit = HBAR * gradient / K_B
    g = viscosity * gradient / (2 * sound_speed**2)
    size = l_ee * gradient / sound_speed
    # A saturated damping absorbs the shortest waves slowly, so the range of k has to follow g and size.
    k_max = 1e8 if not size else max(1e8, float(np.exp(min(15 * size**2 / g, 300.0))))
    return unit * outgoing_temperature(t_electron / unit, lambda k: g * k**2 / (1 + (size * k) ** 2), k_max=k_max)


def highest_electron_temperature(viscosity: float, gradient: float, sound_speed: float) -> float:
    """Electron temperature at which the noise of the viscous fluid alone gives the outgoing sound the value ``T_H``.

    ``T_e = (hbar c / k_B) sqrt(kappa / (2 pi nu))``. The Hawking temperature is visible only well below it.
    """
    return HBAR * sound_speed / K_B * float(np.sqrt(gradient / (2 * np.pi * viscosity)))


def sound_decay(frequency: float, friction: float, sound_speed: float, mach: float = 0.0) -> tuple[float, float]:
    """Decay length of the amplitude and wavelength of sound that runs against a uniform flow with friction.

    ``(omega + v k)^2 + i Gamma_mr (omega + v k) = c^2 k^2`` with a real angular ``frequency`` and ``v = mach c``.
    """
    if not 0 <= mach < 1:
        raise ValueError("the sound has to run against a subsonic flow")
    roots = np.roots([mach**2 - 1, (2 * frequency + 1j * friction) * mach, frequency**2 + 1j * friction * frequency])
    k = next(r for r in roots if r.imag > 0) / sound_speed
    return float(1 / k.imag), float(2 * np.pi / abs(k.real))
