"""Hawking temperature of a damped field, for damping that grows with the square of the momentum.

Model (Robertson and Parentani, Phys. Rev. D 92, 044043 (2015), Eqs. (13) and (46)): a massless field in one
dimension with ``Gamma = gamma k**2``, coupled to a Gaussian environment that falls freely with the flow and has
the temperature ``T_env``. The flow has ``v < 0`` and a horizon at ``x = 0``, where ``v + c = 0``.

As the frequency goes to zero, the outgoing amplitude is the noise of the environment averaged over the horizon
region with the weight ``p(x) ~ exp(-int (v + c) dx / gamma)``. The temperature follows from this average without
an expansion in ``gamma``. ``formulas.dissipative_temperature_shift`` is its first-order term.

Units here: ``c = 1`` and ``kappa = 1``, so lengths are in ``c/kappa`` and ``gamma`` stands for
``gamma kappa / c**2``. Temperatures are in units of the Hawking temperature.
"""
from __future__ import annotations

from collections.abc import Callable

import numpy as np


def tanh_profile(height: float) -> Callable[[np.ndarray], np.ndarray]:
    """``v + c = height * tanh(x / height)``, with slope 1 at the horizon and ``0 < height < 1``."""
    if not 0 < height < 1:
        raise ValueError("the flow must not change direction, so 0 < height < 1")
    return lambda x: height * np.tanh(x / height)


def condensate_expansion(mach_upstream: float) -> tuple[float, float, float]:
    """Slope and higher derivatives at the horizon for the flow of ``solve_transonic_background``.

    The velocity in units of the upstream speed of sound is ``V = M + h (1 + tanh s)`` with ``s = x/L``,
    ``h = (1/M - M)/2``, and continuity gives the speed of sound ``C = (M/V)**(1/2)``. In the coordinate
    ``-int dx/c`` the outgoing wave sees ``w = 1 - V/C``, and the horizon is at ``V = M**(1/3)``.

    Returns:
        ``(slope, w2, w3)``. The surface gravity is ``slope * c_upstream / L``. ``w2`` and ``w3`` are the
        second and third derivative of ``w`` in units where the slope is 1.
    """
    if not 0 < mach_upstream < 1:
        raise ValueError("the upstream flow must be subsonic")
    h = (1 / mach_upstream - mach_upstream) / 2
    c = mach_upstream ** (1 / 3)
    t = (c - mach_upstream) / h - 1
    v1 = h * (1 - t**2)
    v2 = -2 * h * t * (1 - t**2)
    v3 = -2 * h * (1 - t**2) * (1 - 3 * t**2)
    slope = 1.5 * v1
    second = -1.5 * c * v2
    third = 1.5 * (c**2 * v3 - c * v1 * v2 / 2)
    return slope, second / slope**2, third / slope**3


def condensate_profile(mach_upstream: float) -> Callable[[np.ndarray], np.ndarray]:
    """``w(y)`` of ``condensate_expansion`` as a function, with slope 1 at ``y = 0``.

    The damping coefficient is taken as constant in the coordinate ``-int dx/c``.
    """
    slope = condensate_expansion(mach_upstream)[0]
    h = (1 / mach_upstream - mach_upstream) / 2
    s = np.linspace(-40, 40, 400_001)
    velocity = mach_upstream + h * (1 + np.tanh(s))
    sound = np.sqrt(mach_upstream / velocity)
    offset = 1 - velocity / sound
    y = np.concatenate([[0.0], np.cumsum((1 / sound[1:] + 1 / sound[:-1]) / 2) * (s[1] - s[0])]) * -slope
    y -= np.interp(0.0, -offset, y)
    return lambda x: np.interp(x, y[::-1], offset[::-1])


def low_frequency_temperature(
    velocity_offset: Callable[[np.ndarray], np.ndarray],
    gamma: float,
    t_env: float | np.ndarray = 0.0,
    *,
    half_width: float | None = None,
    points: int = 2**14,
    frequencies: int = 300,
) -> float | np.ndarray:
    """Temperature of the outgoing quanta at low frequency, divided by the Hawking temperature.

    Args:
        velocity_offset: the function ``x -> v(x) + c``. It vanishes at 0 with slope 1.
        gamma: ``gamma kappa / c**2``, the damping coefficient of ``Gamma = gamma k**2`` (an amplitude rate).
        t_env: temperature of the environment divided by the Hawking temperature. For an array the result is an
            array of the same shape.
        half_width: half the integration range. The default covers the weight of a profile that is linear or
            flattens; a profile that flattens strongly needs a larger value.
        points: size of the grid in space.
        frequencies: number of Gauss-Legendre nodes for the noise frequency.
    """
    if gamma <= 0:
        raise ValueError("gamma must be positive")
    if np.any(np.asarray(t_env) < 0):
        raise ValueError("t_env must not be negative")
    if half_width is None:
        far = float(min(abs(velocity_offset(np.array([5.0]))[0]), abs(velocity_offset(np.array([-5.0]))[0])))
        half_width = 12 * np.sqrt(gamma) + 40 * gamma / far
    x = np.linspace(-half_width, half_width, points)
    w = velocity_offset(x)
    v = w - 1
    if np.any(v >= 0):
        raise ValueError("the flow changes direction inside the integration range")
    dx = x[1] - x[0]
    log_weight = -np.concatenate([[0.0], np.cumsum((w[1:] + w[:-1]) / 2) * dx]) / gamma
    weight = np.exp(log_weight - log_weight.max())
    if max(weight[0], weight[-1]) > 1e-8:
        raise ValueError("the weight does not vanish at the ends; increase half_width")
    weight /= np.trapezoid(weight, x)
    clock = np.concatenate([[0.0], np.cumsum((1 / v[1:] + 1 / v[:-1]) / 2) * dx])
    clock -= np.interp(0.0, x, clock)
    amplitude = weight / np.sqrt(-v)
    nodes, node_weights = np.polynomial.legendre.leggauss(frequencies)
    cutoff = 14 / np.sqrt(gamma)
    omega = cutoff * (nodes + 1) / 2
    overlap = np.array([np.trapezoid(amplitude * np.exp(-1j * o * clock), x) for o in omega])
    temperatures = np.asarray(t_env, dtype=float)
    with np.errstate(divide="ignore"):
        noise = omega / np.tanh(np.pi * omega / temperatures[..., None])
    result = gamma * cutoff * np.sum(node_weights * noise * np.abs(overlap) ** 2, axis=-1)
    return float(result) if temperatures.ndim == 0 else result


def local_friction_temperature(
    velocity_offset: Callable[[np.ndarray], np.ndarray],
    gamma: float,
    t_gas: float = 0.0,
    *,
    gas_velocity: float | None = None,
    time_share: float = 0.0,
    points: int = 2**14,
    frequencies: int = 300,
) -> float:
    """Temperature of the outgoing quanta at low frequency for the wave equation with local friction.

    The wave equation is ``(d_t + d_x v)(d_t + v d_x) phi - d_x^2 phi`` plus friction and noise, without the extra
    term ``gamma^2 k^4`` of ``low_frequency_temperature``. The noise acts through ``d_x psi_a`` and
    ``(d_t + v d_x) psi_a``. The frequency in the friction is the one in the rest frame of the gas.

    At zero frequency the equation is ``(v^2 - 1) P - 2 A P' - A' P = C - J`` for ``P = d_x phi``, with
    ``A = gamma u [(1 - s) + s v^2]``. It has a bounded solution only if ``C`` is the average of the noise ``J``
    with the weight ``|A|^(-1/2) exp(-int (v^2 - 1)/(2 A) dx)``. ``C`` is the outgoing amplitude.

    Args:
        velocity_offset: the function ``x -> v(x) + c``. It vanishes at 0 with slope 1.
        gamma: ``gamma kappa / c**2`` of a wave in a gas and a condensate that move together.
        t_gas: temperature of the gas divided by the Hawking temperature.
        gas_velocity: constant velocity ``u < 0`` of the gas in the frame of the horizon, in units of ``c``.
            ``None`` means that the gas moves with the condensate, ``u = v(x)``.
        time_share: the share ``s`` of the damping that comes from the noise ``((d_t + v d_x) psi_a)^2``.
        points: size of the grid in space.
        frequencies: number of Gauss-Legendre nodes for the noise frequency.
    """
    if gamma <= 0:
        raise ValueError("gamma must be positive")
    if t_gas < 0:
        raise ValueError("t_gas must not be negative")
    if gas_velocity is not None and gas_velocity >= 0:
        raise ValueError("the gas must move in the direction of the flow, so gas_velocity < 0")
    if not 0 <= time_share <= 1:
        raise ValueError("time_share is a fraction")
    speed = 1.0 if gas_velocity is None else -gas_velocity
    width = gamma * speed
    far = float(min(abs(velocity_offset(np.array([5.0]))[0]), abs(velocity_offset(np.array([-5.0]))[0])))
    half_width = 12 * np.sqrt(width) + 40 * width / far
    x = np.linspace(-half_width, half_width, points)
    v = velocity_offset(x) - 1
    if np.any(v >= 0):
        raise ValueError("the flow changes direction inside the integration range")
    u = v if gas_velocity is None else np.full_like(x, gas_velocity)
    dx = x[1] - x[0]
    friction = gamma * u * (1 - time_share + time_share * v**2)
    exponent = (v**2 - 1) / (2 * friction)
    log_weight = -np.concatenate([[0.0], np.cumsum((exponent[1:] + exponent[:-1]) / 2) * dx])
    weight = np.exp(log_weight - log_weight.max()) / np.sqrt(-friction)
    if max(weight[0], weight[-1]) > 1e-8 * weight.max():
        raise ValueError("the weight does not vanish at the ends")
    weight /= np.trapezoid(weight, x)
    clock = np.concatenate([[0.0], np.cumsum((1 / u[1:] + 1 / u[:-1]) / 2) * dx])
    clock -= np.interp(0.0, x, clock)
    nodes, node_weights = np.polynomial.legendre.leggauss(frequencies)
    cutoff = 14 * np.sqrt(speed / gamma)
    omega = cutoff * (nodes + 1) / 2
    noise = omega / np.tanh(np.pi * omega / t_gas) if t_gas else omega
    phases = np.exp(-1j * np.outer(omega, clock)) * weight / np.sqrt(-u)
    space = np.abs(np.trapezoid(phases, x, axis=1)) ** 2
    time = np.abs(np.trapezoid(phases * v, x, axis=1)) ** 2
    return float(gamma * cutoff * np.sum(node_weights * noise * ((1 - time_share) * space + time_share * time)))
