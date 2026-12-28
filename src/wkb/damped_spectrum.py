"""Spectrum of the outgoing sound of a damped horizon at finite frequency, and the share the environment supplies.

Wave equation in units ``c = kappa = 1`` with the flow ``v(x) < 0`` and a horizon at ``x = 0``::

    (d_t + d_x v)(d_t + v d_x) phi - d_x^2 phi = 2 d_x sqrt(g) D sqrt(g) d_x phi + noise,   D = d_t + v d_x + v'/2

The environment moves with the flow. A wave in a uniform fluid has the amplitude rate ``g k^2``. The noise is that of
an Ohmic bath at the temperature ``t_env`` along each trajectory of the environment.

The outgoing wave is ``b = alpha a + beta c^+ + s e + r f^+`` with incoming modes ``a, c`` and modes ``e, f`` of the
environment with positive and negative frequency in the moving frame. The solver returns the environment's share
``|s|^2 - |r|^2`` of the commutator ``[b, b^+] = 1`` and the number of quanta ``<b^+ b>`` from the environment.
"""
from __future__ import annotations

from collections.abc import Callable
from typing import NamedTuple

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla


class OutgoingWave(NamedTuple):
    """Share of the environment in the commutator, quanta it supplies, and the weight of incoming waves."""

    share: float
    quanta: float
    incoming: float


def outgoing_wave(
    omega: float,
    gamma: float,
    *,
    height: float = 0.5,
    t_env: float = 0.0,
    detector: float = 1.0,
    fade_at: float = 3.0,
    fade_width: float = 0.25,
    length: float = 6.0,
    step: float = 0.002,
) -> OutgoingWave:
    """Solve the wave equation for the step ``v + 1 = height * tanh(x / height)``.

    Args:
        omega: frequency in the frame of the horizon, in units of ``kappa``.
        gamma: ``gamma kappa / c^2`` near the horizon.
        height: height of the step, between 0 and 1.
        t_env: temperature of the environment in units of ``hbar kappa / k_B``.
        detector: damping at the detector divided by the damping at the horizon. The damping changes at ``fade_at``
            over the distance ``fade_width``. The occupation has a term proportional to the damping at the detector.
            A change over less than about ``height (1 - height)`` creates quanta that exceed the thermal number at
            high frequency.
        length: the detector is at ``x = length``, the end of the supersonic region at ``-length``.
        step: distance of the grid points.
    """
    if omega <= 0 or gamma <= 0 or detector <= 0 or t_env < 0:
        raise ValueError("omega, gamma and detector must be positive and t_env non-negative")
    if not 0 < height < 1:
        raise ValueError("the flow must not change direction, so 0 < height < 1")
    count = int(round(2 * length / step)) + 1
    x = np.linspace(-length, length, count)
    middle = x[:-1] + step / 2

    def system(y: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Matrix and source of the first-order system for (phi, d_x phi, flux)."""
        v, dv = -1 + height * np.tanh(y / height), 1 / np.cosh(y / height) ** 2
        fermi = 1 / (1 + np.exp((y - fade_at) / fade_width))
        g = gamma * (detector + (1 - detector) * fermi)
        dg = -gamma * (1 - detector) * fermi * (1 - fermi) / fade_width
        scale = 2 * g * v
        a = np.zeros(y.shape + (3, 3), complex)
        a[..., 0, 1] = 1
        a[..., 1, 0] = -1j * omega * v / scale
        a[..., 1, 1] = (v**2 - 1 - 2 * g * (-1j * omega + dv / 2) - v * dg) / scale
        a[..., 1, 2] = -1 / scale
        a[..., 2, 0] = omega**2
        a[..., 2, 1] = 1j * omega * v
        return a, -np.sqrt(g) / scale, v

    def modes(y: float) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        rates, vectors = np.linalg.eig(system(np.array([y]))[0][0])
        return rates, vectors, np.linalg.inv(vectors)

    a, source, v = system(middle)
    before, after = -np.eye(3) / step - a / 2, np.eye(3) / step - a / 2
    rates_l, _, dual_l = modes(x[0])
    rates_r, vec_r, dual_r = modes(x[-1])
    grow_l, grow_r = int(np.argmax(abs(rates_l))), int(np.argmax(abs(rates_r)))
    sound = [i for i in range(3) if i != grow_r]
    out = max(sound, key=lambda i: rates_r[i].imag)
    back = min(sound, key=lambda i: rates_r[i].imag)

    cells = count - 1
    i = np.arange(cells)
    rows, cols, data = [], [], []
    for p in range(3):
        for q in range(3):
            rows += [1 + 3 * i + p] * 2
            cols += [3 * i + q, 3 * (i + 1) + q]
            data += [before[:, p, q], after[:, p, q]]
    for q in range(3):
        rows += [[0], [3 * count - 2], [3 * count - 1]]
        cols += [[q], [3 * cells + q], [3 * cells + q]]
        data += [[dual_l[grow_l, q]], [dual_r[grow_r, q]], [dual_r[back, q]]]
    matrix = sp.csc_matrix(
        (np.concatenate(data), (np.concatenate(rows), np.concatenate(cols))), shape=(3 * count, 3 * count))
    target = np.zeros(3 * count, complex)
    target[3 * cells:] = dual_r[out] * vec_r[0, out]
    adjoint = spla.splu(matrix.T.tocsc()).solve(target)

    # Response to the noise as a function of the time along a trajectory of the environment.
    response = adjoint[1:3 * cells + 1].reshape(cells, 3)[:, 1] * source / step * np.sqrt(abs(v))
    clock = np.concatenate([[0.0], np.cumsum(step / abs((v[1:] + v[:-1]) / 2))])
    times = np.linspace(0, clock[-1], cells)
    response = np.interp(times, clock, response.real) + 1j * np.interp(times, clock, response.imag)
    size, dt = 2**18, times[1]
    nu = omega - 2 * np.pi * np.fft.fftfreq(size, dt)
    weight = 2 * abs(nu) * abs(np.fft.fft(response, size) * dt) ** 2 * 4 * omega / (size * dt)
    positive, negative = float(weight[nu > 0].sum()), float(weight[nu < 0].sum())
    quanta = negative
    if t_env:
        hot = nu != 0
        ratio = abs(nu[hot]) / t_env
        quanta += float((weight[hot] * np.exp(-ratio) / -np.expm1(-ratio)).sum())
    return OutgoingWave(positive - negative, quanta, float(abs(adjoint[3 * count - 1] / vec_r[0, back]) ** 2))


def emitted_quanta(omega: float, gamma: float, *, step: float = 0.001, **kwargs: float) -> float:
    """Occupation without the term from damping at the detector, by linear extrapolation to ``detector = 0``.

    The extrapolation is good for ``omega`` up to 1.25. At higher frequency use a small ``detector`` directly.
    """
    near, far = (outgoing_wave(omega, gamma, detector=f, step=step, **kwargs).quanta for f in (0.1, 0.3))
    return near - (far - near) / 2


def absorption_exponent(gamma: float, xi: float, flow: Callable[[np.ndarray], np.ndarray], start: float,
                        points: int = 20001) -> float:
    """``2 int Gamma dt`` along the incoming short wave of zero frequency, from ``start < 0`` to the horizon.

    Dispersion ``omega = v k + c k sqrt(1 + (k xi)^2 / 4)`` with constant ``c = 1`` and healing length
    ``xi = hbar / (m c)``. On the supersonic side ``(k xi)^2 = 4 (v^2 - 1)``, and the group velocity is
    ``(v^2 - 1) / |v|``. With ``Gamma = gamma k^2`` the exponent is ``(8 gamma / xi^2) int |v| dx``.
    The share of the outgoing wave that the environment supplies on this path is ``1 - exp(-exponent)``.
    """
    if start >= 0:
        raise ValueError("the wave comes from the supersonic side, so start < 0")
    x = np.linspace(start, 0, points)
    return float(8 * gamma / xi**2 * np.trapezoid(abs(flow(x)), x))


def outgoing_temperature(t_env: float, damping: Callable[[np.ndarray], np.ndarray], *,
                         k_max: float = 1e8, points: int = 200001) -> float:
    """Temperature of the outgoing sound at zero frequency, to leading order in the damping.

    Units ``c = kappa = hbar = k_B = 1``. ``damping(k)`` is the amplitude rate in the moving fluid, which has the
    temperature ``t_env``. A wave on its way out has ``dk/dt = -k``. The quanta that enter at ``k`` have the weight
    ``A'(k) exp(-A(k))`` with ``A(k) = 2 int_0^k damping(q)/q dq``, and

        T_out = T_H int_0^infinity A' exp(-A) coth(k / (2 t_env)) dk,    T_H = 1 / (2 pi).

    The damping has to fall faster than ``k`` at small ``k``. The full solution differs by a relative amount of the
    order of ``damping(1)``. The hot limit for ``damping = g k^2`` is ``t_env sqrt(g / pi)`` (Adamek, Busch and
    Parentani, arXiv:1301.3011, Eqs. 40a and 57a).
    """
    if t_env < 0:
        raise ValueError("t_env must be non-negative")
    log_k = np.linspace(np.log(1e-8), np.log(k_max), points)
    k, spacing = np.exp(log_k), log_k[1] - log_k[0]
    rate = 2 * np.asarray(damping(k), float)
    depth = np.concatenate([[0.0], np.cumsum((rate[1:] + rate[:-1]) / 2)]) * spacing
    if depth[-1] < 20:
        raise ValueError("the incoming wave is not absorbed below k_max")
    weight = rate * np.exp(-depth)
    if t_env == 0:
        return float(np.trapezoid(weight, dx=spacing)) / (2 * np.pi)
    return float(np.trapezoid(weight / np.tanh(k / (2 * t_env)), dx=spacing)) / (2 * np.pi)
