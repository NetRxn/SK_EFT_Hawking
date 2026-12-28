"""Higgs and top masses from top-quark condensation, and Hill's extended bound state.

Minimal model: the Higgs boson is a pointlike top-antitop state. Its Yukawa and quartic couplings
diverge at the cutoff Λ, and their running fixes m_t and m_H for a given Λ.

Extended bound state: the pair has an internal wave function ϕ(r) in the Yukawa potential of a
gluon-like boson of mass M₀. The mass parameter |μ| and the Yukawa coupling g_Y are inputs, and M₀
is the output.

References:
- Bardeen, Hill, Lindner, PRD 41, 1647 (1990), as tabulated in the next reference
- Cvetič, Rev. Mod. Phys. 71, 513 (1999), hep-ph/9702381
- Hill, arXiv:2503.21518 (2025)
"""

from __future__ import annotations

from functools import lru_cache

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from src.core.constants import EW_PARAMS, TOP_CONDENSATION
from src.core.formulas import (
    one_loop_gauge_couplings_sq,
    one_loop_top_higgs_running,
    pagels_stokar_vev_sq,
    quark_loop_couplings_sq,
)

_V = EW_PARAMS["V_EW_GEV"]
_M_Z = EW_PARAMS["M_Z_GEV"]
_G_SQ_MZ = tuple(TOP_CONDENSATION[k] for k in ("G1_SQ_MZ", "G2_SQ_MZ", "G3_SQ_MZ"))
# Quartic over Yukawa squared where only the terms without gauge couplings count
_UV_RATIO = (np.sqrt(65.0) - 1.0) / 8.0
# Beyond this radius, in units of 1/M₀, the potential e^(-2r)/r is below 1e-11
_R_MAX = 12.0


def quark_loop_masses(lambda_uv: float) -> tuple[float, float]:
    """(m_t, m_H) in GeV of the minimal model when only the top loop runs the couplings."""
    if lambda_uv < 5e3:
        raise ValueError("The cutoff must be at least 5 TeV.")
    m_t = brentq(lambda m: pagels_stokar_vev_sq(3, m, lambda_uv) - _V ** 2,
                 1.0, lambda_uv / np.e, xtol=1e-8)
    m_h = brentq(lambda m: m - _V * np.sqrt(quark_loop_couplings_sq(m, lambda_uv)[1]),
                 1.0, lambda_uv / np.e, xtol=1e-8)
    return float(m_t), float(m_h)


def compositeness_masses(lambda_uv: float, g_sq_mz: tuple = _G_SQ_MZ) -> tuple[float, float]:
    """(m_t, m_H) in GeV of the minimal model with one-loop Standard Model running.

    The Yukawa and quartic couplings are infinite at lambda_uv. Their ratio starts at the value
    that the running from an infinite coupling is drawn to, so the masses do not depend on it.
    Each mass is evaluated at its own scale.
    """
    if lambda_uv < 5e3:
        raise ValueError("The cutoff must be at least 5 TeV.")

    def rhs(t, y):
        inv_y_sq, ratio = y
        y_sq = 1.0 / inv_y_sq
        d_y, d_lam = one_loop_top_higgs_running(
            y_sq, ratio * y_sq, one_loop_gauge_couplings_sq(np.exp(t), g_sq_mz, _M_Z))
        return [-d_y * inv_y_sq ** 2, (d_lam - ratio * d_y) * inv_y_sq]

    run = solve_ivp(rhs, [np.log(lambda_uv), np.log(100.0)], [1e-6, _UV_RATIO],
                    method="LSODA", rtol=1e-9, atol=1e-12, dense_output=True)
    if not run.success:
        raise RuntimeError(run.message)

    def y_sq(m):
        return 1.0 / run.sol(np.log(m))[0]

    def lam(m):
        return run.sol(np.log(m))[1] * y_sq(m)

    hi = 0.5 * lambda_uv
    m_t = brentq(lambda m: _V * np.sqrt(y_sq(m) / 2.0) - m, 100.0, hi)
    m_h = brentq(lambda m: _V * np.sqrt(lam(m)) - m, 100.0, hi)
    return float(m_t), float(m_h)


def _wave_function(c: float, mu: float):
    """u = rϕ with u″ = (μ² − c e^(−2r)/r) u and u(0) = 0, for M₀ = 1."""
    r0 = 1e-8
    return solve_ivp(lambda r, y: [y[1], (mu ** 2 - c * np.exp(-2.0 * r) / r) * y[0]],
                     [r0, _R_MAX], [r0, 1.0 - c * r0], rtol=1e-10, atol=1e-13, dense_output=True)


@lru_cache(maxsize=256)
def bilocal_coupling(mu_over_m0: float) -> float:
    """g₀²N_c/8π² at which Hill's bound-state equation has the eigenvalue −|μ|² (Eq. 115)."""
    if not 0 <= mu_over_m0 <= 0.3:
        raise ValueError("The ratio |mu|/M0 must lie between 0 and 0.3.")

    def mismatch(c):
        u, du = _wave_function(c, mu_over_m0).y[:, -1]
        return du + mu_over_m0 * u

    return float(brentq(mismatch, 3.0, 5.0, xtol=1e-11) / np.pi)


def bilocal_excess(mu_over_m0: float) -> float:
    """(g₀² − g_c²)/g_c² at the ratio |μ|/M₀."""
    return bilocal_coupling(mu_over_m0) / bilocal_coupling(0.0) - 1.0


def bilocal_yukawa(mu_over_m0: float, n_c: int = 3) -> float:
    """Yukawa coupling of the normalized bound state (Hill, Eq. 117)."""
    if mu_over_m0 <= 0:
        raise ValueError("A normalizable state needs |mu| > 0.")
    c = np.pi * bilocal_coupling(mu_over_m0)
    sol = _wave_function(c, mu_over_m0).sol
    # Gauss-Legendre nodes on (0, R_MAX); outside, u falls as exp(-|mu| r)
    x, w = np.polynomial.legendre.leggauss(400)
    r, w = 0.5 * _R_MAX * (x + 1.0), 0.5 * _R_MAX * w
    u = sol(r)[0]
    norm = 4.0 * np.pi * (np.sum(w * u ** 2) + sol(_R_MAX)[0] ** 2 / (2.0 * mu_over_m0))
    overlap = 4.0 * np.pi * np.sum(w * u * np.exp(-2.0 * r)) / np.sqrt(norm)
    jacobian = 16.0
    return float(np.sqrt(n_c * jacobian / 2.0) * c / n_c * overlap)


def bilocal_scale(g_y: float = 1.0, mu: float = EW_PARAMS["M_H_GEV"] / np.sqrt(2.0)) -> float:
    """Mass M₀ [GeV] of the binding boson for the inputs g_Y and |μ| = m_H/√2.

    g_Y is the coupling of the bound state at the scale M₀. Hill takes g_Y ≈ 1. The running
    Yukawa coupling of the Standard Model is smaller there, which raises M₀.
    """
    if not 0.1 <= g_y <= 2.5:
        raise ValueError("The Yukawa coupling must lie between 0.1 and 2.5.")
    ratio = brentq(lambda x: bilocal_yukawa(x) - g_y, 1e-4, 0.1, xtol=1e-10)
    return float(mu / ratio)


def higgs_mass_from_vanishing_quartic(m0: float, m_t: float = EW_PARAMS["M_TOP_GEV"],
                                      g_sq_mz: tuple = _G_SQ_MZ) -> float:
    """m_H [GeV] at one loop when the quartic coupling vanishes at m0.

    The Yukawa coupling starts from √2 m_t/v at m_t, and v is held fixed. The result is
    λ^(1/2) v at the scale m_H. Pass the running top mass of about 163 GeV. With the pole mass
    the Yukawa coupling, and so the result, is too large. Corrections beyond one loop are not
    included.
    """
    if m0 < 1e3 or not 110 <= m_t <= 200:
        raise ValueError("M0 must be at least 1 TeV and m_t between 110 and 200 GeV.")

    def gauge(t):
        return one_loop_gauge_couplings_sq(np.exp(t), g_sq_mz, _M_Z)

    def d_y(t, y):
        return [one_loop_top_higgs_running(y[0], 0.0, gauge(t))[0]]

    t_top, t_uv, t_low = np.log(m_t), np.log(m0), np.log(40.0)
    start = [2.0 * m_t ** 2 / _V ** 2]
    up = solve_ivp(d_y, [t_top, t_uv], start, rtol=1e-9, dense_output=True).sol
    down = solve_ivp(d_y, [t_top, t_low], start, rtol=1e-9, dense_output=True).sol

    def d_lam(t, lam):
        y_sq = (up if t >= t_top else down)(t)[0]
        return [one_loop_top_higgs_running(y_sq, lam[0], gauge(t))[1]]

    lam = solve_ivp(d_lam, [t_uv, t_low], [0.0], rtol=1e-9, atol=1e-12, dense_output=True).sol
    return float(brentq(lambda m: _V * np.sqrt(max(lam(np.log(m))[0], 0.0)) - m,
                        40.0, 0.99 * m0))
