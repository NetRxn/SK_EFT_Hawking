"""Tests of flat expansion histories against the DESI DR2 distances.

An expansion history enters as `E(z)`, the expansion rate up to a constant factor. The
factor and the sound horizon are fitted together as one scale, so only the shape is tested.
"""

from collections.abc import Callable
from math import sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar

from src.core.constants import DESI_DR2_BAO


def measured_distance_ratios() -> list[tuple[float, float, float]]:
    """`(z, D_M/D_H, standard error)` for each anisotropic DESI DR2 measurement."""
    rows = []
    for z, dm, dm_err, dh, dh_err, corr in DESI_DR2_BAO['anisotropic']:
        a, b = dm_err / dm, dh_err / dh
        rows.append((z, dm / dh, dm / dh * sqrt(a * a + b * b - 2 * corr * a * b)))
    return rows


def matter_rate(z: float) -> float:
    """Expansion rate of a universe filled with matter, or with a vacuum that dilutes like it."""
    return (1.0 + z) ** 1.5


def lcdm_rate(omega_m: float) -> Callable[[float], float]:
    """Expansion rate of the flat LambdaCDM model with matter fraction `omega_m`."""
    return lambda z: sqrt(omega_m * (1.0 + z) ** 3 + 1.0 - omega_m)


def bao_chi_squared(rate: Callable[[float], float]) -> float:
    """Chi-squared against the 13 DESI DR2 values, at the best single distance scale.

    Every distance is linear in the scale, so the best scale is a weighted mean.
    """
    def comoving(z: float) -> float:
        return quad(lambda x: 1.0 / rate(x), 0.0, z)[0]

    top = bottom = data = 0.0
    for z, dv, err in DESI_DR2_BAO['isotropic']:
        model = (z * comoving(z) ** 2 / rate(z)) ** (1.0 / 3.0)
        top, bottom, data = (top + model * dv / err**2, bottom + model**2 / err**2,
                             data + (dv / err) ** 2)
    for z, dm, dm_err, dh, dh_err, corr in DESI_DR2_BAO['anisotropic']:
        off = corr * dm_err * dh_err
        weight = np.linalg.inv([[dm_err**2, off], [off, dh_err**2]])
        model, value = np.array([comoving(z), 1.0 / rate(z)]), np.array([dm, dh])
        top, bottom, data = (top + model @ weight @ value, bottom + model @ weight @ model,
                             data + value @ weight @ value)
    return float(data - top**2 / bottom)


def best_lcdm() -> tuple[float, float]:
    """`(omega_m, chi-squared)` of the flat LambdaCDM fit to the same values."""
    fit = minimize_scalar(lambda m: bao_chi_squared(lcdm_rate(m)), bounds=(0.05, 0.95),
                          method='bounded', options={'xatol': 1e-6})
    return float(fit.x), float(fit.fun)
