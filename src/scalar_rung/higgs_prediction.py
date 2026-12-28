"""Higgs mass from the mean-field gap equation of a four-fermion coupling.

The model has a critical coupling. Above it the scalar mass is m_H = 2m, with m the dynamical
fermion mass, and the excess (G − G_c)/G_c fixes m/Λ. ``required_excess_coupling`` gives the excess
at which a chosen Higgs mass comes out, which measures how finely the coupling is tuned.
"""

from __future__ import annotations

import numpy as np

from src.core.constants import EW_PARAMS
from src.core.formulas import (
    higgs_mass_from_gap,
    njl_excess_coupling,
    scalar_rung_quantitative_match,
)


def required_excess_coupling(lambda_uv, m_h: float = None):
    """Excess (G − G_c)/G_c at which m_H = 2m has the value ``m_h``.

    Parameters
    ----------
    lambda_uv : float or np.ndarray
        Cutoff [GeV].
    m_h : float, optional
        Scalar mass [GeV], default ``EW.M_H_GEV``.
    """
    if m_h is None:
        m_h = EW_PARAMS["M_H_GEV"]
    return njl_excess_coupling(m_h / 2.0, lambda_uv)


def higgs_mass_scan(lambda_uv_range: np.ndarray, excess_range: np.ndarray) -> np.ndarray:
    """m_H [GeV] on the grid (Λ, (G − G_c)/G_c), with shape (len(Λ), len(excess))."""
    return np.array([[higgs_mass_from_gap(e, lam) for e in excess_range]
                     for lam in lambda_uv_range])


def quantitative_match_grid(
    lambda_uv_range: np.ndarray,
    excess_range: np.ndarray,
    m_H_obs: float = None,
    tolerance: float = None,
) -> np.ndarray:
    """Cells of ``higgs_mass_scan`` whose m_H is within ``tolerance`` of ``m_H_obs``.

    Defaults are ``EW.M_H_GEV`` and ``EW.M_H_MATCH_TOLERANCE``.
    """
    if m_H_obs is None:
        m_H_obs = EW_PARAMS["M_H_GEV"]
    if tolerance is None:
        tolerance = EW_PARAMS["M_H_MATCH_TOLERANCE"]
    masses = higgs_mass_scan(lambda_uv_range, excess_range)
    return np.vectorize(lambda m: bool(scalar_rung_quantitative_match(m, m_H_obs, tolerance)),
                        otypes=[bool])(masses)
