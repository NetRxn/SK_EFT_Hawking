"""Strength condition for electroweak baryogenesis.

Sphalerons have to be slow after the bubble walls pass, or they remove the
baryon number again. The condition is `v/T > threshold` after the
transition, with `v/T = 2E/(3 lambda)` in the leading-order potential.
A transition happens only for `2E^2 < 9 lambda c_T`. Otherwise the broken
phase has the lowest free energy at every temperature.
"""

from __future__ import annotations

from src.core.constants import EWBG_PARAMS
from src.core.formulas import ew_transition_strength


def sphaleron_decoupling_threshold():
    """Lower bound on `v/T` after the transition: 1.0.

    Published values are between about 1.0 and 1.3 (Cohen, Kaplan and
    Nelson 1993; Quiros, hep-ph/9901312).
    """
    return EWBG_PARAMS['SPHALERON_DECOUPLING_THRESHOLD']


def is_baryogenesis_viable(E, mu_sq, lam, c_T, threshold=None):
    """A first-order transition happens and is strong enough.

    Lean: EWPhaseTransition.IsBaryogenesisViable

    Parameters
    ----------
    E : float
        Cubic coefficient.
    mu_sq, lam, c_T : float
        Other potential parameters. The strength depends only on `E` and
        `lam`. The existence of the transition also depends on `c_T`.
    threshold : float, optional
        Lower bound on v/T, default 1.0.

    Returns
    -------
    bool
        True if `E > 0`, `2E^2 < 9 lam c_T` and `2E/(3 lam) > threshold`.
    """
    if mu_sq <= 0 or c_T <= 0:
        raise ValueError("mu_sq and c_T must be positive.")
    if threshold is None:
        threshold = sphaleron_decoupling_threshold()
    return (E > 0 and 2.0 * E ** 2 < 9.0 * lam * c_T
            and ew_transition_strength(E, lam) > threshold)
