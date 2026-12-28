"""Order of the transition in the leading-order potential.

The potential has a first-order transition for `E > 0` and a continuous one
for `E = 0`. It does not contain the crossover that the lattice finds.
"""

from __future__ import annotations

import numpy as np


def is_first_order_ew(E):
    """The leading-order potential has a barrier, `E > 0`.

    Lean: EWPhaseTransition.IsFirstOrderEW
    """
    return float(E) > 0.0


def is_continuous_ew(E):
    """The leading-order potential has no barrier, `E = 0`.

    Lean: EWPhaseTransition.IsCrossoverEW
    """
    return float(E) == 0.0


def transition_order_grid(E_range, threshold=0.0):
    """Boolean grid: first-order vs continuous over a range of E values.

    Returns array `True` where `E > threshold` (first-order).

    Parameters
    ----------
    E_range : np.ndarray
        Cubic-coefficient values to scan.
    threshold : float
        First-order threshold (default 0.0).

    Returns
    -------
    np.ndarray of bool
        ``True`` for first-order, ``False`` otherwise.
    """
    E_arr = np.asarray(E_range, dtype=float)
    return E_arr > threshold
