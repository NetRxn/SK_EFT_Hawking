"""MTC state counting at the horizon — Verlinde-formula numerics.

Wraps ``src.core.formulas.verlinde_dim_horizon`` with concrete SU(2)_k
modular-data builders and per-MTC global-dimension lookups.

Lean: `BHEntropyMicroscopic.verlindeEntropy_SU2k` (opaque at Lean level;
        defined numerically here for cross-validation).
Source: Verlinde, Nucl. Phys. B 300, 360 (1988); Kaul SIGMA 8, 005 (2012),
        arXiv:1201.6102 §3-4.
"""

from __future__ import annotations

from itertools import permutations

import numpy as np

from src.core.constants import BH_ENTROPY_PARAMS
from src.core.formulas import verlinde_dim_horizon


def su2k_quantum_dimensions(k: int) -> np.ndarray:
    """Quantum dimensions d_j for SU(2)_k simple objects j = 0, ..., k.

        d_j = sin((j+1) π/(k+2)) / sin(π/(k+2))    = [j+1]_q

    where labels j ∈ {0, 1, ..., k} correspond to spin j/2 simple objects.

    Parameters
    ----------
    k : int
        Chern-Simons level (k ≥ 1).

    Returns
    -------
    np.ndarray
        Array of length k+1 with d_j entries.
    """
    if k < 1:
        raise ValueError(f"SU(2)_k requires k >= 1 (got {k})")
    j = np.arange(k + 1)
    denom = np.sin(np.pi / (k + 2))
    numer = np.sin((j + 1) * np.pi / (k + 2))
    return numer / denom


def su2k_S_matrix(k: int) -> np.ndarray:
    """Modular S-matrix for SU(2)_k.

        S_{ij} = sqrt(2/(k+2)) · sin((i+1)(j+1)π/(k+2))

    where i, j ∈ {0, ..., k}. This is the standard normalization yielding
    a unitary (real symmetric) S-matrix.

    Parameters
    ----------
    k : int
        Chern-Simons level.

    Returns
    -------
    np.ndarray
        (k+1) × (k+1) S-matrix.
    """
    if k < 1:
        raise ValueError(f"SU(2)_k requires k >= 1 (got {k})")
    n = k + 1
    i, j = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
    pref = np.sqrt(2.0 / (k + 2))
    return pref * np.sin((i + 1) * (j + 1) * np.pi / (k + 2))


def verlinde_dim_at_horizon(k: int, p: int, labels) -> float:
    """Verlinde-counted Hilbert-space dim at horizon S² with `p` punctures.

        dim H_{S²; a_1, ..., a_p} = Σ_c [ Π_i S_{a_i,c} ] / S_{0,c}^{p-2}

    Parameters
    ----------
    k : int
        SU(2)_k level.
    p : int
        Number of punctures.
    labels : sequence of int
        Length-p sequence of simple-object indices.

    Returns
    -------
    float
        Verlinde state count at the horizon.
    """
    S = su2k_S_matrix(k)
    return float(verlinde_dim_horizon(p, S, list(labels), vacuum_index=0))


def fibonacci_S_matrix() -> np.ndarray:
    """S-matrix of the Fibonacci category, order {1, tau}."""
    phi = (1.0 + np.sqrt(5.0)) / 2.0
    return np.array([[1.0, phi], [phi, -1.0]]) / np.sqrt(2.0 + phi)


def toric_code_S_matrix() -> np.ndarray:
    """S-matrix of the toric code, order {1, e, m, em}."""
    return np.array([[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]) / 2.0


def ds3_S_matrix() -> np.ndarray:
    """S-matrix of the Drinfeld double of S_3, computed from the group.

    The objects are pairs of a conjugacy class with representative a and an
    irreducible character of the centralizer Z(a), and

        S = 1/(|Z(a)| |Z(b)|) sum_g conj(chi(g b g^-1)) conj(psi(g^-1 a g)),

    where g runs over the elements for which a commutes with g b g^-1. The order
    of the objects gives the dimensions (1, 1, 2, 3, 3, 2, 2, 2).
    """
    group = list(permutations(range(3)))
    e, swap, cycle = (0, 1, 2), (1, 0, 2), (1, 2, 0)

    def mul(g, h):
        return tuple(g[h[i]] for i in range(3))

    def inv(g):
        return tuple(g.index(i) for i in range(3))

    def fixed(g):
        return sum(g[i] == i for i in range(3))

    sign = {g: (1 if fixed(g) != 1 else -1) for g in group}
    power = {e: 0, cycle: 1, mul(cycle, cycle): 2}
    omega = np.exp(2j * np.pi / 3.0)
    objects = [
        (e, lambda g: 1),
        (e, lambda g: sign[g]),
        (e, lambda g: fixed(g) - 1),
        (swap, lambda g: 1),
        (swap, lambda g: 1 if g == e else -1),
        (cycle, lambda g: 1),
        (cycle, lambda g: omega ** power[g]),
        (cycle, lambda g: omega ** (2 * power[g])),
    ]

    def centralizer_order(a):
        return sum(mul(a, g) == mul(g, a) for g in group)

    S = np.zeros((8, 8), dtype=complex)
    for i, (a, chi) in enumerate(objects):
        for j, (b, psi) in enumerate(objects):
            for g in group:
                moved = mul(mul(g, b), inv(g))
                if mul(a, moved) == mul(moved, a):
                    S[i, j] += np.conj(chi(moved)) * np.conj(psi(mul(mul(inv(g), a), g)))
            S[i, j] /= centralizer_order(a) * centralizer_order(b)
    return S.real


def log_count_minus_leading(S: np.ndarray, label: int, p: int) -> float:
    """ln N - p ln d for p punctures with the same label on the sphere.

    N = sum_c S_0c^2 (S_ac / S_0c)^p is the Verlinde count and d = S_a0 / S_00.
    The powers are taken relative to d, so p can be large.

    Parameters
    ----------
    S : np.ndarray
        Real S-matrix with the unit object first.
    label : int
        Index of the object at every puncture.
    p : int
        Number of punctures. The count has to be nonzero.

    Returns
    -------
    float
        The part of ln N that is not linear in p.
    """
    ratio = (S[label] / S[0]) / (S[label, 0] / S[0, 0])
    return float(np.log(np.sum(S[0] ** 2 * ratio ** p)))


def su2_log_count_minus_leading(k: int, p: int) -> float:
    """ln N - p ln d for p spin-1/2 punctures at level k, with d = 2 cos(pi/(k+2)) and p even.

    Lean: HorizonLevelGrowth.spinHalfCount_eq
    """
    theta = np.arange(1, k + 2) * np.pi / (k + 2)
    ratio = np.cos(theta) / np.cos(theta[0])
    return float(np.log(np.sum(2.0 / (k + 2) * np.sin(theta) ** 2 * ratio ** p)))


def mtc_global_dim_squared(mtc_name: str) -> float:
    """Total quantum dimension squared D² for a named MTC.

    Parameters
    ----------
    mtc_name : str
        One of {'Fibonacci', 'Ising', 'ToricCode', 'DS3'}.

    Returns
    -------
    float
        D² = Σ_a d_a².
    """
    table = {
        "Fibonacci": BH_ENTROPY_PARAMS["FIBONACCI_GLOBAL_DIM_SQ"],
        "Ising": BH_ENTROPY_PARAMS["ISING_GLOBAL_DIM_SQ"],
        "ToricCode": BH_ENTROPY_PARAMS["TORIC_CODE_GLOBAL_DIM_SQ"],
        "DS3": BH_ENTROPY_PARAMS["DS3_GLOBAL_DIM_SQ"],
    }
    if mtc_name not in table:
        raise KeyError(
            f"Unknown MTC: {mtc_name!r}; expected one of {list(table)}"
        )
    return float(table[mtc_name])
