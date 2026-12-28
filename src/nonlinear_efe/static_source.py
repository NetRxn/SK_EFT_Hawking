"""Field of static dust in the linearized theory.

Mirrors ``lean/SKEFTHawking/StaticSource.lean``.
"""

from __future__ import annotations

import numpy as np

from src.core.formulas import static_dust_potential


def static_perturbation(G: float, rho: float, k_sq: float) -> np.ndarray:
    """The solution ``h_μν = (8πGρ/k²) δ_μν`` at spatial wave number squared ``k_sq``.

    Lean: StaticSource.solvesStatic_iff
    """
    return static_dust_potential(G, rho, k_sq) * np.eye(4)


def ppn_gamma(h: np.ndarray) -> float:
    """Ratio ``h_11 / h_00`` of the spatial to the temporal potential.

    Lean: StaticSource.gamma_eq_one
    """
    return float(h[1, 1] / h[0, 0])
