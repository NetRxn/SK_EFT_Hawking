"""Modular categories as candidates for the horizon.

For each category: quantum dimensions, central charge, and the conditions that
``H_HorizonBoundaryCondition`` puts on the category, computed from the S-matrix.

Lean cross-references:
- `BHEntropyMicroscopic.HorizonMTCBC` (data carrier)
- `BHEntropyMicroscopic.H_HorizonBoundaryCondition` (the conditions)
- `HorizonModularWitness.su2k_kaulMajumdar_horizonBC` (SU(2)_k, k >= 2, meets them)
"""

from __future__ import annotations

from dataclasses import dataclass, field

from src.core.constants import BH_ENTROPY_PARAMS
from src.core.formulas import horizon_category_conditions, mtc_area_law_kappa
from src.bh_entropy.mtc_state_counting import (
    ds3_S_matrix,
    fibonacci_S_matrix,
    su2k_S_matrix,
    toric_code_S_matrix,
)


@dataclass(frozen=True)
class HorizonMTCInstance:
    """A modular category at the horizon."""

    name: str
    num_objects: int
    log_d_max: float
    global_dim_squared: float
    c_minus: float
    quantum_dimensions: tuple
    is_abelian: bool
    conditions: dict = field(default_factory=dict)


def fibonacci_instance() -> HorizonMTCInstance:
    """Fibonacci MTC instance: 2 anyons {1, τ}, d = {1, φ}, D² = 1 + φ²."""
    inst = HorizonMTCInstance(
        name="Fibonacci",
        num_objects=2,
        log_d_max=BH_ENTROPY_PARAMS["FIBONACCI_LOG_D_MAX"],
        global_dim_squared=BH_ENTROPY_PARAMS["FIBONACCI_GLOBAL_DIM_SQ"],
        c_minus=14 / 5,
        quantum_dimensions=(1.0, BH_ENTROPY_PARAMS["FIBONACCI_PHI"]),
        is_abelian=False,
        conditions=horizon_category_conditions(fibonacci_S_matrix(), 14 / 5),
    )
    return inst


def ising_instance() -> HorizonMTCInstance:
    """Ising MTC instance: 3 anyons {1, σ, ψ}, d = {1, √2, 1}, D² = 4."""
    return HorizonMTCInstance(
        name="Ising",
        num_objects=3,
        log_d_max=BH_ENTROPY_PARAMS["ISING_LOG_D_MAX"],
        global_dim_squared=BH_ENTROPY_PARAMS["ISING_GLOBAL_DIM_SQ"],
        c_minus=BH_ENTROPY_PARAMS["ISING_EDGE_C_MOD8"],
        quantum_dimensions=(1.0, BH_ENTROPY_PARAMS["ISING_D_SIGMA"], 1.0),
        is_abelian=False,
        conditions=horizon_category_conditions(
            su2k_S_matrix(2), BH_ENTROPY_PARAMS["ISING_EDGE_C_MOD8"]),
    )


def toric_code_instance() -> HorizonMTCInstance:
    """Toric code D(Z_2): 4 anyons {1, e, m, ψ}, d = (1,1,1,1), D² = 4."""
    return HorizonMTCInstance(
        name="ToricCode",
        num_objects=4,
        log_d_max=BH_ENTROPY_PARAMS["TORIC_CODE_LOG_D_MAX"],
        global_dim_squared=BH_ENTROPY_PARAMS["TORIC_CODE_GLOBAL_DIM_SQ"],
        c_minus=0.0,
        quantum_dimensions=(1.0, 1.0, 1.0, 1.0),
        is_abelian=True,
        conditions=horizon_category_conditions(toric_code_S_matrix(), 0.0),
    )


def ds3_instance() -> HorizonMTCInstance:
    """D(S₃): 8 non-abelian anyons; d = (1,1,2,3,3,2,2,2); D² = 36."""
    return HorizonMTCInstance(
        name="DS3",
        num_objects=8,
        log_d_max=BH_ENTROPY_PARAMS["DS3_LOG_D_MAX"],
        global_dim_squared=BH_ENTROPY_PARAMS["DS3_GLOBAL_DIM_SQ"],
        c_minus=0.0,
        quantum_dimensions=(1.0, 1.0, 2.0, 3.0, 3.0, 2.0, 2.0, 2.0),
        is_abelian=False,
        conditions=horizon_category_conditions(ds3_S_matrix(), 0.0),
    )


def su2k_instance(k: int) -> HorizonMTCInstance:
    """SU(2)_k MTC instance for level k.

    Quantum dims d_j = sin((2j+1)π/(k+2)) / sin(π/(k+2)), j = 0, ..., k.
    log d_max = log(d_{floor(k/2)}) (the largest quantum dim is at j ≈ k/2).
    """
    import numpy as np

    if k < 1:
        raise ValueError(f"SU(2)_k requires k >= 1 (got {k})")
    j = np.arange(k + 1)
    denom = np.sin(np.pi / (k + 2))
    d = np.sin((j + 1) * np.pi / (k + 2)) / denom
    d_max = float(np.max(d))
    log_d_max = float(np.log(d_max))
    D2 = float(np.sum(d ** 2))
    is_abelian = bool(k == 1)  # k=1 has only j=0, j=1/2 with d=1 each
    quantum_dims = tuple(float(x) for x in d)
    return HorizonMTCInstance(
        name=f"SU(2)_{k}",
        num_objects=k + 1,
        log_d_max=log_d_max,
        global_dim_squared=D2,
        c_minus=float(3 * k / (k + 2)),
        quantum_dimensions=quantum_dims,
        is_abelian=is_abelian,
        conditions=horizon_category_conditions(su2k_S_matrix(k), 3 * k / (k + 2)),
    )


def category_condition_table() -> dict:
    """Conditions on the category for the named examples and SU(2)_k.

    Returns
    -------
    dict
        {name: {nonabelian, nondegenerate, eight_divides_c_minus, log_d_max, kappa}}.
    """
    instances = [fibonacci_instance(), ising_instance(), toric_code_instance(), ds3_instance()]
    instances += [su2k_instance(k) for k in (2, 3, 4, 10)]
    return {
        inst.name: {
            **inst.conditions,
            "log_d_max": inst.log_d_max,
            "kappa": mtc_area_law_kappa(inst.log_d_max),
        }
        for inst in instances
    }
