"""Horizon entropy from state counting in modular categories.

Numerical companion to ``BHEntropyMicroscopic.lean``, ``HorizonModularWitness.lean``,
``HorizonFixedLevelCount.lean`` and ``HorizonLevelGrowth.lean``.

1. The count of SU(2) singlets gives S = A/(4 G_N) - (3/2) ln(A/(4 G_N)) + c_0.
   The 1/4 is fixed by the choice of the Immirzi parameter.
2. In one fixed category the count has no logarithm. For spin-1/2 punctures the
   -3/2 with a bounded remainder needs a level that grows at least like the
   square root of the number of punctures.
3. A fixed abelian label gives at most one state. The conditions on the horizon
   category exclude abelian categories by definition.
4. Sen's Euclidean calculation gives a logarithm of the opposite sign. Compare
   the two as coefficients of the same logarithm (`sen_disagreement_witness`).
"""

from src.bh_entropy.mtc_state_counting import (
    verlinde_dim_at_horizon,
    su2k_quantum_dimensions,
    su2k_S_matrix,
    fibonacci_S_matrix,
    toric_code_S_matrix,
    ds3_S_matrix,
    log_count_minus_leading,
    su2_log_count_minus_leading,
    mtc_global_dim_squared,
)
from src.bh_entropy.entropy_coefficient import (
    kaul_majumdar_entropy_grid,
    leading_coefficient_vs_immirzi,
    log_correction_zoo,
    sen_disagreement_witness,
)
from src.bh_entropy.horizon_spectrum import (
    HorizonMTCInstance,
    fibonacci_instance,
    ising_instance,
    toric_code_instance,
    ds3_instance,
    su2k_instance,
    category_condition_table,
)

__all__ = [
    # MTC state counting
    "verlinde_dim_at_horizon",
    "su2k_quantum_dimensions",
    "su2k_S_matrix",
    "fibonacci_S_matrix",
    "toric_code_S_matrix",
    "ds3_S_matrix",
    "log_count_minus_leading",
    "su2_log_count_minus_leading",
    "mtc_global_dim_squared",
    # Leading coefficient and logarithm
    "kaul_majumdar_entropy_grid",
    "leading_coefficient_vs_immirzi",
    "log_correction_zoo",
    "sen_disagreement_witness",
    # Categories at the horizon
    "HorizonMTCInstance",
    "fibonacci_instance",
    "ising_instance",
    "toric_code_instance",
    "ds3_instance",
    "su2k_instance",
    "category_condition_table",
]
