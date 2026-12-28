"""The Dirac ``a_4`` coefficients compared with their form in Stelle's basis.

Numerical companion to ``lean/SKEFTHawking/NonlinearDiffInvariance.lean``.

The comparison checks the arithmetic of the change of basis.  It is not a test
of diffeomorphism invariance: every constant combination of ``R²``, ``R_μν²``
and ``R_μνρσ²`` is a scalar density with an invariant action.  Shifted
coefficients fail the comparison because they are not the Dirac values.

Submodules:

- ``variational_check`` — coefficient bundles and the difference at each order
- ``anomaly_hunt`` — the largest difference on a grid of curvature values
"""

from src.diff_invariance.variational_check import (
    EffectiveLagrangianBundle,
    dirac_coefficient_bundle,
    perturbed_coefficient_bundle,
    pathB_residual_at_order,
    diff_invariant_at_order,
    diff_invariant_order_by_order,
)
from src.diff_invariance.anomaly_hunt import (
    parameter_grid_scan_a4,
    anomaly_hunt_dirac_passes,
    anomaly_hunt_perturbed_fails,
    max_residual_over_grid,
)

__all__ = [
    "EffectiveLagrangianBundle",
    "dirac_coefficient_bundle",
    "perturbed_coefficient_bundle",
    "pathB_residual_at_order",
    "diff_invariant_at_order",
    "diff_invariant_order_by_order",
    "parameter_grid_scan_a4",
    "anomaly_hunt_dirac_passes",
    "anomaly_hunt_perturbed_fails",
    "max_residual_over_grid",
]
