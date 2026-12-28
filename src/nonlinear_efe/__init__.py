"""Static limit of the emergent field equation and bookkeeping of ``α_ADW``.

Numerical companion to ``lean/SKEFTHawking/StaticSource.lean`` and
``lean/SKEFTHawking/NonlinearEFE.lean``.

The linearized field equation has one coupling for every component of the
metric.  A static source therefore gives equal spatial and temporal
potentials, so the post-Newtonian parameter ``γ`` is 1 for every nonzero
``α_ADW``, and the field depends on the coupling and the density only through
their product.

Submodules:

- ``static_source`` — the static solution and ``γ``
- ``efe_solver`` — ``8πG ρ (α − 1)``, the difference of two source terms, and
  curvature invariants of three backgrounds
- ``T_emerg_vs_matter`` — the sources ``αρ`` and ``ρ`` compared
"""

from src.nonlinear_efe.efe_solver import (
    BackgroundCurvature,
    schwarzschild_horizon_background,
    de_sitter_background,
    flrw_radiation_background,
    efe_residual_at_background,
    efe_residual_scan_over_alpha,
    efe_residual_at_dirac_balanced,
)
from src.nonlinear_efe.T_emerg_vs_matter import (
    StressEnergyComparison,
    compare_emergent_vs_matter,
    deviation_channel,
    deviation_detectable_at_floor,
)
from src.nonlinear_efe.static_source import (
    static_perturbation,
    ppn_gamma,
)

__all__ = [
    "BackgroundCurvature",
    "schwarzschild_horizon_background",
    "de_sitter_background",
    "flrw_radiation_background",
    "efe_residual_at_background",
    "efe_residual_scan_over_alpha",
    "efe_residual_at_dirac_balanced",
    "StressEnergyComparison",
    "compare_emergent_vs_matter",
    "deviation_channel",
    "deviation_detectable_at_floor",
    "static_perturbation",
    "ppn_gamma",
]
