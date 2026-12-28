"""Phase 5z Waves 1 + 1b: Scalar-rung interpretation of the Higgs bilinear.

Numerical companions to ``lean/SKEFTHawking/ScalarRungInterpretation.lean``
(Wave 1) and ``lean/SKEFTHawking/BHLGaugeEmbedding.lean`` (Wave 1b).
Closed formulas are imported from ``src.core.formulas``. This package adds
parameter scans, the Anderson-Higgs mass-matrix wrapper, and the numerical
solutions for top-quark condensation: the running couplings and Hill's
bound-state equation (``bhl_embedding``). The latter are not formalized.
"""

from src.scalar_rung.higgs_prediction import (
    higgs_mass_scan,
    quantitative_match_grid,
    required_excess_coupling,
)
from src.scalar_rung.ew_mass_matrix import (
    anderson_higgs_w_z_masses,
    cos_theta_w_consistency,
)
from src.scalar_rung.bhl_embedding import (
    bilocal_coupling,
    bilocal_excess,
    bilocal_scale,
    bilocal_yukawa,
    compositeness_masses,
    higgs_mass_from_vanishing_quartic,
    quark_loop_masses,
)

__all__ = [
    "higgs_mass_scan",
    "quantitative_match_grid",
    "required_excess_coupling",
    "anderson_higgs_w_z_masses",
    "cos_theta_w_consistency",
    "bilocal_coupling",
    "bilocal_excess",
    "bilocal_scale",
    "bilocal_yukawa",
    "compositeness_masses",
    "higgs_mass_from_vanishing_quartic",
    "quark_loop_masses",
]
