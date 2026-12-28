"""Phase 6c Wave 1 — Strong-CP ↔ Topological Dark Energy bridge.

Python mirror of `lean/SKEFTHawking/StrongCPTopologicalDE.lean`.

Subpackage scope:
- `zhitnitsky_eval`: the topological density `c_H² (8π/3) Λ_QCD^6 / M_P^2`, its
  bare scale, and the coefficient that the observed density needs.
- `combined_de_consistency`: adding a positive q-theory density to the bare scale
  exceeds the bare scale.

Cross-references:
- `lean/SKEFTHawking/Z16AnomalyComputation.lean`: Z16 anomaly cancellation.
- `lean/SKEFTHawking/ModularInvarianceConstraint.lean`: framing anomaly
  c₋ ≡ 0 mod 24.

Primary references:
- Van Waerbeke-Zhitnitsky, arXiv:2506.14182 (2025): QCD topological DE.
- Klinkhamer-Volovik, JETP Lett. 91 (2010): q-theory DE.
- Pendlebury et al., PRD 92 (2015): neutron EDM bound on θ.
- Lit-Search/Phase-5z/Post-SK-EFT Research Program Strategy.md §6 (6c.1).
"""

from .zhitnitsky_eval import (
    LAMBDA_QCD_GEV,
    PLANCK_MASS_GEV,
    QUARK_MASS_COEFFICIENT,
    NEUTRON_EDM_BOUND,
    RHO_DE_OBSERVED_EV4,
    ThetaVacuum,
    coefficient_for_observed_density,
    topological_de_eV4,
    zhitnitsky_de_eV4,
    zhitnitsky_within_three_orders_of_observation,
)
from .combined_de_consistency import (
    H_BothActiveGivesInconsistency,
    combined_zhitnitsky_qtheory_exceeds_observation,
)

__all__ = [
    "LAMBDA_QCD_GEV",
    "PLANCK_MASS_GEV",
    "QUARK_MASS_COEFFICIENT",
    "NEUTRON_EDM_BOUND",
    "RHO_DE_OBSERVED_EV4",
    "ThetaVacuum",
    "coefficient_for_observed_density",
    "topological_de_eV4",
    "zhitnitsky_de_eV4",
    "zhitnitsky_within_three_orders_of_observation",
    "H_BothActiveGivesInconsistency",
    "combined_zhitnitsky_qtheory_exceeds_observation",
]
