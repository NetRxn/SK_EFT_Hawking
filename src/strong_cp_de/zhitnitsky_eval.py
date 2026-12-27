"""Topological dark-energy density at the QCD scale.

Mirrors `lean/SKEFTHawking/StrongCPTopologicalDE.lean` §1, §2.

Van Waerbeke and Zhitnitsky (arXiv:2506.14182) assume a vacuum density
`c_H Λ_QCD³ H`. Its self-consistent de Sitter value is
`ρ = c_H² (8π/3) Λ_QCD⁶ / M_P²`. The coefficient `c_H` is not computed there.
At `Λ_QCD = 0.1` GeV the bare scale `Λ_QCD⁶ / M_P²` is about 260 times the
observed density, and agreement needs `c_H` near 0.021.

The strong-CP θ-angle is bounded by neutron-EDM measurements:
`|θ| ≤ 1e-9` (Pendlebury et al. PRD 92, 2015).
"""

from __future__ import annotations

from dataclasses import dataclass
from math import sqrt

from src.core.formulas import topological_vacuum_density


#: PDG QCD scale in GeV.
LAMBDA_QCD_GEV: float = 0.1
#: Neutron-EDM bound on the QCD θ-angle (Pendlebury 2015 conservative).
NEUTRON_EDM_BOUND: float = 1.0e-9
#: Observed dark energy density in eV⁴, about `(2.25 meV)^4`: the Hubble constant and
#: vacuum fraction of the Planck 2018 ΛCDM fit.
RHO_DE_OBSERVED_EV4: float = 2.55e-11
#: Planck mass in GeV, as in the Lean module.
PLANCK_MASS_GEV: float = 1.22e19
#: The value `m_q / Λ_QCD` that arXiv:2506.14182 suggests for the size of `c_H`.
QUARK_MASS_COEFFICIENT: float = 0.05
#: Mathematical conversion factor: 10^54 / 1.49e56 ≈ 6.71e-3, used in
#: ρ_DE = Λ_QCD^6 (GeV)^6 × 10^54 (eV/GeV)^6 / M_P^2 (eV)^2.
_PLANCK_SUPPRESSION_EV4_PER_GEV6: float = 6.71e-3


@dataclass(frozen=True)
class ThetaVacuum:
    """QCD θ-vacuum encoded with the neutron-EDM constraint
    `|θ| ≤ 1e-9` as a load-bearing invariant.

    Mirrors Lean `ThetaVacuum` structure. The constraint encodes
    the *dynamical-smallness* requirement for Zhitnitsky-DE-sourcing
    candidates.
    """

    theta: float

    def __post_init__(self) -> None:
        if abs(self.theta) > NEUTRON_EDM_BOUND:
            raise ValueError(
                f"ThetaVacuum requires |theta| <= {NEUTRON_EDM_BOUND}, "
                f"got |theta|={abs(self.theta)}"
            )


def zhitnitsky_de_eV4(lambda_qcd_gev: float) -> float:
    """The bare scale `Λ_QCD^6 / M_P^2` in eV⁴, without the factor `c_H² 8π/3`.

    Mirrors Lean `zhitnitskyDE_eV4`. At `Λ_QCD = 0.1 GeV` it is 6.71e-9 eV⁴.
    """
    return lambda_qcd_gev**6 * _PLANCK_SUPPRESSION_EV4_PER_GEV6


def zhitnitsky_within_three_orders_of_observation(
    lambda_qcd_gev: float = LAMBDA_QCD_GEV,
) -> bool:
    """Whether the bare scale is below `1e-7 eV⁴`.

    Mirrors Lean `zhitnitsky_DE_at_lambda_qcd_within_3_orders`.
    """
    return zhitnitsky_de_eV4(lambda_qcd_gev) < 1.0e-7


def topological_de_eV4(c_h: float, lambda_qcd_gev: float = LAMBDA_QCD_GEV) -> float:
    """The full estimate `c_H² (8π/3) Λ_QCD^6 / M_P^2` in eV⁴.

    Mirrors Lean `topologicalDE_eV4`.
    """
    return topological_vacuum_density(c_h, lambda_qcd_gev * 1e9, PLANCK_MASS_GEV * 1e9)


def coefficient_for_observed_density(lambda_qcd_gev: float = LAMBDA_QCD_GEV) -> float:
    """The `c_H` for which the full estimate equals the observed density.

    Lean `coefficient_of_observed` bounds it between 0.021 and 0.022 at 0.1 GeV.
    """
    return sqrt(RHO_DE_OBSERVED_EV4 / topological_de_eV4(1.0, lambda_qcd_gev))
