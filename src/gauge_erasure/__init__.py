"""Conserved magnetic fluxes of a gauge theory.

The number of conserved fluxes that are linear in the field strength is
dim g - dim [g, g]: none for su(N), one for u(N), one for the Standard Model.

Lean: MagneticFluxCount.lean
"""

from src.gauge_erasure.flux_count import (
    GaugeAlgebra,
    center_dimension,
    commutator_dimension,
    conserved_flux_count,
    direct_sum,
    is_abelian,
    so,
    standard_model,
    su,
    u,
)

__all__ = [
    "GaugeAlgebra",
    "center_dimension",
    "commutator_dimension",
    "conserved_flux_count",
    "direct_sum",
    "is_abelian",
    "so",
    "standard_model",
    "su",
    "u",
]
