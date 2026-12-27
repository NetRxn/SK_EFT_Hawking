"""Electroweak baryogenesis in the Standard Model.

Numerical companion to ``lean/SKEFTHawking/EWBaryogenesisChiralityWall.lean``.
The transition decides the question: the lattice finds a crossover in the
Standard Model at the measured Higgs mass. Right-handed neutrinos have no
gauge charge, so heavy or weakly coupled ones do not change this. The Z₁₆
anomaly is a separate condition on models that gauge the discrete Z₄
symmetry. Sphalerons still turn a B-L asymmetry into baryons
(`sphaleron_baryon_fraction`), which is what leptogenesis uses.
"""

from src.ew_baryogenesis.sphaleron_computation import (
    sphaleron_suppression,
    sphalerons_decoupled,
    sphaleron_decoupling_threshold,
    sphaleron_baryon_fraction,
)
from src.ew_baryogenesis.bridge_check import (
    wall_intact,
    wall_cracked,
    sm_no_nu_R_z16_anomaly,
    sm_with_3nu_R_z16_anomaly,
    ewbg_viable,
    sm_ewbg_verdict,
)

__all__ = [
    "sphaleron_suppression",
    "sphalerons_decoupled",
    "sphaleron_decoupling_threshold",
    "sphaleron_baryon_fraction",
    "wall_intact",
    "wall_cracked",
    "sm_no_nu_R_z16_anomaly",
    "sm_with_3nu_R_z16_anomaly",
    "ewbg_viable",
    "sm_ewbg_verdict",
]
