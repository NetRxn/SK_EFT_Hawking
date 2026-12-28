"""The two conditions evaluated for the Standard Model.

Mirrors the predicates in ``EWBaryogenesisChiralityWall.lean``.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from src.core.constants import EW_PARAMS, EWBG_PARAMS
from src.core.formulas import (
    ew_gauge_cubic,
    ew_transition_strength,
    ewbg_viable as _ewbg_viable,
    z16_anomaly_nonzero as _z16_anomaly_nonzero,
)
from src.ew_phase_transition.baryogenesis_compatibility import (
    sphaleron_decoupling_threshold,
)


def wall_intact(z16_anomaly):
    """The Z₁₆ class is non-zero, so the discrete Z₄ cannot be gauged.

    Lean: ``EWBaryogenesisChiralityWall.WallIntact``.
    """
    return _z16_anomaly_nonzero(z16_anomaly)


def wall_cracked(z16_anomaly):
    """The Z₁₆ class is zero.

    Lean: ``EWBaryogenesisChiralityWall.WallCracked``.
    """
    return not _z16_anomaly_nonzero(z16_anomaly)


def sm_no_nu_R_z16_anomaly():
    """SM-no-ν_R Z₁₆ anomaly: 3 × 15 = 45 ≡ 13 (mod 16).

    Lean: bridge to ``Z16AnomalyComputation.three_gen_anomalous`` +
    ``three_gen_mod16``.
    """
    return EWBG_PARAMS['SM_Z16_ANOMALY_NO_NU_R']  # = 13 (= 45 mod 16)


def sm_with_3nu_R_z16_anomaly():
    """SM + 3 ν_R Z₁₆ anomaly: 3 × 16 = 48 ≡ 0 (mod 16).

    Lean: bridge to ``Z16AnomalyComputation.sm_anomaly_with_nu_R``
    (single-gen) + additivity over generations.
    """
    return EWBG_PARAMS['SM_Z16_ANOMALY_WITH_3NU_R']  # = 0


def ewbg_viable(z16_anomaly, E, mu_sq, lam, c_T, threshold=None):
    """Both conditions hold (re-export of formulas.py).

    Lean: ``EWBaryogenesisChiralityWall.EWBGViable``.
    """
    return _ewbg_viable(z16_anomaly, E, mu_sq, lam, c_T, threshold=threshold)


@dataclass(frozen=True)
class SMEWBGVerdict:
    """The Standard Model against the two conditions."""

    z16_cancels_without_nu_R: bool
    z16_cancels_with_3nu_R: bool
    lattice_crossover: bool
    leading_order_strength: float
    threshold: float
    endpoint_ratio: float

    @property
    def baryogenesis_possible(self) -> bool:
        """Whether the transition allows the standard scenario.

        It does not depend on right-handed neutrinos.
        """
        return (not self.lattice_crossover
                and self.leading_order_strength > self.threshold)


def sm_ewbg_verdict(threshold: Optional[float] = None) -> SMEWBGVerdict:
    """Evaluate both conditions for the Standard Model.

    The lattice condition compares the Higgs mass with the endpoint of the
    first-order line (Csikor, Fodor and Heitger 1999). The leading-order
    strength uses the measured masses and is not reliable at this Higgs
    mass. It is given for comparison.
    """
    if threshold is None:
        threshold = sphaleron_decoupling_threshold()
    v = EW_PARAMS['V_EW_GEV']
    cubic = ew_gauge_cubic(EW_PARAMS['M_W_GEV'], EW_PARAMS['M_Z_GEV'], v)
    lam = EW_PARAMS['M_H_GEV'] ** 2 / (2.0 * v ** 2)
    endpoint = EWBG_PARAMS['KLRS_M_H_CROSSOVER_THRESHOLD_GEV']
    return SMEWBGVerdict(
        z16_cancels_without_nu_R=wall_cracked(sm_no_nu_R_z16_anomaly()),
        z16_cancels_with_3nu_R=wall_cracked(sm_with_3nu_R_z16_anomaly()),
        lattice_crossover=EW_PARAMS['M_H_GEV'] > endpoint,
        leading_order_strength=ew_transition_strength(cubic, lam),
        threshold=float(threshold),
        endpoint_ratio=EWBG_PARAMS['M_H_OVERSHOOT_RATIO'],
    )
