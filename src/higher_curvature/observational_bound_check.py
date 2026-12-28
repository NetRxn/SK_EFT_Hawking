"""Comparison of the a_4 coefficients with bounds on quadratic-curvature couplings.

The couplings are those of ``L = R/(16π G) + α R² + β C²``.  Torsion-pendulum
tests bound the coefficients of R² and R_μν² at about 10⁶¹, barring
cancellations (Calmet, Capozziello & Pryer, EPJC 77, 589 (2017), section 3).
The Lean theorem ``higher_curvature_below_pulsar_bound`` uses 10⁵⁹, a value
adopted for the comparison.  It is not a measured limit.

At N_f = 24 the largest coefficient in the basis {R², R_μν², R_μνρσ²} is
3.4×10⁻³ and the coefficient β of C² is −7.6×10⁻³.  In the action each is
multiplied by ln(Λ_UV/μ), about 70 at the pendulum scale and 140 at the
horizon scale for a Planck cutoff.
"""

from __future__ import annotations
from typing import Dict


def _load_hc_obs_bounds() -> Dict[str, float]:
    """Load the four comparison values from
    `HIGHER_CURVATURE_PARAMS` in `src.core.constants`. Only `SRG_R_sq` has
    a source; the other three are adopted values that mirror Lean definitions.

    Per Pipeline Invariant 2, physical-constant values live in
    `src/core/constants.py`. This helper exposes them under
    project-internal short keys for downstream callers.

    Provenance for each value lives in `PARAMETER_PROVENANCE` (in
    `src/core/provenance.py`) keyed by the same `HC_BOUND_*` names.
    """
    from src.core.constants import HIGHER_CURVATURE_PARAMS as P
    return {
        'LIGO_C_sq':    float(P['HC_BOUND_LIGO_C_SQ']),
        'SRG_R_sq':     float(P['HC_BOUND_SRG_R_SQ']),
        'pulsar_C_sq':  float(P['HC_BOUND_PULSAR_C_SQ']),
        'cassini_C_sq': float(P['HC_BOUND_CASSINI_C_SQ']),
    }


HC_OBS_BOUNDS: Dict[str, float] = _load_hc_obs_bounds()


def largest_predicted_coefficient(N_f: float) -> float:
    """Largest absolute Wave 1 a_4 coefficient at fermion count N_f.

    The magnitudes are, in units of (4π)⁻²:
        |c_R|       = N_f / 72
        |c_Ricci|   = N_f / 45      (largest)
        |c_Riemann| = 7 N_f / 360
    """
    from src.core.formulas import (
        higher_curvature_R_sq_coefficient,
        higher_curvature_Ricci_sq_coefficient,
        higher_curvature_Riemann_sq_coefficient,
    )
    return max(
        abs(higher_curvature_R_sq_coefficient(N_f)),
        abs(higher_curvature_Ricci_sq_coefficient(N_f)),
        abs(higher_curvature_Riemann_sq_coefficient(N_f)),
    )


def predictions_below_bound(N_f: float, bound: float) -> bool:
    """All three Wave 1 a_4 coefficients have |c| < bound at N_f.

    Mirrors Lean theorem ``higher_curvature_below_pulsar_bound`` (with
    the bound parameter externalized).
    """
    from src.core.formulas import (
        higher_curvature_R_sq_coefficient,
        higher_curvature_Ricci_sq_coefficient,
        higher_curvature_Riemann_sq_coefficient,
    )
    return (abs(higher_curvature_R_sq_coefficient(N_f)) < float(bound)
            and abs(higher_curvature_Ricci_sq_coefficient(N_f)) < float(bound)
            and abs(higher_curvature_Riemann_sq_coefficient(N_f))
                < float(bound))


def pulsar_correctness_push_passes(N_f: float = 24.0) -> bool:
    """Coefficients below the comparison value of the Lean theorem.

    Default N_f = 24 (Standard Model with right-handed neutrinos).
    Returns True iff all three Wave 1 a_4 coefficients are below
    ``HC_OBS_BOUNDS['pulsar_C_sq'] = 10⁵⁹``.

    Mirrors the structural content of Lean theorem
    ``higher_curvature_below_pulsar_bound`` at the SM fiducial.
    """
    return predictions_below_bound(N_f, HC_OBS_BOUNDS['pulsar_C_sq'])
