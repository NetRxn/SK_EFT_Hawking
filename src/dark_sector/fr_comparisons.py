"""Published fits of f(R) dark energy to distance data, compared with flat LambdaCDM.

`b` measures the departure from LambdaCDM, which is `b = 0`. Negative differences mean that the
f(R) model is preferred.

`deviation` is `1 - f'(R)` at the present curvature. A body suppresses the extra force only if
the deviation is below two thirds of its potential.
Lean: `FRScreening.fitted_deviations`, `FRScreening.not_canScreen`.
"""

import math
from collections.abc import Callable
from dataclasses import dataclass


@dataclass(frozen=True)
class FRFit:
    """One printed fit. `delta_aic` and `delta_bic` are model minus LambdaCDM."""

    form: str
    data: str
    b: str
    delta_aic: float
    delta_bic: float
    source: str


HU_SAWICKI = 'Hu--Sawicki'
STAROBINSKY = 'Starobinsky'
EXPONENTIAL = 'Exponential'
TANH = 'Hyperbolic tangent'
ARCTANH = 'Arctanh'

CURVATURE = 4.0 + 0.3 / 0.7
"""Mean curvature today over Lambda, for a flat universe with matter fraction 0.3."""


def _arctanh(b: float, r: float) -> float:
    # f = R - 2 Lambda / (1 + b Lambda arctanh(Lambda / R))
    t = math.atanh(1.0 / r)
    return 2.0 * b / ((r**2 - 1.0) * (1.0 + b * t) ** 2)


DEVIATION: dict[str, Callable[[float, float], float]] = {
    HU_SAWICKI: lambda b, r: 2 * b / (b + r) ** 2,
    STAROBINSKY: lambda b, r: 4 * b**2 * r / (b**2 + r**2) ** 2,
    EXPONENTIAL: lambda b, r: 2 / b * math.exp(-r / b),
    TANH: lambda b, r: 2 / b / math.cosh(r / b) ** 2,
    ARCTANH: _arctanh,
}
"""`1 - f'(R)` for each form, as a function of `b` and `r = R / Lambda`."""

_OLD = 'CC, Pantheon+ with SH0ES, older BAO'
_NEW = 'CC, Pantheon+ with SH0ES, DESI DR2'
_PAN = 'CC, CMB, FRB, Pantheon+, DESI DR2'
_DES = 'CC, CMB, FRB, DESY5, DESI DR2'
_A = 'PlazaKraiselburd2025fR'
_B = 'FengGongLiuYanChen2025fR'

FITS = (
    FRFit(HU_SAWICKI, _OLD, '0.061', 1.881, 7.259, _A),
    FRFit(HU_SAWICKI, _NEW, '0.000066', 4.642, 10.088, _A),
    FRFit(HU_SAWICKI, _PAN, '0.206', -4.11, 1.36, _B),
    FRFit(HU_SAWICKI, _DES, '0.291', -11.90, -6.30, _B),
    FRFit(STAROBINSKY, _OLD, '0.531', 1.299, 6.677, _A),
    FRFit(STAROBINSKY, _NEW, '0.827', -19.922, -14.476, _A),
    FRFit(STAROBINSKY, _PAN, '0.700', -5.19, 0.28, _B),
    FRFit(STAROBINSKY, _DES, '0.900', -14.52, -8.93, _B),
    FRFit(EXPONENTIAL, _OLD, '1.298', -0.334, 5.043, _A),
    FRFit(EXPONENTIAL, _NEW, '1.020', -27.340, -21.894, _A),
    FRFit(TANH, _OLD, '2.938', -1.290, 4.088, _A),
    FRFit(TANH, _NEW, '1.750', -26.345, -20.899, _A),
    FRFit(ARCTANH, _PAN, '0.198', -4.25, 1.22, _B),
    FRFit(ARCTANH, _DES, '0.285', -12.17, -6.57, _B),
)


def deviation(fit: FRFit, curvature: float = CURVATURE) -> float:
    """`1 - f'(R)` today at the fitted `b`."""
    return DEVIATION[fit.form](float(fit.b), curvature)
