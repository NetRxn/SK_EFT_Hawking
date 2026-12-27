"""Published comparisons of holographic and entropic dark energy with flat LambdaCDM.

Every value is positive when LambdaCDM is preferred, whatever sign the source uses. `-ln B`
values, `Delta AIC` and `Delta BIC` are different statistics and are never combined here.

In `TyagiHaridasuBasak2024` the names Barrow and Tsallis mean one density law with two prior
ranges for the exponent, `[0, 1]` and `[-3, 3]`.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class Comparison:
    """One printed value: which model, on which data, by which statistic, from where."""

    family: str
    model: str
    data: str
    statistic: str
    value: float
    source: str


EVENT_HORIZON = 'Event horizon'
HUBBLE_LENGTH = 'Hubble length'
GRAVITY_THERMODYNAMICS = 'Apparent horizon'

LN_B = r'$-\ln\mathcal{B}$'
AIC = r'$\Delta$AIC'
BIC = r'$\Delta$BIC'

_DR1 = 'DESI DR1'
_PLANCK = 'DESI DR1, CMB'
_PLANCK_PAN = 'DESI DR1, CMB, Pantheon+'
_PAN = 'DESI DR1, Pantheon+'
_DES = 'DESI DR1, DESY5'
_PAN_ONLY = 'Pantheon+'
_DES_ONLY = 'DESY5'

COMPARISONS = (
    # Li and Wang, tables 5 and 6
    Comparison(EVENT_HORIZON, 'Li', _PLANCK, LN_B, 2.18, 'LiWang2025'),
    Comparison(EVENT_HORIZON, 'Li', _PLANCK_PAN, LN_B, 9.78, 'LiWang2025'),
    Comparison(EVENT_HORIZON, 'Barrow', _PLANCK, LN_B, 3.34, 'LiWang2025'),
    Comparison(EVENT_HORIZON, 'Barrow', _PLANCK_PAN, LN_B, 7.61, 'LiWang2025'),
    Comparison(HUBBLE_LENGTH, 'Tsallis', _PLANCK, LN_B, 2.39, 'LiWang2025'),
    Comparison(HUBBLE_LENGTH, 'Tsallis', _PLANCK_PAN, LN_B, 3.29, 'LiWang2025'),
    # Tyagi, Haridasu and Basak 2024, table 2
    Comparison(EVENT_HORIZON, 'Barrow', _PAN_ONLY, LN_B, 1.936, 'TyagiHaridasuBasak2024'),
    Comparison(EVENT_HORIZON, 'Barrow', _DES_ONLY, LN_B, 0.932, 'TyagiHaridasuBasak2024'),
    Comparison(EVENT_HORIZON, 'Barrow', _DR1, LN_B, 4.129, 'TyagiHaridasuBasak2024'),
    Comparison(EVENT_HORIZON, 'Barrow', _PAN, LN_B, 4.281, 'TyagiHaridasuBasak2024'),
    Comparison(EVENT_HORIZON, 'Barrow', _DES, LN_B, 1.815, 'TyagiHaridasuBasak2024'),
    Comparison(EVENT_HORIZON, 'Tsallis', _PAN_ONLY, LN_B, 3.329, 'TyagiHaridasuBasak2024'),
    Comparison(EVENT_HORIZON, 'Tsallis', _DES_ONLY, LN_B, 2.568, 'TyagiHaridasuBasak2024'),
    Comparison(EVENT_HORIZON, 'Tsallis', _DR1, LN_B, 5.022, 'TyagiHaridasuBasak2024'),
    Comparison(EVENT_HORIZON, 'Tsallis', _PAN, LN_B, 6.073, 'TyagiHaridasuBasak2024'),
    Comparison(EVENT_HORIZON, 'Tsallis', _DES, LN_B, 2.276, 'TyagiHaridasuBasak2024'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Barrow', _PAN_ONLY, LN_B, 2.154, 'TyagiHaridasuBasak2024'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Barrow', _DES_ONLY, LN_B, 1.842, 'TyagiHaridasuBasak2024'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Barrow', _DR1, LN_B, 6.453, 'TyagiHaridasuBasak2024'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Barrow', _PAN, LN_B, 6.681, 'TyagiHaridasuBasak2024'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Barrow', _DES, LN_B, 5.759, 'TyagiHaridasuBasak2024'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Tsallis', _PAN_ONLY, LN_B, 2.354, 'TyagiHaridasuBasak2024'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Tsallis', _DES_ONLY, LN_B, 2.018, 'TyagiHaridasuBasak2024'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Tsallis', _DR1, LN_B, 7.471, 'TyagiHaridasuBasak2024'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Tsallis', _PAN, LN_B, 7.355, 'TyagiHaridasuBasak2024'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Tsallis', _DES, LN_B, 6.152, 'TyagiHaridasuBasak2024'),
    # Tyagi, Haridasu and Basak 2025, section IV.B
    Comparison(GRAVITY_THERMODYNAMICS, 'Three-parameter', 'DESI DR2, Pantheon+', LN_B, 7.80,
               'TyagiHaridasuBasak2025'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Three-parameter', 'DESI DR2, DESY5', LN_B, 7.79,
               'TyagiHaridasuBasak2025'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Four-parameter', 'DESI DR2, Pantheon+', LN_B, 13.77,
               'TyagiHaridasuBasak2025'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Four-parameter', 'DESI DR2, DESY5', LN_B, 12.64,
               'TyagiHaridasuBasak2025'),
    # Luciano, Paliathanasis and Saridakis, table II. The two models are one at this level.
    Comparison(EVENT_HORIZON, 'Barrow or Tsallis', 'DESI DR2, supernovae', AIC, 4.7,
               'LucianoPaliathanasisSaridakis2506'),
    Comparison(EVENT_HORIZON, 'Barrow or Tsallis', 'DESI DR2, supernovae, chronometers', AIC, 4.2,
               'LucianoPaliathanasisSaridakis2506'),
    # Adhikary et al., table III. These fits use no DESI data.
    Comparison(GRAVITY_THERMODYNAMICS, 'Four-parameter', 'Chronometers', AIC, 2.0,
               'AdhikaryDasOdintsovPaul2025'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Four-parameter', 'Pantheon+ with SH0ES', AIC, 1.91,
               'AdhikaryDasOdintsovPaul2025'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Four-parameter', 'Chronometers, Pantheon+ with SH0ES',
               AIC, 1.93, 'AdhikaryDasOdintsovPaul2025'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Four-parameter', 'Chronometers', BIC, 1.53,
               'AdhikaryDasOdintsovPaul2025'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Four-parameter', 'Pantheon+ with SH0ES', BIC, 3.14,
               'AdhikaryDasOdintsovPaul2025'),
    Comparison(GRAVITY_THERMODYNAMICS, 'Four-parameter', 'Chronometers, Pantheon+ with SH0ES',
               BIC, 3.17, 'AdhikaryDasOdintsovPaul2025'),
)


def grouped() -> list[tuple[Comparison, list[Comparison]]]:
    """Comparisons of one model by one paper, ordered by horizon, each with its first member."""
    groups: dict[tuple[str, str, str], list[Comparison]] = {}
    for c in COMPARISONS:
        groups.setdefault((c.family, c.model, c.source), []).append(c)
    order = (EVENT_HORIZON, HUBBLE_LENGTH, GRAVITY_THERMODYNAMICS)
    return sorted(((members[0], members) for members in groups.values()),
                  key=lambda g: order.index(g[0].family))


def value_range(family: str, statistic: str, model: str | None = None) -> tuple[float, float]:
    """Smallest and largest printed value of one statistic for a horizon choice."""
    values = [c.value for c in COMPARISONS
              if (c.family, c.statistic) == (family, statistic) and model in (None, c.model)]
    if not values:
        raise ValueError(f'no {statistic} for {family} {model or ""}'.rstrip())
    return min(values), max(values)
