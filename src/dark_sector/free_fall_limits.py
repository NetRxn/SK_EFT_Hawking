"""Limits on a composition-dependent potential from tests of free fall.

If fermions feel `1 - delta` of the potential that bosons feel, two bodies with fermion fractions
`s1` and `s2` have an Eotvos ratio of at least `delta |s1 - s2|` in size. A measured ratio
therefore limits that product.
Lean: `VestigialFreeFall.le_abs_eotvos`, `VestigialFreeFall.share_le`.

If one long-range field carries gravity, `delta` is the same for every source. With a second one it
can depend on the source, and a test in the field of the Earth then limits it only for ordinary
matter.
"""

import math
from dataclasses import dataclass


@dataclass(frozen=True)
class FreeFallTest:
    """One measured Eotvos ratio with its one-sigma error, both in units of `scale`."""

    source_of_field: str
    bodies: str
    ratio: float
    error: float
    scale: float
    reference: str

    @property
    def limit(self) -> float:
        """Size of the ratio at two standard deviations, which limits `delta |s1 - s2|`."""
        return (abs(self.ratio) + 2.0 * self.error) * self.scale

    def share_limit(self, difference: float) -> float:
        """Limit on `delta` when the fermion fractions differ by `difference`."""
        if difference <= 0:
            raise ValueError('the bodies must differ in composition')
        return self.limit / difference


ILLUSTRATIVE_DIFFERENCE = 1.0e-3
"""Assumed difference of the fermion fractions. It has not been calculated for any material."""

_EARTH = 'Earth'
_DM = 'Galactic dark matter'

TESTS = (
    # statistical and systematic error combined in quadrature
    FreeFallTest(_EARTH, 'Ti, Pt', -1.5, math.hypot(2.3, 1.5), 1e-15, 'Touboul2022'),
    # table 3
    FreeFallTest(_EARTH, 'Be, Ti', 0.3, 1.8, 1e-13, 'Wagner2012'),
    FreeFallTest(_EARTH, 'Be, Al', -0.7, 1.3, 1e-13, 'Wagner2012'),
    FreeFallTest(_DM, 'Be, Ti', -4.2, 6.2, 1e-5, 'Wagner2012'),
    FreeFallTest(_DM, 'Be, Al', -2.4, 5.2, 1e-5, 'Wagner2012'),
)


# Coefficients of the semi-empirical mass formula in MeV (Coulomb, surface, asymmetry).
# Rounded values: the differences below are meant to one significant figure.
_COULOMB, _SURFACE, _ASYMMETRY = 0.711, 17.8, 23.7
_NUCLEON = 931.5
TITANIUM, PLATINUM = (22, 47.87), (78, 195.08)
"""Charge number and mean mass number."""


def nuclear_energy_fractions(charge: int, mass: float) -> dict[str, float]:
    """Terms of the nuclear binding energy as fractions of the rest energy."""
    rest = mass * _NUCLEON
    return {
        'Electrostatic': _COULOMB * charge * (charge - 1) / mass ** (1 / 3) / rest,
        'Surface': _SURFACE * mass ** (2 / 3) / rest,
        'Asymmetry': _ASYMMETRY * (mass - 2 * charge) ** 2 / mass / rest,
    }
