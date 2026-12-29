"""Exact controls for the partial-inversion obstruction in issue #397."""

from fractions import Fraction
from itertools import product
from math import comb

import pytest
from sympy import I, Rational, conjugate, expand, sqrt

from scripts.research.quarter_turn_pump_certificate import CyclotomicField
from scripts.research.rp4_partial_inversion import (
    energy_squared, exact_controls, field_witness, one_site_occupation, paired_overlap,
)


def test_conductor_action():
    for length in range(1, 97):
        assert (field_witness(length) is None) == (length % 8 == 0)
    modulus, power = field_witness(12)
    assert (modulus, power) == (48, 37)
    field = CyclotomicField(modulus)
    assert field.zeta(4 * power) == field.zeta(4)  # fixed twelfth roots
    assert field.zeta(3 * power**2) != field.zeta(3)
    assert field.zeta(3 * power**4) == field.zeta(3)
    with pytest.raises(ValueError):
        field_witness(0)


def test_cubic_projector():
    # Group momenta by the number j of nonzero components. There are
    # binomial(3,j) * 2^j with E^2 = 1 + 9 j (j-1)/4.
    expected = 0
    for j in range(4):
        xi = Rational(3*j, 2) - 1
        energy = sqrt(1 + Rational(9*j*(j-1), 4))
        expected += comb(3, j) * 2**j * (1 - xi / energy) / 54
    assert expand(expected - one_site_occupation()) == 0
    for c in product((Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1)), repeat=3):
        x, y, z = c
        assert energy_squared(c) == 7 - 4 * sum(c) + 2 * (x*y + y*z + x*z) >= 1


def test_sharp_pair_by_fock_occupations():
    p, optimum = exact_controls()
    assert 0 < p < 1 and 0 < optimum < 1
    # Sum the four occupations with a common denominator. Check the
    # amplitude, phase and probability by polynomial identities only.
    c = sqrt(2 + sqrt(2)) / 2
    s = (sqrt(2) - 1) * c
    assert expand(s**2 - (2 - sqrt(2))/4) == 0
    assert optimum == (s / (1 + c)) / (1 + s / (1 + c))
    z = sum(I**n * comb(2, n) * s**n * (1 + c)**(2 - n) for n in range(3))
    assert expand(conjugate(z) - z * (1 - I) / sqrt(2)) == 0
    assert expand(z * conjugate(z) * (1 + s)**2 - (1 + c + s)**4) == 0
    assert paired_overlap(0) == 1 and paired_overlap(1) == -1
    assert paired_overlap(Rational(1, 2)) == I/2
