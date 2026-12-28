"""Tests of the limits from free fall."""

import numpy as np
import pytest

from src.core.citations import CITATION_REGISTRY
from src.dark_sector.free_fall_limits import (ILLUSTRATIVE_DIFFERENCE, PLATINUM, TESTS, TITANIUM,
                                            nuclear_energy_fractions)


def eotvos(delta, s1, s2):
    a1, a2 = 1 - delta * s1, 1 - delta * s2
    return 2 * (a1 - a2) / (a1 + a2)


def test_every_source_is_registered():
    assert {t.reference for t in TESTS} <= set(CITATION_REGISTRY)


def test_the_ratio_is_at_least_the_product():
    rng = np.random.default_rng(1)
    delta, s1, s2 = rng.random((3, 1000))
    assert np.all(np.abs(eotvos(delta, s1, s2)) >= delta * np.abs(s1 - s2) - 1e-15)


def test_values_quoted_in_the_papers():
    earth, dark = TESTS[0], TESTS[3:]
    assert 6.9e-15 < earth.limit < 7.1e-15
    assert earth.share_limit(ILLUSTRATIVE_DIFFERENCE) < 1e-11
    assert [round(t.limit, 5) for t in dark] == [1.7e-4, 1.3e-4]
    assert all(0.1 < t.share_limit(ILLUSTRATIVE_DIFFERENCE) < 0.2 for t in dark)


def test_equal_bodies_give_no_limit():
    with pytest.raises(ValueError):
        TESTS[0].share_limit(0.0)


def test_electrostatic_and_surface_energies_nearly_cancel():
    ti, pt = nuclear_energy_fractions(*TITANIUM), nuclear_energy_fractions(*PLATINUM)
    d = {k: pt[k] - ti[k] for k in ti}
    assert 1.9e-3 < d['Electrostatic'] < 2.1e-3
    assert -2.1e-3 < d['Surface'] < -1.9e-3
    assert 0.8e-3 < d['Asymmetry'] < 0.9e-3
