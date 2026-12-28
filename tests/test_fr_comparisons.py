"""Tests of the published f(R) fits and of the derivatives evaluated at them."""

import math

import pytest

from src.core.citations import CITATION_REGISTRY
from src.dark_sector.fr_comparisons import (ARCTANH, CURVATURE, DEVIATION, EXPONENTIAL, FITS,
                                            HU_SAWICKI, STAROBINSKY, TANH, deviation)

# f(R)/Lambda as a function of b and r = R/Lambda
FORMS = {
    HU_SAWICKI: lambda b, r: r - 2 * (1 - 1 / (1 + r / b)),
    STAROBINSKY: lambda b, r: r - 2 * (1 - 1 / (1 + (r / b) ** 2)),
    EXPONENTIAL: lambda b, r: r - 2 * (1 - math.exp(-r / b)),
    TANH: lambda b, r: r - 2 * math.tanh(r / b),
    ARCTANH: lambda b, r: r - 2 / (1 + b * math.atanh(1 / r)),
}


@pytest.mark.parametrize('form', FORMS)
@pytest.mark.parametrize('b', [0.2, 0.9, 1.75])
@pytest.mark.parametrize('r', [3.5, 4.43, 5.5])
def test_deviation_is_one_minus_the_derivative(form, b, r):
    h = 1e-4
    slope = (FORMS[form](b, r + h) - FORMS[form](b, r - h)) / (2 * h)
    assert DEVIATION[form](b, r) == pytest.approx(1 - slope, rel=1e-5, abs=1e-9)


def test_every_source_is_registered():
    assert {fit.source for fit in FITS} <= set(CITATION_REGISTRY)


def test_every_preferred_fit_is_unscreened():
    """A cluster of potential 1e-4 changes the field by at most two thirds of that."""
    preferred = [fit for fit in FITS if fit.delta_aic < 0]
    assert len(preferred) == 11
    assert min(deviation(fit) for fit in preferred) > 0.007


def test_the_one_fit_that_clusters_can_screen_is_not_preferred():
    screened = [fit for fit in FITS if deviation(fit) < 2e-4 / 3]
    assert [fit.b for fit in screened] == ['0.000066']
    assert screened[0].delta_aic > 0


def test_curvature_lies_in_the_range_of_the_lean_statement():
    assert 3.5 < CURVATURE < 5.5
