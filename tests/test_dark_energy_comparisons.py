"""Tests of the published dark energy comparisons."""

import pytest

from src.core.citations import CITATION_REGISTRY
from src.dark_sector.dark_energy_comparisons import (AIC, BIC, COMPARISONS, EVENT_HORIZON,
                                                     GRAVITY_THERMODYNAMICS, HUBBLE_LENGTH, LN_B,
                                                     grouped, value_range)


def test_every_source_is_registered():
    assert {c.source for c in COMPARISONS} <= set(CITATION_REGISTRY)


def test_no_value_is_entered_twice():
    keys = [(c.family, c.model, c.data, c.statistic, c.source) for c in COMPARISONS]
    assert len(set(keys)) == len(keys)


def test_grouping_keeps_every_value():
    assert sum(len(members) for _, members in grouped()) == len(COMPARISONS)


@pytest.mark.parametrize('family,statistic,model,expected', [
    (EVENT_HORIZON, LN_B, None, (0.932, 9.78)),
    (EVENT_HORIZON, LN_B, 'Barrow', (0.932, 7.61)),
    (EVENT_HORIZON, AIC, None, (4.2, 4.7)),
    (HUBBLE_LENGTH, LN_B, None, (2.39, 3.29)),
    (GRAVITY_THERMODYNAMICS, LN_B, None, (1.842, 13.77)),
    (GRAVITY_THERMODYNAMICS, AIC, None, (1.91, 2.0)),
    (GRAVITY_THERMODYNAMICS, BIC, None, (1.53, 3.17)),
])
def test_ranges_quoted_in_the_paper(family, statistic, model, expected):
    assert value_range(family, statistic, model) == expected


def test_the_supernova_sample_moves_the_event_horizon_result():
    """The same model and paper, with one supernova sample exchanged for the other."""
    value = {c.data: c.value for c in COMPARISONS
             if (c.family, c.model, c.source) == (EVENT_HORIZON, 'Barrow', 'TyagiHaridasuBasak2024')}
    assert value['DESI DR1, Pantheon+'] - value['DESI DR1, DESY5'] > 2


def test_unknown_combination_is_an_error():
    with pytest.raises(ValueError):
        value_range(HUBBLE_LENGTH, BIC)


@pytest.mark.parametrize('family,with_desi,expected', [
    (EVENT_HORIZON, True, (1.815, 9.78)),
    (EVENT_HORIZON, False, (0.932, 3.329)),
    (GRAVITY_THERMODYNAMICS, True, (5.759, 13.77)),
])
def test_ranges_with_and_without_desi(family, with_desi, expected):
    values = [c.value for c in COMPARISONS
              if c.family == family and c.statistic == LN_B and ('DESI' in c.data) == with_desi]
    assert (min(values), max(values)) == expected


def test_apparent_horizon_does_worse_on_the_same_desi_data():
    rows = {(c.family, c.model, c.data): c.value for c in COMPARISONS
            if c.source == 'TyagiHaridasuBasak2024' and 'DESI' in c.data}
    event = {key[1:]: value for key, value in rows.items() if key[0] == EVENT_HORIZON}
    assert len(event) == 6
    for key, value in event.items():
        assert rows[(GRAVITY_THERMODYNAMICS, *key)] > value
