"""Tests of the causal-set simulation and of the stored results."""

import numpy as np
import pytest

from src.dark_sector.everpresent_lambda import (BATCH, PUBLISHED_COMPLETED, RESULTS, STEP_CHECK, STEPS,
                                                bao_chi_squared, bao_redshifts, simulate)

LCDM_CHI2 = 10.539


def run(alpha, runs, seed, steps=STEPS):
    return simulate(alpha, runs, np.random.default_rng(seed), bao_redshifts(), steps)


def test_without_fluctuations_the_universe_contains_only_matter():
    histories = run(1e-9, 2, 0)
    assert histories.completed == 2
    assert bao_chi_squared(histories) == pytest.approx(1457, abs=2)


def test_a_seed_fixes_the_result():
    first, second = (bao_chi_squared(run(0.008, 200, [1, 2], 1000)) for _ in range(2))
    assert np.array_equal(first, second)


def test_stored_counts_are_consistent():
    for series in RESULTS + STEP_CHECK:
        assert 0 <= series.as_good <= series.below_20 <= series.below_30 <= series.below_100
        assert series.below_100 <= series.completed
        assert series.completed <= BATCH * series.batches
        assert (series.best < LCDM_CHI2) == (series.as_good > 0)
        assert (series.best < 20) == (series.below_20 > 0)


def test_totals_quoted_in_the_paper():
    assert sum(BATCH * s.batches for s in RESULTS) == 8_000_000
    assert sum(s.completed for s in RESULTS) == 4_807_385
    assert sum(s.as_good for s in RESULTS) == 7
    assert sum(s.below_20 for s in RESULTS) == 74


def test_one_batch_reproduces_the_completed_fraction():
    series = RESULTS[-1]
    histories = run(series.alpha, BATCH, [series.seed, 0], series.steps)
    expected = series.completed / (BATCH * series.batches)
    assert histories.completed / BATCH == pytest.approx(expected, abs=0.005)
    assert bao_chi_squared(histories).min() >= series.best - 1e-4


@pytest.mark.parametrize("alpha", sorted(PUBLISHED_COMPLETED))
def test_completed_fraction_agrees_with_the_published_one(alpha):
    fraction = run(alpha, BATCH, [9, 3000]).completed / BATCH
    published = PUBLISHED_COMPLETED[alpha]
    error = (published * (1 - published) * (1 / 10000 + 1 / BATCH)) ** 0.5
    assert abs(fraction - published) < 3 * error


def test_the_share_of_good_fits_does_not_depend_on_the_step():
    for alpha in {s.alpha for s in STEP_CHECK}:
        group = [s for s in STEP_CHECK if s.alpha == alpha]
        shares = [s.below_100 / s.completed for s in group]
        errors = [s.below_100 ** 0.5 / s.completed for s in group]
        assert max(shares) - min(shares) < 3 * max(errors)
        assert group[0].completed > group[1].completed > group[2].completed
