"""Tests of the causal-set simulation and of the stored results."""

import numpy as np
import pytest

from src.dark_sector.everpresent_lambda import (BATCH, CONFORMAL_BATCHES, CONFORMAL_COMPLETED,
                                                CONFORMAL_STEPS, LOGARITHMIC_COMPLETED, PUBLISHED_COMPLETED, RESULTS, STEP_CHECK,
                                                STEPS, bao_chi_squared, bao_redshifts, simulate)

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


@pytest.mark.parametrize("alpha", sorted(PUBLISHED_COMPLETED))
def test_ten_thousand_conformal_steps_give_the_published_fraction(alpha):
    column, started = CONFORMAL_STEPS.index(10000), CONFORMAL_BATCHES * BATCH
    fraction, published = CONFORMAL_COMPLETED[alpha][column] / started, PUBLISHED_COMPLETED[alpha]
    error = (published * (1 - published) * (1 / 10000 + 1 / started)) ** 0.5
    assert abs(fraction - published) < 2 * error


def test_the_fraction_with_conformal_steps_rises_and_then_falls():
    for alpha in (0.01, 0.012):
        row = CONFORMAL_COMPLETED[alpha]
        assert row[0] < row[1] and row[2] > row[3] > row[4]
    assert [round(100 * n / (CONFORMAL_BATCHES * BATCH)) for n in CONFORMAL_COMPLETED[0.01]] == [16, 28, 32, 29, 25]
    logarithmic = [s for s in STEP_CHECK if s.alpha == 0.01]
    assert [round(100 * s.completed / (BATCH * s.batches)) for s in logarithmic] == [37, 32, 26]


def test_the_fraction_rises_for_coarse_logarithmic_steps():
    started = CONFORMAL_BATCHES * BATCH
    assert [round(100 * n / started) for n in LOGARITHMIC_COMPLETED.values()] == [15, 34, 37, 37]
    count = simulate(0.01, BATCH, np.random.default_rng([340, 0]), (), 100).completed
    assert count / BATCH == pytest.approx(LOGARITHMIC_COMPLETED[100] / started, abs=0.01)


def test_one_conformal_batch_is_reproduced():
    i, j = list(CONFORMAL_COMPLETED).index(0.012), 0
    count = simulate(0.012, BATCH, np.random.default_rng([300 + 10 * i + j, 0]), (), CONFORMAL_STEPS[j],
                     conformal_steps=True).completed
    expected = CONFORMAL_COMPLETED[0.012][j] / (CONFORMAL_BATCHES * BATCH)
    assert count / BATCH == pytest.approx(expected, abs=0.006)
