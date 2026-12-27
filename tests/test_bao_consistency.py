"""The DESI DR2 distances and the comparison with matter-like expansion."""

import re
from pathlib import Path

import pytest

from src.core.formulas import matter_like_distance_ratio
from src.dark_sector.bao_consistency import (bao_chi_squared, best_lcdm, matter_rate,
                                             measured_distance_ratios)

ROOT = Path(__file__).resolve().parents[1]

#: The D_M/D_H column of Table IV, which the other columns must reproduce.
PUBLISHED = {0.510: (0.622, 0.017), 0.706: (0.892, 0.021), 0.934: (1.223, 0.019),
             1.321: (1.948, 0.045), 1.484: (2.386, 0.136), 2.330: (4.518, 0.097)}


def test_the_transcribed_table_reproduces_its_own_ratio_column():
    rows = measured_distance_ratios()
    assert {z for z, _, _ in rows} == set(PUBLISHED)
    for z, ratio, error in rows:
        assert ratio == pytest.approx(PUBLISHED[z][0], abs=0.006)
        assert error == pytest.approx(PUBLISHED[z][1], abs=0.001)


def test_lcdm_fit_reproduces_the_published_matter_fraction():
    omega_m, chi_squared = best_lcdm()
    # DESI DR2 quotes 0.2975 +/- 0.0086 for this fit.
    assert omega_m == pytest.approx(0.2975, abs=0.001)
    assert chi_squared < 13


def test_matter_like_expansion_misses_every_ratio():
    assert bao_chi_squared(matter_rate) > 1000
    for z, ratio, error in measured_distance_ratios():
        assert (matter_like_distance_ratio(z) - ratio) / error > 3


def test_lean_bound_uses_the_published_value():
    text = (ROOT / 'lean/SKEFTHawking/AlcockPaczynskiBound.lean').read_text()
    n, mean, times, error = re.search(
        r'theorem dust_excluded_at_desi.*?(?<=:\n)    (([\d.]+)) \+ (\d+) \* ([\d.]+) <', text, re.S).groups()
    assert (float(mean), float(error)) == PUBLISHED[0.934]
    gap = matter_like_distance_ratio(0.934) - float(mean)
    assert int(times) == int(gap / float(error))


@pytest.mark.parametrize('paper', ['D5', 'paper17_dark_sector'])
def test_paper_inputs_the_rendered_table(paper):
    folder = ROOT / 'papers' / paper
    assert r'\input{tables/distance_ratios.tex}' in (folder / 'paper_draft.tex').read_text()
    table = (folder / 'tables/distance_ratios.tex').read_text()
    for z in PUBLISHED:
        assert f'${z:.3f}$' in table
