"""Checks for scripts/research/adw_large_volume_bounds.py.

Reference note: docs/references/ADW_Cosmological_Covering_Reference.md, section 8.
"""

from __future__ import annotations

import importlib.util
import itertools
import sys
from fractions import Fraction
from math import log
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def _load():
    path = ROOT / "scripts" / "research" / "adw_large_volume_bounds.py"
    spec = importlib.util.spec_from_file_location("adw_large_volume_bounds", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


lv = _load()


def _product_of_cycles(p, q):
    sites = {s: i for i, s in enumerate(itertools.product(range(p), range(q)))}
    return len(sites), [(i, sites[t]) for (x, y), i in sites.items() for t in (((x + 1) % p, y), (x, (y + 1) % q))]


def test_cube_constants_and_doubled_bound():
    """The bound is reached on the cube and on C4 x C4, and not on a longer torus."""
    assert lv.replay.eps_network(lv.replay.q4_graph()) == lv.N_CUBE
    assert lv.replay.two_factor_loop_sum(*_product_of_cycles(4, 4))[0] == lv.W_CUBE
    longer = lv.replay.two_factor_loop_sum(*_product_of_cycles(6, 4))[0]
    assert longer**2 < lv.W_CUBE**3
    assert longer / lv.W_CUBE**1.5 == pytest.approx(0.3275, abs=1e-4)


def test_region_factors():
    # U is an upper bound on (W_CUBE / N_CUBE)^(1/8) / 12, and a close one.
    assert (12 * lv.U) ** 8 * lv.N_CUBE >= lv.W_CUBE
    assert (12 * (lv.U - Fraction(2, 100000))) ** 8 * lv.N_CUBE < lv.W_CUBE
    doubled, empty = lv.region_factors()
    assert max(doubled[1:] + empty[1:]) == Fraction(27, 32)
    assert doubled[0] + empty[0] < Fraction(842, 1000)


def test_entropy_at_97_percent():
    """Regions with a fraction f >= 0.97 of the sites cost less entropy than the factor 27/32 gains."""
    for f in (0.97, 0.98, 0.99, 0.999):
        assert -f * log(f) - (1 - f) * log(1 - f) + f * log(27 / 32) < 0


def test_growth_without_a_fixed_region():
    growth, _, _ = lv.rooted_growth()
    # For all a, b the factors E1 = 35 b^3 / a, D2 = 4 u a^2 / b^2 and D4 = u / b^4 satisfy
    # E1^2 D2 D4 = 35^2 (2u)^2, so the largest factor is never below (70 u)^(1/2).
    bound = (70 * float(lv.U)) ** 0.5
    assert bound == pytest.approx(2.758, abs=1e-3)
    assert bound <= growth < bound + 0.01


def test_repaired_lines_of_one_axis():
    spectra = lv.line_spectra()
    assert len(spectra) == 256
    top = {mask: w.max() for mask, w in spectra.items()}
    assert top[0] == pytest.approx(1) == top[255]
    assert top[0b1] == pytest.approx(1 / 4)
    assert top[0b11] == pytest.approx(0.4444, abs=1e-4)
    partial = [value for mask, value in top.items() if mask not in (0, 255)]
    assert max(partial) == pytest.approx(top[0b1111]) == pytest.approx(0.5454, abs=1e-3)
    # The purity of two adjacent lines is the exact value of section 6.
    assert (spectra[0b11] ** 2).sum() == pytest.approx(53 / 243)
    totals = [sum((w ** (length // 2)).sum() for w in spectra.values()) for length in (4, 8, 32)]
    assert totals == pytest.approx([26.749, 3.96, 2.0004], rel=2e-3)


def test_48_site_component():
    doubled, links = lv.cross_times_square()
    assert (len(doubled), len(links)) == (24, 96)
    assert lv.is_packing(doubled, links)
    assert lv.component_sizes(links) == [48]
    assert not lv.is_packing(doubled, set(links) - {min(links)})


def _violated(var, clauses, doubled, links):
    ends = {end for link in links for end in lv._ends(link)}
    true = {var["D", s] for s in doubled} | {var["E", s] for s in ends - set(doubled)} | {var["L", k] for k in links}
    return [c for c in clauses if not any((abs(x) in true) == (x > 0) for x in c)]


def test_clauses_accept_the_48_site_component_and_reject_the_cube():
    var, clauses = lv.packing_clauses((4, 4, 4, 4))
    doubled, links = lv.cross_times_square()
    assert not _violated(var, clauses, doubled, links)
    cube = lv.cube_links((1, 1, 1, 1))
    even = {end for link in cube for end in lv._ends(link) if sum(end) % 2 == 0}
    assert lv.is_packing(even, cube)
    assert _violated(var, clauses, even, cube) == [[-var["L", k] for k in cube]]
    assert _violated(var, clauses, doubled, links - {min(links)})
    assert _violated(var, clauses, set(), set())


def test_counter():
    """Every assignment of four variables extends to the counter exactly when at most two hold."""
    clauses, top = lv.at_most([1, 2, 3, 4], 2, 4)
    assert top == 12
    for bits in itertools.product((False, True), repeat=4):
        extends = any(
            all(any((bits + rest)[abs(x) - 1] == (x > 0) for x in c) for c in clauses)
            for rest in itertools.product((False, True), repeat=8)
        )
        assert extends == (sum(bits) <= 2)
