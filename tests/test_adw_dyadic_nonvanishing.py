"""Checks for scripts/research/adw_dyadic_nonvanishing.py.

Reference note: docs/references/ADW_Cosmological_Covering_Reference.md, section 7, items 13 and 14.
"""

from __future__ import annotations

import collections
import importlib.util
import itertools
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]


def _load():
    path = ROOT / "scripts" / "research" / "adw_dyadic_nonvanishing.py"
    spec = importlib.util.spec_from_file_location("adw_dyadic_nonvanishing", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


dy = _load()


def _array(labels, L):
    return np.frombuffer(labels, dtype=np.uint8).reshape((L,) * 4, order="F")


def _is_pair(a):
    """Direct check of the definition, independent of the script's geometry."""
    L = a.shape[0]
    links, in_h = collections.Counter(), collections.Counter()
    for x in itertools.product(range(L), repeat=4):
        if not a[x]:
            continue
        if bin(int(a[x]) >> 4).count("1") != 2:
            return False
        for k in range(4):
            y = list(x)
            y[k] = (y[k] + (-1 if a[x] >> k & 1 else 1)) % L
            y = tuple(y)
            if a[y]:
                return False
            links[y] += 1
            in_h[y] += int(a[x]) >> (4 + k) & 1
    empty = [x for x in itertools.product(range(L), repeat=4) if not a[x]]
    return all(links[x] == 4 and in_h[x] == 2 for x in empty)


def _cycle_counts(a):
    """(cycles of H, cycles of its complement), by union-find."""
    L, out = a.shape[0], []
    for part in (1, 0):
        parent = {x: x for x in itertools.product(range(L), repeat=4)}

        def root(x, parent=parent):
            while parent[x] != x:
                x = parent[x]
            return x

        for x in list(parent):
            for k in range(4):
                if a[x] and int(a[x]) >> (4 + k) & 1 == part:
                    y = list(x)
                    y[k] = (y[k] + (-1 if a[x] >> k & 1 else 1)) % L
                    parent[root(x)] = root(tuple(y))
        out.append(sum(root(x) == x for x in parent))
    return tuple(out)


def _stabiliser_order(a):
    """Order of the stabiliser in the full group, by testing every element that can fix a pair."""
    L = a.shape[0]
    sites = np.array(list(itertools.product(range(L), repeat=4)))
    values = a[tuple(sites.T)].astype(int)
    order = 0
    for p in itertools.permutations(range(4)):
        if (p[0] > 1) != (p[1] > 1):
            continue
        for x in sites[values > 0]:
            target = int(a[tuple(x)])
            swap = None
            image = sum(1 << p[k] for k in range(4) if int(a[0, 0, 0, 0]) >> (4 + k) & 1)
            if image == target >> 4:
                swap = 0
            elif 15 - image == target >> 4:
                swap = 15
            else:
                continue
            signs = [-1 if target >> k & 1 else 1 for k in range(4)]
            moved = np.empty_like(sites)
            label = np.zeros(len(sites), dtype=int)
            for k in range(4):
                moved[:, p[k]] = (signs[p[k]] * sites[:, k] + x[p[k]]) % L
                label |= ((values >> k & 1) ^ (signs[p[k]] < 0)) << p[k]
                label |= (values >> (4 + k) & 1) << (4 + p[k])
            label = np.where(values > 0, label ^ (swap << 4), 0)
            order += bool((a[tuple(moved.T)] == label).all())
    return order


def _period(a):
    """Number of translates of the pair."""
    L = a.shape[0]
    fixed = sum(
        (np.roll(a, t, axis=(0, 1, 2, 3)) == a).all() for t in itertools.product(range(L), repeat=4)
    )
    return L**4 // fixed


@pytest.fixture(scope="module")
def pairs_l4():
    return dy.normalised_pairs(4, 1)


def test_group_tables():
    assert len(dy.AXES) == 8 and tuple(dy.AXES[0]) == (0, 1, 2, 3)
    assert len(dy.SUBGROUPS) == 10
    assert sorted(bin(k).count("1") for k in dy.SUBGROUPS) == [1, 2, 2, 2, 2, 2, 4, 4, 4, 8]
    # Only the split {01|23} is preserved by the whole group.
    assert [int(h) for h in dy.H_AXES if dy.SPLIT_OK[255, h]] == [3, 12]


def test_symmetry_algebra():
    rng = np.random.default_rng(0)

    def random_symmetry():
        return np.concatenate([[rng.integers(8), rng.integers(16), rng.integers(2)], rng.integers(-5, 6, 4)]).astype(np.int64)

    identity = np.zeros(7, dtype=np.int64)
    for _ in range(200):
        g, h, c = random_symmetry(), random_symmetry(), rng.integers(-5, 6, 4).astype(np.int64)
        one, two, both = (np.empty(4, dtype=np.int64) for _ in range(3))
        dy._move(h, c, one)
        dy._move(g, one, two)
        dy._move(dy._multiply(g, h), c, both)
        assert (two == both).all()
        assert (dy._multiply(g, dy._inverse(g)) == identity).all()


def test_listed_pairs_at_l4(pairs_l4):
    """Every listed object is a pair, has the claimed stabiliser, and the orbit counts follow."""
    normalised, by_period = collections.Counter(), collections.defaultdict(collections.Counter)
    for labels, multiplicity in pairs_l4.items():
        a = _array(labels, 4)
        assert a[0, 0, 0, 0] & 15 == 0 and _is_pair(a)
        size = 256 * 256 // _stabiliser_order(a)
        assert size in (64, 128)
        assert dy.cycles(labels, 4) % 2 == 0
        normalised[size] += multiplicity
        by_period[size][_period(a)] += multiplicity
    # An orbit of size s has s / 32 normalised members.
    assert {s: n * 32 / s for s, n in normalised.items()} == {64: 20, 128: 258}
    # Periods 2, 4 and 8 agree with an exhaustive enumeration that uses translations only.
    assert [by_period[64][p] / 2 for p in (2, 4, 8, 16, 32)] == [1, 5, 4, 2, 8]
    assert [by_period[128][p] / 4 for p in (2, 4, 8, 16, 32, 64)] == [1, 26, 72, 78, 66, 15]


def test_residue_at_l4():
    assert dy.evaluate(4, 2) == ([20, 258, 6153], 256)


def test_residue_at_l8():
    assert dy.evaluate(8, 1) == ([22, 288], 128)


def test_periods_on_the_infinite_lattice():
    assert dy.period_search(1, period=16) == (2647, 1268, 0)
    # Period 8 is not enough, so the stopping rule is not vacuous.
    assert dy.period_search(1, period=8) == (2647, 1252, 16)
    assert dy.period_search(0, period=8)[2] == 0


def test_period_does_not_depend_on_the_box():
    assert dy.period_search(1, period=16, radius=4) == (2647, 1268, 0)


def test_exchange_makes_cycle_counts_equal(pairs_l4):
    """On orbits of size 64 the exchange is in the stabiliser, so H and its complement match."""
    for labels in dy.normalised_pairs(4, 0):
        assert labels in pairs_l4
        in_h, outside = _cycle_counts(_array(labels, 4))
        assert in_h == outside


def test_cycles_count_both_factors(pairs_l4):
    counts = {labels: _cycle_counts(_array(labels, 4)) for labels in pairs_l4}
    assert all(dy.cycles(labels, 4) == sum(c) for labels, c in counts.items())
    # Some pairs separate the two factors, so counting one of them twice would be seen.
    assert any(c[0] != c[1] for c in counts.values())


def test_cycles_reject_a_broken_pair(pairs_l4):
    labels = bytearray(next(iter(pairs_l4)))
    assert dy.cycles(bytes(labels), 4) > 0
    labels[0] ^= 1  # turn one link of site 0 around
    assert dy.cycles(bytes(labels), 4) == -1


def test_domain():
    for L in (2, 6, 12):
        with pytest.raises(ValueError):
            dy.evaluate(L, 0)
    for J in (-1, 4):
        with pytest.raises(ValueError):
            dy.normalised_pairs(4, J)
        with pytest.raises(ValueError):
            dy.period_search(J)


@pytest.mark.slow
def test_residue_at_l16():
    assert dy.evaluate(16, 1) == ([22, 296], 128)
