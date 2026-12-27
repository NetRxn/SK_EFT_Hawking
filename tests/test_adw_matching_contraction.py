"""Checks for scripts/research/adw_matching_contraction.py.

The matching-basis contraction is checked against three independent evaluations: the
pairing-basis survey, a dense tensor contraction, and direct enumeration of colourings.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def _load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / "research" / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


mc = _load("adw_matching_contraction")
survey = _load("adw_covering_sign_survey")

TOP = mc.N_Q4**4


def n_of(graph):
    return mc.count(*graph)[0]


def test_cubes():
    assert n_of(mc.hypercube(3)) == 24
    assert n_of(mc.hypercube(4)) == 38016
    assert n_of(mc.two_axis(set(), set())) == TOP
    assert n_of(mc.lattice([set(), set(), set()])) == 24**8


def test_agrees_with_the_pairing_survey():
    odd = ((0, 0, 0), (1, 1, 1))
    family = survey.two_axis_family(odd)
    for q1, q2 in [family["argmin"], (130, 183), (14, 238), (127, 26)]:
        graph = mc.two_axis(set(odd), mc.second_axis_lines(q1, q2))
        assert n_of(graph) == family["exact"](q1, q2)
    assert family["min"] == 11476093894656


def test_agrees_with_dense_contraction_and_enumeration():
    for form, expected in [
        ([[1, 0, 1], [0, 1, 2], [0, 0, 5]], (-576, 384, 960)),
        ([[1, 0, 2], [0, 1, 5], [0, 0, 9]], (-55296, 13824, 69120)),
    ]:
        nbr, parity = mc.staggered_torus(4, form)
        assert mc.count(nbr, parity)[0] == expected[0]
        assert survey.contract(nbr) == expected[0]
        assert mc.enumerate_colourings(nbr) == expected
    assert mc.enumerate_colourings(mc.hypercube(4)[0]) == (38016, 41088, 3072)


def test_one_line_flip_can_change_the_count_by_more_than_four():
    # N_even = 16 alpha + 4 beta and N_odd = 4 alpha + 16 beta for the two matchings of the cut
    # line, so a ratio above 4 means one of the two coefficients is negative.
    odd = {(0, 0, 0), (1, 0, 0)}
    even = n_of(mc.two_axis(odd, mc.second_axis_lines(224, 136)))
    flipped = n_of(mc.two_axis(odd, mc.second_axis_lines(225, 136)))
    assert (even, flipped) == (10060181236875264, 2139371870355456)
    assert even > 4 * flipped
    beta = (4 * flipped - even) / 60
    assert beta < 0 < (4 * even - flipped) / 60


def test_three_dimensional_staggered_component_is_negative():
    assert n_of(mc.staggered((4, 4, 2))) == -1680
    whole = mc.staggered((4, 4, 4))
    assert sorted(mc.components(whole[0])) == [32, 32]
    assert n_of(mc.component(*whole)) == -1680
    assert n_of(whole) == 1680**2
    plane = mc.two_axis(
        {(b, r) for b in range(4) for r in range(2) if (b + r) % 2},
        {(a, r) for a in range(4) for r in range(2) if (a + r) % 2},
        tiles=1,
    )
    assert n_of(plane) == -1680


def test_four_dimensional_staggered_torus_with_negative_weight():
    nbr, parity = mc.staggered_torus(4, mc.COUNTEREXAMPLE)
    assert len(nbr) == 24 and mc.components(nbr) == [24]
    assert all(len(set(row)) == 4 for row in nbr)  # four distinct neighbours, one per axis
    assert mc.host_neighbours_distinct(4, mc.COUNTEREXAMPLE)
    assert mc.count(nbr, parity)[0] == -297024
    assert survey.contract(nbr) == -297024
    # 24 sites, so (-1)^(n/2) = +1 and the component weight (3/16)^24 N is negative


def _same_labelled_graph(first, second):
    """Axis-preserving isomorphism of two connected graphs that takes an even site to an even site."""
    (n1, p1), (n2, p2) = first, second
    if len(n1) != len(n2):
        return False
    image, stack = {p1.index(0): p2.index(0)}, [p1.index(0)]
    while stack:
        v = stack.pop()
        for axis in range(len(n1[0])):
            w, target = n1[v][axis], n2[image[v]][axis]
            if w not in image:
                image[w] = target
                stack.append(w)
            elif image[w] != target:
                return False
    return len(set(image.values())) == len(n1)


def test_staggered_covering_on_rectangular_tori():
    assert mc.components(mc.staggered((2, 2, 2, 2))[0]) == [16]
    assert n_of(mc.staggered((2, 2, 2, 2))) == 38016
    thin = mc.staggered((4, 2, 2, 2))
    assert mc.components(thin[0]) == [32] and n_of(thin) == 13510656
    # the component at L = 4 is the 64-cell diamond torus, and already fills 4 x 4 x 4 x 2
    cubic = mc.component(*mc.staggered((4, 4, 4, 4)))
    slab = mc.staggered((4, 4, 4, 2))
    assert len(cubic[0]) == 128 and mc.components(slab[0]) == [128]
    assert _same_labelled_graph(cubic, slab)
    assert _same_labelled_graph(cubic, mc.staggered_torus(4, [[4, 0, 0], [0, 4, 0], [0, 0, 4]]))
    assert not _same_labelled_graph(mc.hypercube(4), mc.staggered_torus(4, [[1, 0, 1], [0, 2, 0], [0, 0, 4]]))


def test_tori_table_small_sizes():
    rows = {row["cells"]: row for row in mc.tori_table(4, 5, 9)}
    assert rows[5]["values"] == [-576] and rows[5]["negative_weight"] == 0
    assert rows[8]["tori"] == 76 and rows[8]["values"][0] == 8256 and 38016 in rows[8]["values"]
    # an odd number of cells: the weight is negative where N is positive
    assert rows[9]["negative_weight"] == 3
    assert mc.host_neighbours_distinct(4, rows[9]["example"])
    assert all(row["zero"] == 0 for row in rows.values())


@pytest.mark.slow
def test_negative_configuration_on_the_48_site_lattice():
    # One 24-site class linear and staggered, the other doubled: both weights of note §4.
    spec = importlib.util.spec_from_file_location("adw_ref", ROOT / "scripts" / "replay_adw_cosmological_reference.py")
    ref = importlib.util.module_from_spec(spec)
    sys.modules["adw_ref"] = ref
    spec.loader.exec_module(ref)
    nbr, _ = mc.staggered_torus(4, mc.COUNTEREXAMPLE)
    edges = [(v, nbr[v][axis]) for v in range(12) for axis in range(4)]
    loops, factors = ref.two_factor_loop_sum(24, edges)
    assert (loops, factors) == (15526746, 94362)
    weight = (3 / 16) ** 24 * -297024 * (3 / 1024) ** 12 * loops
    assert -7e-36 < weight < -6e-36


def test_staggered_tori_that_cover_the_cube_are_positive():
    rows = {row["cells"]: row for row in mc.tori_table(4, 8, 16, cube_covers=True, by_orbit=True)}
    assert sorted(rows) == [8, 16]
    assert rows[8]["tori"] == 1 and rows[8]["values"] == [38016]
    assert rows[16]["tori"] == 7 and rows[16]["values"] == [13510656, 22603776]
    assert all(row["negative_weight"] == 0 and row["skipped"] == 0 for row in rows.values())
    # One member of the 24-cell row and one of the 32-cell row, on thin rectangular tori.
    assert n_of(mc.staggered((6, 2, 2, 2))) == 7046332416
    assert n_of(mc.staggered((8, 2, 2, 2))) == 3982930477056


def test_axis_orbits_carry_one_value():
    doubled = [[[2 * x for x in row] for row in f] for f in mc.hermite_forms(3, 3)]
    orbits = {tuple(mc.axis_orbit(f)) for f in doubled}
    assert sorted(len(o) for o in orbits) == [3, 4, 6]
    assert all(list(map(list, member)) in doubled for o in orbits for member in o)
    full = mc.tori_table(4, 5, 9)
    grouped = mc.tori_table(4, 5, 9, by_orbit=True)
    for a, b in zip(full, grouped, strict=True):
        assert (a["tori"], a["negative_weight"], a["values"]) == (b["tori"], b["negative_weight"], b["values"])
        assert {v: sorted(f) for v, f in _by_value(4, a["cells"], False).items()} == {
            v: sorted(f) for v, f in _by_value(4, a["cells"], True).items()
        }


def _by_value(dim, cells, by_orbit):
    out = {}
    done = set()
    for form in mc.hermite_forms(dim - 1, cells):
        key = tuple(map(tuple, form))
        if mc.staggered_torus(dim, form) is None or key in done:
            continue
        orbit = mc.axis_orbit(form) if by_orbit else [key]
        done.update(orbit)
        value = mc.count(*mc.staggered_torus(dim, form))[0]
        out.setdefault(value, []).extend(orbit)
    return out


@pytest.mark.slow
def test_staggered_tori_with_24_cells_that_cover_the_cube_are_positive():
    (row,) = mc.tori_table(4, 24, 24, max_states=6_000_000, cube_covers=True, by_orbit=True)
    assert row["tori"] == 13 and row["skipped"] == 0 and row["negative_weight"] == 0
    assert row["values"] == [3760490496, 7046332416, 69831131136]


def test_guards():
    with pytest.raises(ValueError):
        mc.count([[1, 1], [0, 0]], [0, 0])
    assert len(mc.PRIMES) == 12 and mc.PRIMES[0] == 2**31 - 1 and len(set(mc.PRIMES)) == 12
    with pytest.raises(mc.TooWide):
        mc.count(*mc.two_axis(set(mc.LINES[:8]), set(mc.LINES[::2])), max_states=10)


def test_hermite_forms_count_sublattices():
    # sublattices of Z^2 of index n: sigma(n); of Z^3 of index 4: 35
    assert [len(mc.hermite_forms(2, n)) for n in (1, 2, 3, 4, 6)] == [1, 3, 4, 7, 12]
    assert len(mc.hermite_forms(3, 4)) == 35


@pytest.mark.slow
def test_counterexample_by_direct_enumeration():
    nbr, _ = mc.staggered_torus(4, mc.COUNTEREXAMPLE)
    assert mc.enumerate_colourings(nbr) == (-297024, 753600, 1050624)


@pytest.mark.slow
def test_twelve_cell_tori():
    (row,) = mc.tori_table(4, 12, 12)
    assert row["tori"] == 298 and row["negative_weight"] == 36 and row["zero"] == 0
    assert row["values"][:2] == [-297024, -24576]


@pytest.mark.slow
def test_three_dimensional_two_axis_family_has_exactly_four_negative_members():
    negative = []
    for first in range(256):
        for second in range(256):
            graph = mc.two_axis(
                {(b, r) for b in range(4) for r in range(2) if first >> (2 * b + r) & 1},
                {(a, r) for a in range(4) for r in range(2) if second >> (2 * a + r) & 1},
                tiles=1,
            )
            value = mc.count(*graph)[0]
            assert value != 0
            if value < 0:
                negative.append((first, second, value))
    assert sorted(negative) == [(102, 102, -1680), (102, 153, -1680), (153, 102, -1680), (153, 153, -1680)]
