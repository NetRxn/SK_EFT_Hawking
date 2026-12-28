"""Checks for scripts/research/adw_embedded_components.py.

Reference note: docs/references/ADW_Cosmological_Covering_Reference.md, section 7, items 10 to 12.
"""

from __future__ import annotations

import collections
import importlib.util
import itertools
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


ec = _load("adw_embedded_components")
mc = ec.mc

# The 13 values of connected two-sheeted coverings that embed in a rectangular lattice.
EMBEDDING_VALUES = [
    13510656,
    31647744,
    55072896,
    66070656,
    82089984,
    91570176,
    92320896,
    99926016,
    103458816,
    156801024,
    315211776,
    361304064,
    434006016,
]


# ---------------------------------------------------------------------------- tori


def test_tori_with_18_sites():
    classes = ec.bipartite_tori(18)
    assert list(classes.values()) == [64, 8]
    cyclic, negative = classes
    assert [list(r) for r in negative] == ec.NEGATIVE_TORUS
    result = ec.all_linear_total(ec.Torus(cyclic))
    assert (result["coverings"], result["negative_coverings"], result["total"]) == (64, 18, 768384)


def test_torus_admissibility():
    assert not ec.Torus([[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]]).admissible()  # neighbours coincide
    assert not ec.Torus([[1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1], [0, 0, 0, 17]]).admissible()  # odd row sums
    torus = ec.Torus(ec.NEGATIVE_TORUS)
    assert torus.admissible() and torus.sites == 18
    assert sorted(len(line) for _, line in torus.lines()) == [6] * 12


def test_one_covering_of_the_negative_torus_three_ways():
    torus = ec.Torus(ec.NEGATIVE_TORUS)
    nbr = [[None] * 4 for _ in range(torus.sites)]
    for axis, line in torus.lines():
        ec._pair_line(nbr, axis, line, 0)
    assert len(ec._components(nbr)) == 1
    value = mc.count(nbr, torus.parity)[0]
    assert mc.enumerate_colourings(nbr)[0] == value
    survey = _load("adw_covering_sign_survey")
    assert survey.contract(nbr) == value


def test_no_axis_reflection_preserves_the_negative_torus():
    form = ec.NEGATIVE_TORUS
    assert all(mc._reduce(tuple(row), form) == (0, 0, 0, 0) for row in form)
    for axis in range(4):
        images = [tuple(-c if i == axis else c for i, c in enumerate(row)) for row in form]
        assert any(mc._reduce(image, form) != (0, 0, 0, 0) for image in images)


@pytest.mark.slow
def test_all_linear_total_is_negative_on_an_18_site_torus():
    result = ec.all_linear_total(ec.Torus(ec.NEGATIVE_TORUS))
    assert result["coverings"] == 4096 and result["negative_coverings"] == 2304
    assert result["total"] == -18192384
    assert -0.31 < result["average_sign"] < -0.30


@pytest.mark.slow
def test_all_linear_totals_on_16_and_20_site_tori():
    rows = {16: [], 20: []}
    for sites in rows:
        for form, size in ec.bipartite_tori(sites).items():
            result = ec.all_linear_total(ec.Torus(form), max_lines=16)
            rows[sites].append((size, (result["negative_coverings"], result["total"])))
    assert sorted(rows[16]) == [(2, (0, 1552711680)), (12, (4864, 564848640)), (24, (0, 8279040)), (48, (0, 979200))]
    assert sorted(rows[20]) == [(48, (0, 5756160)), (48, (48, 24734976)), (192, (30, 24065280))]


# ------------------------------------------------------------------- double covers


def test_gauge_fixing_and_the_trivial_covering():
    assert len(ec.EDGES) == 32 and len(ec.FREE_EDGES) == 17
    trivial = [0] * 32
    nbr, parity = ec.double_cover(trivial)
    assert sorted(len(c) for c in ec._components(nbr)) == [16, 16]
    assert mc.count(nbr, parity)[0] == mc.N_Q4**2 and ec.embeds(trivial)
    # Exchanging the sheets over one vertex changes the voltage but not the covering.
    voltage = ec.voltage_on(ec.NEGATIVE_DOUBLE_COVER)
    moved = list(voltage)
    for a in range(4):
        moved[ec.edge_index(6, a)] ^= 1
    assert moved != voltage and ec.gauge_fix(moved) == ec.gauge_fix(voltage)
    assert mc.count(*ec.double_cover(moved))[0] == mc.count(*ec.double_cover(voltage))[0]


def test_a_two_sheeted_covering_of_the_cube_with_negative_count():
    voltage = ec.voltage_on(ec.NEGATIVE_DOUBLE_COVER)
    nbr, parity = ec.double_cover(voltage)
    assert len(ec._components(nbr)) == 1
    assert all(parity[nbr[x][a]] != parity[x] and nbr[nbr[x][a]][a] == x for x in range(32) for a in range(4))
    # It covers the cube with the lifted labelling: axis a changes bit a of the vertex below.
    assert all(nbr[x][a] >> 1 == (x >> 1) ^ 1 << a for x in range(32) for a in range(4))
    assert mc.count(nbr, parity)[0] == -9616896
    assert not ec.embeds(voltage)
    assert sum(ec.cube_lifts_trivially(voltage, b, c) for b in range(4) for c in (0, 1)) == 1


def test_classes_of_two_sheeted_coverings_and_the_embedding_ones():
    classes = ec.double_cover_classes()
    assert len(classes) == 560 and sum(classes.values()) == 2**17
    embedding = [v for v in classes if ec.embeds(v)]
    assert len(embedding) == 14
    values = sorted(mc.count(*ec.double_cover(v))[0] for v in embedding)
    assert values == [*EMBEDDING_VALUES, mc.N_Q4**2]
    # An embedding covering is a single-axis re-pairing: after gauge fixing inside the two
    # 3-cubes of one axis, only edges of that axis carry voltage.
    for voltage in embedding:
        assert any(
            ec.cube_lifts_trivially(voltage, b, 0) and ec.cube_lifts_trivially(voltage, b, 1) for b in range(4)
        )


@pytest.mark.slow
def test_every_two_sheeted_covering_of_the_cube():
    classes = ec.double_cover_classes()
    rows = [(mc.count(*ec.double_cover(v))[0], size, ec.embeds(v)) for v, size in classes.items()]
    negative = [r for r in rows if r[0] < 0]
    assert len(negative) == 36 and not any(r[2] for r in negative)
    assert min(r[0] for r in negative) == -9616896 and max(r[0] for r in negative) == -13824
    assert not any(r[0] == 0 for r in rows)
    assert sorted(r[0] for r in rows if r[2]) == [*EMBEDDING_VALUES, mc.N_Q4**2]


@pytest.mark.slow
def test_negative_covering_by_compiled_enumeration():
    pytest.importorskip("numba")
    assert ec.enumerate_colourings_compiled(*mc.hypercube(4)) == (38016, 41088, 3072)
    assert ec.enumerate_colourings_compiled(*mc.staggered_torus(4, mc.COUNTEREXAMPLE)) == (-297024, 753600, 1050624)
    nbr, parity = ec.double_cover(ec.voltage_on(ec.NEGATIVE_DOUBLE_COVER))
    assert ec.enumerate_colourings_compiled(nbr, parity) == (-9616896, 60964224, 70581120)


@pytest.mark.slow
def test_negative_torus_total_by_compiled_enumeration():
    pytest.importorskip("numba")
    torus = ec.Torus(ec.NEGATIVE_TORUS)
    lines = torus.lines()
    total = negative = 0
    for shifts in itertools.product((0, 1), repeat=len(lines)):
        nbr = [[None] * 4 for _ in range(torus.sites)]
        for (axis, line), shift in zip(lines, shifts, strict=True):
            ec._pair_line(nbr, axis, line, shift)
        weight = -ec.enumerate_colourings_compiled(nbr, torus.parity)[0]  # (-1)^(18/2) N_G
        total += weight
        negative += weight < 0
    assert (total, negative) == (-18192384, 2304)


# ----------------------------------------------------------------------- site sets


def test_site_sets_with_one_sheet_are_the_cubes():
    sets = list(ec.site_sets(1))
    assert len(sets) == 16  # two positions per axis for a cube through the origin
    for fibre in sets:
        sites, forced, full = ec.lattice_lines(fibre)
        assert len(sites) == 16 and len(forced) == 32 and not full
        assert mc.count(*ec.lattice_graph(sites, forced, full, []))[0] == mc.N_Q4


def test_site_sets_with_two_sheets():
    by_full = collections.Counter(len(ec.lattice_lines(f)[2]) for f in ec.site_sets(2))
    assert sum(by_full.values()) == 2864
    assert max(by_full) == 8 and by_full[8] == 32
    # The 4 x 2 x 2 x 2 block: eight full lines along one axis, 2^8 pairings.
    block = next(f for f in ec.site_sets(2) if len(set(f.values())) == 1 and len(ec.lattice_lines(f)[2]) == 8)
    sites, forced, full = ec.lattice_lines(block)
    assert len({a for a, _ in full}) == 1
    values = set()
    for shifts in itertools.product((0, 1), repeat=8):
        nbr, parity = ec.lattice_graph(sites, forced, full, shifts)
        if len(ec._components(nbr)) == 1:
            values.add(mc.count(nbr, parity)[0])
    assert values <= set(EMBEDDING_VALUES) and 13510656 in values


def test_sampled_components_with_48_sites_are_positive():
    found = ec.sample_components(3, sets=25, pairings=3, seed=5)
    assert len(found) >= 25
    assert all(n == 48 and value > 0 for n, value in found.values())


def test_a_small_48_site_component_tiled_along_two_axes():
    nbr, parity = ec.two_axis_48()
    assert len(ec._components(nbr)) == 1 and len(nbr) == 48
    assert mc.count(nbr, parity)[0] == 8832129024


def test_a_line_met_in_two_separated_sites_is_refused():
    # Axis-0 lines meet this set in coordinates {0, 2}; every other line meets it in 2 adjacent sites.
    points = [(p0, a, b, c) for p0 in (0, 2) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    with pytest.raises(ValueError, match="separated"):
        ec.lattice_lines(ec.site_set(points))


@pytest.mark.slow
def test_every_32_site_component_of_the_lattice():
    values, cache, connected_sets = collections.Counter(), {}, 0
    for fibre in ec.site_sets(2):
        sites, forced, full = ec.lattice_lines(fibre)
        before = sum(values.values())
        for shifts in itertools.product((0, 1), repeat=len(full)):
            nbr, parity = ec.lattice_graph(sites, forced, full, shifts)
            if len(ec._components(nbr)) == 1:
                ((_, _, value),) = ec._component_values(nbr, parity, cache, labels=sites)
                values[value] += 1
        connected_sets += sum(values.values()) > before
    # Of the 2,864 site sets, the others carry two cubes for every pairing.
    assert connected_sets == 1792
    assert sum(values.values()) == 16800
    assert sorted(values) == EMBEDDING_VALUES


@pytest.mark.slow
def test_sampled_components_with_64_sites_are_positive():
    found = ec.sample_components(4, sets=150, pairings=3, seed=1)
    assert len(found) > 300
    assert all(value > 0 for _, value in found.values())
    assert {n for n, _ in found.values()} <= {48, 64}
