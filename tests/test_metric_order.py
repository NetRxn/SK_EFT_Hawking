"""Tests of the exact simulation of the composite-tetrad lattice model and of its order parameters."""

import numpy as np
import pytest

from src.vestigial.metric_order import (LARGE_LATTICE, LARGE_MASS, SMALL_LATTICE, SMALL_RATIO, Lattice,
                                        large_lattice_mean, order_ratios, simulate, small_lattice_mean)


@pytest.fixture(scope='module')
def lattice():
    return Lattice(2, 0.5, 0.2)


@pytest.fixture(scope='module')
def field():
    return np.random.default_rng(3).normal(size=(16, 4, 4))


def test_action_agrees_with_the_full_fermion_matrix():
    from src.vestigial.hs_rhmc import build_fermion_matrix_dense

    lattice, h = Lattice(4, 0.5, 0.2), np.random.default_rng(4).normal(size=(256, 4, 4))
    spin = np.broadcast_to(np.eye(8), (4, 4, 4, 4, 4, 8, 8))
    a = build_fermion_matrix_dense(h.reshape(4, 4, 4, 4, 4, 4), None, 4, spin)
    log_det = np.linalg.slogdet(a.T @ a + 0.04 * np.eye(len(a)))[1]
    assert lattice.action(h) == pytest.approx((h**2).sum() / 2 - log_det / 4, rel=1e-10)


def test_force_is_minus_the_gradient(lattice, field):
    direction = np.random.default_rng(5).normal(size=field.shape)
    e = 1e-5
    slope = (lattice.action(field + e * direction) - lattice.action(field - e * direction)) / (2 * e)
    assert (lattice.force(field) * direction).sum() == pytest.approx(-slope, rel=1e-6)


def test_weight_has_the_site_sign_symmetry_and_no_link_sign_symmetry(lattice, field):
    rng = np.random.default_rng(6)
    site = rng.choice([-1.0, 1.0], 16)
    signs = site[:, None] * site[lattice.neighbor]
    assert lattice.action(field * signs[..., None]) == pytest.approx(lattice.action(field), rel=1e-12)
    links = rng.choice([-1.0, 1.0], (16, 4, 1))
    assert abs(lattice.action(field * links) - lattice.action(field)) > 1e-3


def test_weight_depends_on_the_mass_over_the_root_of_the_coupling(field):
    one, two = Lattice(2, 0.5, 0.2), Lattice(2, 2.0, 0.4)
    other = np.random.default_rng(7).normal(size=field.shape)
    assert (two.action(2 * field) - two.action(2 * other)
            == pytest.approx(one.action(field) - one.action(other), rel=1e-10))


def test_ratios_are_one_for_gaussian_links_and_large_for_order():
    rng = np.random.default_rng(8)
    h = rng.normal(size=(4000, 256, 4, 4))
    metric = np.einsum('txma,txna->tmn', h, h) / 256
    links = np.einsum('txma,txmb->tmab', h, h) / 256
    r = order_ratios(metric, links, (h**2).mean(), 256)
    assert r['diagonal'] == pytest.approx(1, abs=0.04)
    assert r['link'] == pytest.approx(1, abs=0.02)
    tetrad = np.tile(np.eye(4), (256, 1, 1))
    metric, links = np.einsum('xma,xna->mn', tetrad, tetrad), np.einsum('xma,xmb->mab', tetrad, tetrad)
    r = order_ratios(metric[None] / 256, links[None] / 256, (tetrad**2).mean(), 256)
    assert r['diagonal'] == 0 and r['link'] > 100


def test_short_run_obeys_the_exact_mean_square():
    run = simulate(2, 0.5, 0.0, 50, 1500, 9, steps=6)
    square = run['square'][: 1500 // 25 * 25].reshape(-1, 25).mean(1)
    assert abs(square.mean() - 1.25) < 4 * square.std(ddof=1) / len(square) ** 0.5
    area = np.exp(-run['error'])
    assert abs(area.mean() - 1) < 4 * area.std() / len(area) ** 0.5


def test_values_quoted_in_the_paper():
    ratios = [LARGE_MASS / c.g**0.5 for c in LARGE_LATTICE]
    assert (round(min(ratios), 3), round(max(ratios), 3)) == (0.018, 0.029)
    assert min(ratios) < SMALL_RATIO < max(ratios)
    assert sorted(c.start for c in SMALL_LATTICE) == ['disordered'] * 4 + ['metric'] * 2 + ['tetrad'] * 2
    mean, error = small_lattice_mean('diagonal')
    assert 1.06 < mean < 1.09 and error < 0.015
    # An excess from long-range order would be 16 times larger on 8^4 sites.
    large, large_error = large_lattice_mean('diagonal')
    assert 1 + 16 * (mean - 1) - large > 10 * large_error
    for name in ('square', 'area'):
        value, error = small_lattice_mean(name)
        assert abs(value - {'square': 1.25, 'area': 1.0}[name]) < 2 * error
    assert [round(1 + 16 * (mean - 1), 1), round(large, 2), round(large_error, 2)] == [2.2, 1.02, 0.05]
    assert [round(x, 3) for x in small_lattice_mean('link')] == [0.994, 0.002]
    assert [round(x, 4) for x in small_lattice_mean('square')] == [1.2498, 0.0002]
    assert [round(x, 3) for x in small_lattice_mean('area')] == [0.995, 0.007]
    assert min(c.square for c in LARGE_LATTICE) > 1.247
    value, error = large_lattice_mean('tetrad')
    assert abs(value - 1) < 2 * error
