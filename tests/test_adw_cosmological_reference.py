"""Exact checks of the pure-cosmological ADW covering reference.

Each test pins one statement of docs/references/ADW_Cosmological_Covering_Reference.md to
the replay in scripts/replay_adw_cosmological_reference.py. Arithmetic is exact throughout.
"""

from fractions import Fraction as Fr

import pytest

from scripts import replay_adw_cosmological_reference as ref

Q4_EDGES = [(v, v ^ (1 << mu)) for v in range(16) for mu in range(4) if not (v >> mu) & 1]


def test_gamma_matrices_satisfy_the_clifford_relation():
    for a in range(4):
        for b in range(4):
            anti = ref.madd(ref.mmul(ref.GAMMA[a], ref.GAMMA[b]), ref.mmul(ref.GAMMA[b], ref.GAMMA[a]))
            expect = ref.mscale(ref.block(ref.I2, ref.Z2, ref.Z2, ref.I2), ref.g(2 if a == b else 0))
            assert anti == expect


def test_one_site_quartic_matches_the_recorded_coefficient():
    assert ref.one_site_quartic() == [Fr(25, 128), Fr(25, 128)]


def test_anchor_kernels():
    # local_kernels asserts 16 E[T_x T_x] = 16 E[T_y T_y] = delta K and the vector decomposition
    C, t = ref.local_kernels()
    assert C == [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]
    assert t == -48


def test_two_site_direct_extraction_matches_the_reduced_classes():
    direct = ref.two_site_direct()
    assert direct["I[D0 D1]"] == Fr(1, 8) ** 4 * (-48) ** 2 * 24 * (-1) == Fr(-27, 2)
    assert direct["I[D0^2]"] == direct["I[D1^2]"] == 24 * Fr(1, 8) ** 4 * (2**4 * 54) == Fr(81, 16)
    assert direct["c2"] == Fr(-135, 16)


def test_relative_coframe_sign_is_a_symmetry_not_a_mutant():
    assert ref.two_site_direct(second_sign=+1)["c2"] == Fr(-135, 16)


@pytest.mark.parametrize(
    "kwargs, value",
    [
        ({"misplaced_gamma": True}, Fr(81, 8)),
        ({"merge_anchors": True}, Fr(-81, 4)),
        ({"square_factor": Fr(1)}, Fr(-27, 8)),
    ],
)
def test_two_site_mutants_are_rejected(kwargs, value):
    got = ref.two_site_direct(**kwargs)["c2"]
    assert got == value and got != Fr(-135, 16)


def test_tiled_cube_signed_count_and_bond_form():
    n_q4 = ref.eps_network(ref.q4_graph())
    assert n_q4 == 38016
    # the kernel C as bond form gives (det C)^(n/2) N_G; here n = 16 and det C = -1
    form = {0: (0, 1), 1: (1, 1), 2: (3, -1), 3: (2, -1)}
    assert ref.eps_network(ref.q4_graph(), form=form) == n_q4
    # the count is a genuinely signed sum: some colourings carry a minus sign
    assert ref._unsigned(ref.q4_graph()) == 44160


def test_two_cut_cube_tensor_closes_to_the_cube_count():
    for cuts in ([(0, 0), (1, 0)], [(0, 0), (1, 12)]):
        al, be, ga, et = ref.two_cut_coefficients(cuts)
        assert et == 0
        assert 16 * al + 4 * be + 4 * ga == 38016


def test_doubled_centre_loop_sums_and_exact_sixteen_site_coefficient():
    assert ref.two_factor_loop_sum(2, [(0, 1)] * 4) == (54, 6)
    W, count = ref.two_factor_loop_sum(16, Q4_EDGES)
    assert (W, count) == (317466, 2970)
    a_l = Fr(48**16 * 38016, 8**32)
    b_e = Fr(24**8 * 2**32 * W, 8**32)
    c16 = a_l + Fr(2, 2**8) * b_e
    assert c16 == Fr(26811829601909037, 70368744177664)
    assert c16 >= Fr(3**16, 2**47)  # the recorded lower bound


def test_odd_volume_has_no_link_parity_support():
    for volume in range(2, 9):
        assert ref.link_parity_support(volume) == (volume % 2 == 0)


def test_tree_connected_covering_is_connected():
    flipped = ref.tree_covering_L4()
    comps = ref.components(ref.torus_covering(4, flipped))
    assert len(flipped) == 15 and len(comps) == 1 and len(comps[0]) == 256
    assert len(ref.components(ref.torus_covering(4, set()))) == 16


def test_one_repaired_line_joins_two_cubes_with_ratio_one_quarter():
    # two-edge rule: N(G1 joined to G2 by one re-paired line) = N1 N2 / 4, by direct contraction
    nbr = ref.torus_covering(4, {(0, (0, 0, 0))})
    big = [c for c in ref.components(nbr) if len(c) != 16]
    assert len(big) == 1 and len(big[0]) == 32
    N = ref.eps_network(ref.subgraph(nbr, ref.cube_sorted(big[0], 4)), order=list(range(32)))
    assert Fr(N, 38016**2) == Fr(1, 4)


@pytest.mark.slow
def test_full_receipt_runs():
    out = ref.run(rings=False, verbose=False)
    assert out["coverings_L4"]["one line"]["ratio"] == "1/4"
    assert out["coverings_L4"]["two lines, same cube pair, adjacent"]["ratio"] == "53/243"
    assert out["coverings_L4"]["two lines, same cube pair, face diagonal"]["ratio"] == "2033/29403"
    assert out["coverings_L4"]["two lines, same cube pair, antipodal"]["ratio"] == "23/363"
    assert out["coverings_L4"]["tree-connected, all 256 sites"]["basis"].startswith("two-edge rule")
    assert out["coverings_L4"]["two lines, chain of three cubes"]["ratio"] == "1/16"
