"""Pin the exact evidence of the covering sign survey for the pure-cosmological ADW reference."""

from fractions import Fraction as Fr

import pytest

from scripts.research import adw_covering_sign_survey as survey

N = survey.N_Q4


def test_dense_contraction_reproduces_the_tiled_cube():
    assert survey.contract(survey.q4_graph()) == 38016


def test_kempe_classes_of_the_tiled_cube_carry_one_sign_each():
    classes = survey.kempe_classes_q4()
    assert classes == {(41088, 1): 1, (384, -1): 8}
    # the signed count is the signed sum of class sizes
    assert sum(size * sign * count for (size, sign), count in classes.items()) == N


def test_relabelling_by_a_colouring_multiplies_the_count_by_its_sign():
    assert survey.relabelled_cube_count(+1) == N
    assert survey.relabelled_cube_count(-1) == -N


def test_one_odd_line_reduces_to_the_two_edge_rule():
    result = survey.two_axis_family((survey.LINES[0],))
    assert result["negatives"] == 0 and result["zeros"] == 0
    # no odd line of the second axis: two cubes joined by one line, two cubes untouched
    assert Fr(result["exact"](0, 0), N**4) == Fr(1, 4)


def test_two_odd_lines_are_positive_for_every_pattern_and_match_the_ring_survey():
    result = survey.two_axis_family((survey.LINES[0], (2, 0, 0)))
    assert result["negatives"] == 0 and result["zeros"] == 0
    assert result["min"] == 12624186310656 and result["argmin"] == (105, 105)
    # one odd line of the second axis in each half is a ring of four cubes
    ring = {Fr(result["exact"](1 << j, 1 << k), N**4) for j in range(8) for k in range(8)}
    assert min(ring) == Fr(1000621, 256158936) and max(ring) == Fr(1, 216)


def test_exact_form_is_symmetric_and_positive_on_the_diagonal():
    result = survey.two_axis_family((survey.LINES[0], (1, 1, 1)))
    assert result["min"] == 11476093894656
    for q1, q2 in ((3, 200), (105, 150), (17, 17)):
        assert result["exact"](q1, q2) == result["exact"](q2, q1)
    assert all(result["exact"](q, q) > 0 for q in range(0, 256, 5))


def test_fixed_boundary_amplitude_takes_both_signs():
    # positivity of the family is not termwise: one crossing coefficient changes sign with the pattern
    lines = (survey.LINES[0], (1, 0, 1))
    assert survey.amplitude_signs(lines, (0, 1, 1, 0)) == (223, 32)
    assert survey.amplitude_signs(lines, (0, 0, 1, 1)) == (256, 0)


def test_pairing_basis_and_loop_counts():
    three = list(survey.pairings(list(range(4))))
    assert len(three) == 3 and len(list(survey.pairings(list(range(8))))) == 105
    assert [survey.loop_count(three[0], p, 4) for p in three] == [2, 1, 1]


@pytest.mark.slow
def test_three_odd_lines_are_positive_for_every_pattern():
    result = survey.two_axis_family((survey.LINES[0], (2, 1, 1), (3, 0, 1)))
    assert result["negatives"] == 0 and result["zeros"] == 0
    assert result["min"] == 2956949397504


@pytest.mark.slow
def test_four_odd_lines_are_positive_for_every_pattern():
    result = survey.two_axis_family((survey.LINES[0], (1, 1, 1), (2, 0, 1), (3, 1, 1)))
    assert result["negatives"] == 0 and result["zeros"] == 0
    assert result["min"] == 919021080576 and result["argmin"] == (105, 150)


def test_first_line_placements_represent_the_family():
    assert [len(survey.placements(k)) for k in (2, 3, 4)] == [15, 105, 455]
    # An odd translation with both tiled-axis reflections carries one placement to the other.
    # It permutes the patterns, so the tables agree as multisets: same minimum, same total.
    moved = survey.two_axis_family(((1, 1, 1), (2, 0, 1)))
    fixed = survey.two_axis_family((survey.LINES[0], (1, 1, 0)))
    assert moved["min"] == fixed["min"] and moved["negatives"] == 0

    def total(result):
        return sum(result["exact"](q1, q2) for q1 in range(256) for q2 in range(256))

    assert total(moved) == total(fixed)
    assert moved["exact"](1, 2) != fixed["exact"](1, 2)  # not the same table entry by entry
