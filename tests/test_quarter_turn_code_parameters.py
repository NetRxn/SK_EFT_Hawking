"""Check the rebuilt quarter-turn code: counts, commutation and the number of logical qubits."""

import pytest

from scripts.research import quarter_turn_code_parameters as code


@pytest.mark.parametrize("L,J", [(4, 1), (4, 2), (4, 3), (6, 2)])
def test_parameters(L, J):
    result = code.code_parameters(L, J)
    assert result["n"] == 24 * L * L * J
    assert result["tetrahedra"] == 12 * L * L * J
    assert result["vertices"] == 2 * L * L * J
    assert result["k"] == 2


def test_smallest_published_instance():
    result = code.code_parameters(4, 2)
    assert (result["n"], result["k"]) == (768, 2)


def test_rank_and_commutation_helpers():
    assert code.rank_f2([0b011, 0b101, 0b110]) == 2
    assert code.all_commute([(0b11, 0), (0, 0b11)])
    assert not code.all_commute([(0b01, 0), (0, 0b01)])
