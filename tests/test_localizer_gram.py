"""Independent endpoint and elimination checks for the finite QWZ disk."""

import pytest

from scripts.research.localizer_gram import endpoint, exact, inertia


def test_scalar_schur_signs():
    # A negative 1x1 block and a 2x2 block with trace 1 and determinant -4.
    rows = [{0: (-4, 0)}, {1: (2, 0), 2: (1, -1)}, {1: (1, 1), 2: (-1, 0)}]
    assert inertia(rows)[:2] == (1, 2)
    # Complex block with determinant +1 and positive trace.
    assert inertia([{0: (1, 0), 1: (1, -1)}, {0: (1, 1), 1: (3, 0)}])[:2] == (2, 0)


def test_fail_closed():
    with pytest.raises(ValueError):
        endpoint(5, 38, 1)
    with pytest.raises(ValueError):
        inertia([{0: (1, 1)}])
    with pytest.raises(ValueError):
        inertia([{1: (1, 0)}, {}])
    with pytest.raises(ArithmeticError):
        inertia([{0: (1, 0), 1: (1, 0)}, {0: (1, 0), 1: (1, 0)}])
    with pytest.raises(ArithmeticError):
        exact((1, 3), 2)


def test_cross_gram_at_east_tip():
    # (4,0) has one outgoing link, with T_x T_x* = (I + sigma_y)/2.
    sites = [(x, y) for x in range(-4, 5) for y in range(-4, 5) if x * x + y * y < 25]
    start = 4 * sites.index((4, 0))
    a = endpoint(5, 39, 1)
    assert a[start][start] == (256 + 32 + 78, 0)
    assert a[start][start + 1] == (0, -78)
    assert a[start][start + 2] == (384, 0)


@pytest.mark.parametrize("sign", [-1, 1])
def test_radius_five(sign):
    assert inertia(endpoint(5, 39, sign))[:2] == (139, 137)
