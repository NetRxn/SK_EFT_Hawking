"""The count of conserved magnetic fluxes, computed from explicit generators."""

import numpy as np
import pytest

from src.gauge_erasure import (
    center_dimension,
    commutator_dimension,
    conserved_flux_count,
    is_abelian,
    so,
    standard_model,
    su,
    u,
)


@pytest.mark.parametrize("n", range(2, 7))
def test_su_has_no_flux(n):
    g = su(n)
    assert g.dim == n**2 - 1
    assert commutator_dimension(g) == n**2 - 1
    assert conserved_flux_count(g) == 0


@pytest.mark.parametrize("n", range(1, 7))
def test_u_has_one_flux(n):
    g = u(n)
    assert g.dim == n**2
    assert conserved_flux_count(g) == 1
    assert is_abelian(g) == (n == 1)


def test_so_two_is_abelian_and_larger_so_have_no_flux():
    assert conserved_flux_count(so(2)) == 1
    for n in range(3, 8):
        assert so(n).dim == n * (n - 1) // 2
        assert conserved_flux_count(so(n)) == 0


def test_standard_model_has_one_flux():
    g = standard_model()
    assert g.dim == 12
    assert commutator_dimension(g) == 11
    assert conserved_flux_count(g) == 1


@pytest.mark.parametrize("g", [u(1), u(3), su(2), su(4), so(5), standard_model()], ids=lambda g: g.name)
def test_count_is_the_dimension_of_the_center(g):
    assert conserved_flux_count(g) == center_dimension(g)


def _exterior_derivative(functional, X, Y, h=1e-3):
    """(d l(F))_012 at the origin for A_0 = X, A_1 = x_2 Y, A_2 = A_3 = 0."""
    def A(x):
        zero = np.zeros_like(X)
        return [X, x[2] * Y, zero, zero]

    def d(f, mu, x):
        e = np.zeros(4)
        e[mu] = h
        return (f(x + e) - f(x - e)) / (2 * h)

    def F(mu, nu):
        def value(x):
            a = A(x)
            return functional(d(lambda y: A(y)[nu], mu, x) - d(lambda y: A(y)[mu], nu, x)
                              + a[mu] @ a[nu] - a[nu] @ a[mu])
        return value

    x0 = np.zeros(4)
    return d(F(1, 2), 0, x0) + d(F(2, 0), 1, x0) + d(F(0, 1), 2, x0)


def test_trace_is_closed_and_other_functionals_are_not():
    X, Y = np.array([[0, 1], [-1, 0]], complex), np.array([[0, 1j], [1j, 0]])
    bracket = X @ Y - Y @ X
    assert abs(_exterior_derivative(np.trace, X, Y)) < 1e-9

    def entry(m):
        return m[0, 0].imag
    assert entry(bracket) != 0
    assert _exterior_derivative(entry, X, Y) == pytest.approx(entry(bracket), rel=1e-9)


@pytest.mark.parametrize("build, n", [(su, 1), (u, 0), (so, 1)])
def test_invalid_size(build, n):
    with pytest.raises(ValueError):
        build(n)
