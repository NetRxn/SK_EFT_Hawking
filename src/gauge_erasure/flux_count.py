"""Conserved magnetic fluxes of a gauge theory.

A linear functional l on the gauge algebra g gives the two-form l(F). It is closed
for every gauge field exactly when l vanishes on all commutators. The number of
conserved fluxes is therefore dim g - dim [g, g], and for a compact group this is the
dimension of the center. Charged matter does not change it.

The functions below compute the count from explicit generators.

Lean: MagneticFluxCount.fluxClosed_iff,
MagneticFluxCount.finrank_flux_add_finrank_commutators,
MagneticFluxCount.finrank_flux_su, MagneticFluxCount.finrank_flux_u,
MagneticFluxCount.finrank_flux_standardModel

References:
    Grozdanov, Hofman, Iqbal, PRD 95, 096003 (2017), arXiv:1610.07392
    Gaiotto, Kapustin, Seiberg, Willett, JHEP 02, 172 (2015), arXiv:1412.5148
"""

from dataclasses import dataclass

import numpy as np

_TOL = 1e-10


@dataclass(frozen=True)
class GaugeAlgebra:
    """A real Lie algebra of skew-Hermitian matrices, given by a basis."""

    name: str
    basis: tuple

    @property
    def dim(self) -> int:
        return len(self.basis)


def u(n: int) -> GaugeAlgebra:
    """The algebra u(n) of skew-Hermitian n x n matrices."""
    if n < 1:
        raise ValueError(f"u(n) needs n >= 1, got {n}")
    diagonal = []
    for i in range(n):
        m = np.zeros((n, n), dtype=complex)
        m[i, i] = 1j
        diagonal.append(m)
    return GaugeAlgebra(f"u({n})", tuple(diagonal + _off_diagonal(n)))


def su(n: int) -> GaugeAlgebra:
    """The algebra su(n) of traceless skew-Hermitian n x n matrices."""
    if n < 2:
        raise ValueError(f"su(n) needs n >= 2, got {n}")
    diagonal = []
    for i in range(n - 1):
        m = np.zeros((n, n), dtype=complex)
        m[i, i], m[i + 1, i + 1] = 1j, -1j
        diagonal.append(m)
    return GaugeAlgebra(f"su({n})", tuple(diagonal + _off_diagonal(n)))


def so(n: int) -> GaugeAlgebra:
    """The algebra so(n) of real antisymmetric n x n matrices."""
    if n < 2:
        raise ValueError(f"so(n) needs n >= 2, got {n}")
    return GaugeAlgebra(f"so({n})", tuple(_off_diagonal(n)[::2]))


def _off_diagonal(n: int) -> list:
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            real = np.zeros((n, n), dtype=complex)
            real[i, j], real[j, i] = 1, -1
            imag = np.zeros((n, n), dtype=complex)
            imag[i, j] = imag[j, i] = 1j
            out += [real, imag]
    return out


def direct_sum(*algebras: GaugeAlgebra) -> GaugeAlgebra:
    """The direct sum, as block-diagonal matrices."""
    sizes = [a.basis[0].shape[0] for a in algebras]
    basis = []
    for k, a in enumerate(algebras):
        start = sum(sizes[:k])
        for x in a.basis:
            m = np.zeros((sum(sizes), sum(sizes)), dtype=complex)
            m[start:start + sizes[k], start:start + sizes[k]] = x
            basis.append(m)
    return GaugeAlgebra(" + ".join(a.name for a in algebras), tuple(basis))


def _real_rows(matrices) -> np.ndarray:
    return np.array([np.concatenate([m.real.ravel(), m.imag.ravel()]) for m in matrices])


def commutator_dimension(algebra: GaugeAlgebra) -> int:
    """The dimension of [g, g], the span of all commutators."""
    b = algebra.basis
    brackets = [x @ y - y @ x for i, x in enumerate(b) for y in b[i + 1:]]
    if not brackets:
        return 0
    return int(np.linalg.matrix_rank(_real_rows(brackets), tol=_TOL))


def conserved_flux_count(algebra: GaugeAlgebra) -> int:
    """The number of conserved magnetic fluxes, dim g - dim [g, g].

    Lean: MagneticFluxCount.finrank_flux_add_finrank_commutators
    """
    return algebra.dim - commutator_dimension(algebra)


def center_dimension(algebra: GaugeAlgebra) -> int:
    """The dimension of the center of g.

    Lean: MagneticFluxCount.finrank_flux_eq_center
    """
    b = algebra.basis
    adjoint = np.array([
        np.concatenate([_real_rows([x @ y - y @ x])[0] for y in b]) for x in b
    ])
    return algebra.dim - int(np.linalg.matrix_rank(adjoint, tol=_TOL))


def is_abelian(algebra: GaugeAlgebra) -> bool:
    """Whether all commutators vanish."""
    return commutator_dimension(algebra) == 0


def standard_model() -> GaugeAlgebra:
    """The algebra su(3) + su(2) + u(1)."""
    return direct_sum(su(3), su(2), u(1))
