"""Invariant order parameters of the lattice model with a composite tetrad, and their measurement.

The weight of the auxiliary field `h` (one 4 by 4 matrix `h[x, mu, a]` at each site) is

    exp(-sum h^2 / 4g) det(A^T A + m^2)^(1/4).

On a lattice of even extent `A` joins even to odd sites through a block `B`, and the fermion factor
is `det(B B^T + m^2)^(1/2)`. `simulate` uses this determinant itself, by a Cholesky factorization,
so it needs neither pseudofermions nor a rational approximation. The gauge links are one.

The averaged tetrad changes sign under a local symmetry of the weight and carries no information
(`VestigialLatticeWeight.lean`). Two invariant quantities are measured: the diagonal part of the
traceless metric and the traceless product of two components on one link. `order_ratios` divides
each by its value for independent Gaussian links of the same variance. Long-range order makes the
ratio grow in proportion to the volume.

`SMALL_LATTICE` and `LARGE_LATTICE` are the results of runs. The first are runs of `simulate`. The
second are the `L8mlx_m0.05` runs of `hs_rhmc_mlx.py`.
"""

from dataclasses import dataclass

import numpy as np
from scipy.linalg import cho_factor, cho_solve

from src.core.constants import MAJORANA_GAMMA_8x8, MAJORANA_J1

COUPLING = np.real(np.array([MAJORANA_J1 @ MAJORANA_GAMMA_8x8[a] for a in range(4)])).astype(float)
"""Real 8 by 8 matrices that multiply `h[x, mu, a]` on each link."""

OMELYAN = 0.1931833
"""Coefficient of the second-order minimum-norm integrator."""

STARTS = ('disordered', 'metric', 'tetrad')


class Lattice:
    """Action and force on a periodic lattice of even extent `size`, with identity links."""

    def __init__(self, size: int, g: float, mass: float):
        if size % 2:
            raise ValueError('the extent must be even')
        self.volume, self.g, self.mass = size**4, g, mass
        shape = (size,) * 4
        x = np.array(np.unravel_index(np.arange(self.volume), shape)).T
        parity = x.sum(1) % 2
        self.even, self.odd = np.flatnonzero(parity == 0), np.flatnonzero(parity == 1)
        self.half = self.volume // 2
        self.position = np.empty(self.volume, int)
        self.position[self.even] = self.position[self.odd] = np.arange(self.half)
        self.neighbor = np.empty((self.volume, 4), int)
        for mu in range(4):
            y = x.copy()
            y[:, mu] = (y[:, mu] + 1) % size
            self.neighbor[:, mu] = np.ravel_multi_index(y.T, shape)

    def block(self, h: np.ndarray) -> np.ndarray:
        """The block of the fermion matrix from odd to even sites."""
        n, pos = self.half, self.position
        out = np.zeros((n, 8, n, 8))
        link = np.einsum('xma,aij->xmij', h, COUPLING)
        for mu in range(4):
            out[pos[self.even], :, pos[self.neighbor[self.even, mu]], :] += link[self.even, mu]
            out[pos[self.neighbor[self.odd, mu]], :, pos[self.odd], :] -= (
                link[self.odd, mu].transpose(0, 2, 1))
        return out.reshape(8 * n, 8 * n)

    def _factor(self, block: np.ndarray):
        square = block @ block.T
        square[np.diag_indices_from(square)] += self.mass**2
        return cho_factor(square, lower=True, check_finite=False)

    def action(self, h: np.ndarray) -> float:
        """Minus the logarithm of the weight."""
        factor, _ = self._factor(self.block(h))
        return float((h**2).sum() / (4 * self.g) - np.log(np.diag(factor)).sum())

    def force(self, h: np.ndarray) -> np.ndarray:
        """Minus the gradient of the action."""
        block, n, pos = self.block(h), self.half, self.position
        green = cho_solve(self._factor(block), block, check_finite=False).reshape(n, 8, n, 8)
        out = np.empty_like(h)
        for mu in range(4):
            out[self.even, mu] = np.einsum(
                'xij,aij->xa', green[pos[self.even], :, pos[self.neighbor[self.even, mu]], :], COUPLING)
            out[self.odd, mu] = -np.einsum(
                'xij,aji->xa', green[pos[self.neighbor[self.odd, mu]], :, pos[self.odd], :], COUPLING)
        return out - h / (2 * self.g)


def simulate(size: int, g: float, mass: float, discard: int, keep: int, seed: int,
             start: str = 'disordered', steps: int = 10, length: float = 1.5) -> dict[str, np.ndarray]:
    """Hybrid Monte Carlo. Returns the metric, the link products, the mean square and the energy errors."""
    if start not in STARTS:
        raise ValueError(f'start must be one of {STARTS}')
    lattice, rng = Lattice(size, g, mass), np.random.default_rng(seed)
    h = rng.normal(size=(lattice.volume, 4, 4)) * (2 * g) ** 0.5 * 1.1
    if start == 'metric':
        h = h * np.array([2.0, 0.55, 0.55, 0.55])[None, :, None]
    elif start == 'tetrad':
        h = 0.3 * h + 2.0 * np.eye(4)[None]
    metric, links, square, error = [], [], [], []
    action = lattice.action(h)
    for trajectory in range(discard + keep):
        p = rng.normal(size=h.shape)
        step = length * rng.uniform(0.8, 1.2) / steps
        energy, new = action + 0.5 * (p**2).sum(), h
        p = p + OMELYAN * step * lattice.force(new)
        for i in range(steps):
            new = new + 0.5 * step * p
            p = p + (1 - 2 * OMELYAN) * step * lattice.force(new)
            new = new + 0.5 * step * p
            p = p + (1 if i == steps - 1 else 2) * OMELYAN * step * lattice.force(new)
        new_action = lattice.action(new)
        change = new_action + 0.5 * (p**2).sum() - energy
        if rng.random() < np.exp(min(0.0, -change)):
            h, action = new, new_action
        if trajectory >= discard:
            metric.append(np.einsum('xma,xna->mn', h, h) / lattice.volume)
            links.append(np.einsum('xma,xmb->mab', h, h) / lattice.volume)
            square.append((h**2).mean())
            error.append(change)
    return {'metric': np.array(metric), 'links': np.array(links), 'square': np.array(square),
            'error': np.array(error)}


def _traceless(m: np.ndarray) -> np.ndarray:
    return m - np.eye(4) * np.trace(m, axis1=-2, axis2=-1)[..., None, None] / 4


def order_ratios(metric: np.ndarray, links: np.ndarray, square: float, volume: int) -> dict[str, float]:
    """Mean squares of the two invariant order parameters over their values for Gaussian links."""
    q, n = np.diagonal(_traceless(metric), axis1=-2, axis2=-1), _traceless(links)
    unit = square**2 / volume
    return {'diagonal': float((q**2).sum(-1).mean() / (24 * unit)),
            'link': float((n**2).sum((-3, -2, -1)).mean() / (72 * unit))}


@dataclass(frozen=True)
class Chain:
    """One independent run of `simulate` at `size=4, g=0.5, mass=0.025*sqrt(g), discard=100`.

    `square` is the mean square of one component over `2g`, and `area` is the mean of
    `exp(-energy error)`, which is 1 for a correct program.
    """

    seed: int
    start: str
    kept: int
    diagonal: float
    link: float
    square: float
    area: float


@dataclass(frozen=True)
class Coupling:
    """Runs at `L = 8`, `m = 0.05` and one coupling: mean and error over 16 replicas.

    The first 200 of 400 trajectories are dropped. The link product comes from the final states.
    """

    g: float
    diagonal: tuple[float, float]
    link: tuple[float, float]
    tetrad: tuple[float, float]
    square: float


SMALL_RATIO = 0.025
"""Mass over the root of the coupling in `SMALL_LATTICE`."""

LARGE_MASS = 0.05
REPLICAS = 16

SMALL_LATTICE = (
    Chain(11, 'disordered', 2500, 1.0652, 0.9871, 1.2507, 1.0199),
    Chain(12, 'disordered', 2500, 1.0312, 0.9952, 1.2500, 0.9933),
    Chain(13, 'disordered', 2500, 1.1164, 0.9999, 1.2497, 1.0101),
    Chain(14, 'disordered', 2500, 1.1064, 0.9937, 1.2496, 0.9683),
    Chain(21, 'metric', 1250, 1.0598, 0.9961, 1.2504, 1.0109),
    Chain(22, 'metric', 1300, 1.0497, 1.0001, 1.2494, 0.9748),
    Chain(23, 'tetrad', 1250, 1.0625, 0.9859, 1.2481, 0.9925),
    Chain(24, 'tetrad', 1150, 1.0790, 0.9990, 1.2498, 0.9813),
)

LARGE_LATTICE = (
    Coupling(3.0, (0.904, 0.054), (1.002, 0.058), (1.042, 0.045), 1.2500),
    Coupling(4.0, (0.956, 0.088), (0.904, 0.041), (1.076, 0.072), 1.2499),
    Coupling(5.0, (1.192, 0.121), (1.005, 0.070), (0.978, 0.052), 1.2498),
    Coupling(6.0, (1.144, 0.129), (1.042, 0.059), (0.901, 0.044), 1.2484),
    Coupling(8.0, (0.886, 0.133), (1.013, 0.043), (1.015, 0.055), 1.2474),
)


def small_lattice_mean(name: str) -> tuple[float, float]:
    """Mean over the chains weighted by length, and its error from their spread."""
    x = np.array([getattr(c, name) for c in SMALL_LATTICE])
    w = np.array([c.kept for c in SMALL_LATTICE], float)
    w = w / w.sum()
    mean = float(w @ x)
    return mean, float((w @ (x - mean) ** 2 / (len(x) - 1)) ** 0.5)


def large_lattice_mean(name: str) -> tuple[float, float]:
    """Mean over all replicas of all couplings, and its error from the spread within each coupling."""
    x = np.array([getattr(c, name) for c in LARGE_LATTICE])
    return float(x[:, 0].mean()), float((x[:, 1] ** 2).sum() ** 0.5 / len(x))
