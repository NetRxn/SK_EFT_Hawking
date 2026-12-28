"""Everpresent Lambda (Model 1) simulated and compared with the DESI DR2 distances.

The recipe is that of arXiv:2304.03819, sections 4.1 and 4.2. The cosmological constant times the
volume `V` of the past light cone does a random walk whose step has standard deviation
`8 pi alpha sqrt(dV)`, and the expansion rate follows from the Friedmann equation. A history
starts at redshift `1e4`, with the volume before that taken from matter and radiation alone, and
ends without result when its squared expansion rate turns negative.

The logarithm of the scale factor advances in equal steps. Equal steps in the scale factor itself
are too coarse at early times: the volume of the light cone grows many times over in one step, and
too many histories end there. Steps of equal conformal time are an option.

The completed fraction depends on the kind and number of steps. The published fractions
(`PUBLISHED_COMPLETED`) are reproduced by 3000 logarithmic steps and also by 10000 conformal ones
(`CONFORMAL_COMPLETED`), so neither agreement is a test. Above an amplitude of about 0.009 the
fraction rises with finer steps, reaches a maximum and then falls. The maximum is near 700
logarithmic (`LOGARITHMIC_COMPLETED`) or 10000 conformal steps. The share of completed histories that fit does not change with the
step (`STEP_CHECK`).

Rates are in units of 100 km/s/Mpc. The comparison uses the shape of the distances only: one
scale is fitted for each history.
"""

from dataclasses import dataclass

import numpy as np

from src.core.constants import DESI_DR2_BAO

MATTER = 0.14
"""Matter density today times h squared, the value of the source."""

RADIATION = 4.15e-5
"""Density of photons and three light neutrinos today, times h squared."""


START = 1.0e-4
"""Scale factor at which the fluctuations start."""

STEPS = 3000
"""Default number of logarithmic steps between `START` and today."""

PUBLISHED_COMPLETED = {0.005: 0.9990, 0.01: 0.3228, 0.012: 0.0535}
"""Completed fraction by amplitude, from 10000 histories each: arXiv:2304.03819, figure 2."""


@dataclass(frozen=True)
class Histories:
    """Completed histories at the requested redshifts, one column for each history."""

    started: int
    redshifts: tuple[float, ...]
    rate: np.ndarray
    distance: np.ndarray

    @property
    def completed(self) -> int:
        """Number of histories that reached the present."""
        return self.rate.shape[1]

    @property
    def hubble_constant(self) -> np.ndarray:
        """Expansion rate today in km/s/Mpc; redshift 0 is always stored first."""
        return 100.0 * self.rate[0]


def _initial_moments(a_end: float) -> tuple[list[float], float]:
    """Moments of the past light cone at `a_end`, for matter and radiation from the start."""
    grid = np.linspace(0.0, a_end, 4001)
    mid, step = (grid[1:] + grid[:-1]) / 2, np.diff(grid)
    dtau = step / np.sqrt(MATTER * mid + RADIATION)
    tau = np.cumsum(dtau) - dtau / 2
    total = float(dtau.sum())
    return [float((mid**4 * dtau * (total - tau) ** k).sum()) for k in range(4)], total


def _conformal_grid(steps: int) -> np.ndarray:
    """Scale factors at `steps` equal steps of conformal time, for matter and radiation alone.

    The conformal time is `2 (sqrt(MATTER a + RADIATION) - sqrt(RADIATION)) / MATTER`.
    """
    low, high = np.sqrt(RADIATION), np.sqrt(MATTER + RADIATION)
    root = low + (high - low) * np.arange(1, steps + 1) / steps
    return (root**2 - RADIATION) / MATTER


def simulate(alpha: float, runs: int, rng: np.random.Generator,
             redshifts: tuple[float, ...] = (), steps: int = STEPS,
             conformal_steps: bool = False) -> Histories:
    """Run `runs` histories and keep the rate and comoving distance at `redshifts`.

    The steps are equal in the logarithm of the scale factor, or in the conformal time of matter
    and radiation if `conformal_steps` is set. Then `steps` counts them from the big bang.
    """
    wanted = (0.0, *redshifts)
    stored = [1.0 / (1.0 + z) for z in wanted]
    spaced = _conformal_grid(steps) if conformal_steps else np.geomspace(START, 1.0, steps + 1)
    grid = np.unique(np.concatenate([[START], spaced[(spaced > START) & (spaced < 1.0)], stored]))
    at_step: dict[int, list[int]] = {}
    for row, a in enumerate(stored):
        at_step.setdefault(int(np.searchsorted(grid, a)), []).append(row)
    rate = np.full((len(wanted), runs), np.nan)
    tau_at = np.full((len(wanted), runs), np.nan)

    start, total = _initial_moments(START)
    m0, m1, m2, m3 = (np.full(runs, value) for value in start)
    tau, walk, lam = np.full(runs, total), np.zeros(runs), np.zeros(runs)
    volume = 4.0 * np.pi / 3.0 * m3
    alive = np.arange(runs)

    def conformal(a: float) -> np.ndarray:
        return 1.0 / np.sqrt(MATTER * a + RADIATION + lam / 3.0 * a**4)

    for i in range(1, len(grid)):
        a0, a1 = grid[i - 1], grid[i]
        mid = (a0 + a1) / 2
        good = MATTER / a1**3 + RADIATION / a1**4 + lam / 3.0 > 0.0
        if not good.all():
            alive, m0, m1, m2, m3, tau, walk, lam, volume = (
                x[good] for x in (alive, m0, m1, m2, m3, tau, walk, lam, volume))
        g0, gm, g1 = conformal(a0), conformal(mid), conformal(a1)
        h = (a1 - a0) * (g0 + 4 * gm + g1) / 6
        w = (a1 - a0) * (a0**4 * g0 + 4 * mid**4 * gm + a1**4 * g1) / 6
        # moments of the light cone about the new time
        m3 = m3 + h * (3 * m2 + h * (3 * m1 + h * m0)) + w * h**3 / 4
        m2 = m2 + h * (2 * m1 + h * m0) + w * h**2 / 3
        m1 = m1 + h * m0 + w * h / 2
        m0 = m0 + w
        tau = tau + h
        new = 4.0 * np.pi / 3.0 * m3
        walk = walk + 8.0 * np.pi * alpha * np.sqrt(new - volume) * rng.standard_normal(len(alive))
        volume, lam = new, walk / new
        for row in at_step.get(i, ()):
            square = MATTER / a1**3 + RADIATION / a1**4 + lam / 3.0
            rate[row, alive] = np.sqrt(np.where(square > 0.0, square, np.nan))
            tau_at[row, alive] = tau

    done = np.isfinite(rate[0])
    return Histories(runs, wanted, rate[:, done], (tau_at[0] - tau_at)[:, done])


def bao_redshifts() -> tuple[float, ...]:
    """Redshifts of the DESI DR2 measurements."""
    return tuple(row[0] for key in ('isotropic', 'anisotropic') for row in DESI_DR2_BAO[key])


def bao_chi_squared(histories: Histories) -> np.ndarray:
    """Chi-squared of each history against the 13 DESI DR2 values, at its best scale."""
    row = {z: i for i, z in enumerate(histories.redshifts)}
    top = np.zeros(histories.completed)
    bottom, data = np.zeros(histories.completed), 0.0
    for z, dv, err in DESI_DR2_BAO['isotropic']:
        model = (z * histories.distance[row[z]] ** 2 / histories.rate[row[z]]) ** (1.0 / 3.0)
        top, bottom, data = top + model * dv / err**2, bottom + model**2 / err**2, data + (dv / err)**2
    for z, dm, dm_err, dh, dh_err, corr in DESI_DR2_BAO['anisotropic']:
        off = corr * dm_err * dh_err
        weight = np.linalg.inv([[dm_err**2, off], [off, dh_err**2]])
        model = np.array([histories.distance[row[z]], 1.0 / histories.rate[row[z]]])
        value = np.array([dm, dh])
        top = top + value @ weight @ model
        bottom = bottom + np.einsum('in,ij,jn->n', model, weight, model)
        data += float(value @ weight @ value)
    return data - top**2 / bottom


@dataclass(frozen=True)
class Series:
    """Outcome of the histories simulated for one amplitude.

    Batch `b` uses the generator `default_rng([seed, b])` and starts `BATCH` histories.
    `as_good` counts chi-squared below that of flat LambdaCDM, 10.539, and the other three counts
    use 20, 30 and 100.
    """

    alpha: float
    steps: int
    seed: int
    batches: int
    completed: int
    best: float
    as_good: int
    below_20: int
    below_30: int
    below_100: int


BATCH = 20000
"""Histories started in each batch."""

RESULTS = (
    Series(0.005, 3000, 100, 50, 999606, 17.7261, 0, 5, 19, 958),
    Series(0.006, 3000, 101, 50, 990969, 10.119, 1, 10, 46, 2066),
    Series(0.007, 3000, 102, 50, 940209, 9.8772, 2, 23, 90, 2784),
    Series(0.008, 3000, 103, 50, 798058, 8.1522, 1, 13, 67, 2669),
    Series(0.009, 3000, 104, 50, 566363, 6.777, 1, 13, 58, 1944),
    Series(0.01, 3000, 105, 50, 320701, 11.4931, 0, 6, 23, 1021),
    Series(0.011, 3000, 106, 50, 141990, 19.4178, 0, 2, 10, 439),
    Series(0.012, 3000, 107, 50, 49489, 7.6292, 2, 2, 3, 114),
)
"""Eight amplitudes with a million histories each. `tests/test_everpresent_lambda.py` repeats one batch."""

STEP_CHECK = (
    Series(0.007, 1000, 200, 15, 282555, 10.4979, 1, 7, 16, 787),
    Series(0.007, 3000, 201, 15, 281882, 14.7622, 0, 4, 25, 821),
    Series(0.007, 10000, 202, 15, 278999, 14.8412, 0, 5, 25, 802),
    Series(0.009, 1000, 203, 15, 179664, 11.2239, 0, 3, 12, 629),
    Series(0.009, 3000, 204, 15, 170087, 16.9195, 0, 3, 14, 569),
    Series(0.009, 10000, 205, 15, 153681, 12.3418, 0, 5, 16, 531),
    Series(0.01, 1000, 206, 15, 109917, 23.9522, 0, 0, 4, 333),
    Series(0.01, 3000, 207, 15, 96413, 15.271, 0, 2, 9, 325),
    Series(0.01, 10000, 208, 15, 78842, 18.6904, 0, 1, 4, 237),
)
"""Three amplitudes with 1000, 3000 and 10000 steps. Finer steps end more histories, but the share
of the completed ones that fit does not change within the counting error."""

CONFORMAL_STEPS = (1000, 3000, 10000, 30000, 100000)
CONFORMAL_BATCHES = 5
CONFORMAL_COMPLETED = {
    0.005: (80724, 98671, 99887, 99951, 99953),
    0.01: (15525, 28463, 32211, 29429, 24959),
    0.012: (3666, 5829, 5444, 3912, 2451),
}
"""Completed histories out of `CONFORMAL_BATCHES * BATCH` with `CONFORMAL_STEPS` steps of equal
conformal time. Batch `b` at position `i, j` of the table uses `default_rng([300 + 10 * i + j, b])`."""

LOGARITHMIC_COMPLETED = {100: 15213, 300: 33806, 700: 37239, 1000: 36669}
"""Completed histories out of `CONFORMAL_BATCHES * BATCH` at amplitude 0.01, by number of logarithmic
steps. Batch `b` at position `j` uses `default_rng([340 + j, b])`."""
