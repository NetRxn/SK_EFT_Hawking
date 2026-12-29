"""Exact finite controls for the TPM identities in #821.

All Boltzmann exponents here are integer multiples of log 2. Each matrix is
an integer numerator divided by sqrt(scale). Compute the reverse experiment
independently using the transpose (these fixtures are real). These checks
supply reference masses for Lean and do not test Lean elaboration.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product

TWO = Fraction(2)
HADAMARD = ((1, 1), (1, -1))


def _law(exponents, matrix, scale, observable):
    """Group the Born probabilities by the observed increment, including ties."""
    n = len(exponents)
    assert n and len(matrix) == n and all(len(row) == n for row in matrix)
    assert scale > 0
    for i, j in product(range(n), repeat=2):
        assert sum(row[i] * row[j] for row in matrix) == (scale if i == j else 0)

    weights = [TWO ** (-x) for x in exponents]
    partition = sum(weights)
    mass = defaultdict(Fraction)
    for f, row in enumerate(matrix):
        for i, entry in enumerate(row):
            if entry:
                mass[observable(i, f)] += weights[i] / partition * Fraction(entry**2, scale)
    assert sum(mass.values()) == 1
    return partition, dict(mass)


def _work(initial, final, beta, matrix, scale):
    z0, forward = _law([beta * e for e in initial], matrix, scale,
                       lambda i, f: final[f] - initial[i])
    z1, reverse = _law([beta * e for e in final], tuple(zip(*matrix)), scale,
                       lambda f, i: initial[i] - final[f])
    reflected = {-w: p for w, p in reverse.items()}
    uncorrected = {w: TWO ** (beta * w) * p for w, p in reflected.items()}
    assert forward == {w: z1 / z0 * p for w, p in uncorrected.items()}
    assert (forward == uncorrected) == (z0 == z1)
    return z0, z1, forward, reflected


def test_unequal_partitions_hadamard():
    z0, z1, forward, reflected = _work((0, 1), (0, 2), 1, HADAMARD, 2)
    assert (z0, z1) == (Fraction(3, 2), Fraction(5, 4))
    assert forward == {-1: Fraction(1, 6), 0: Fraction(1, 3),
                       1: Fraction(1, 6), 2: Fraction(1, 3)}
    assert reflected == {-1: Fraction(2, 5), 0: Fraction(2, 5),
                         1: Fraction(1, 10), 2: Fraction(1, 10)}
    assert forward[0] != reflected[0]


def test_zero_temperature_parameter_and_repeated_gaps():
    z0, z1, forward, reflected = _work((0, 1), (0, 2), 0, HADAMARD, 2)
    assert z0 == z1 == 2
    assert forward == reflected == dict.fromkeys((-1, 0, 1, 2), Fraction(1, 4))
    _, _, cyclic, _ = _work((0, 1), (0, 1), 1, HADAMARD, 2)
    assert cyclic == {-1: Fraction(1, 6), 0: Fraction(1, 2), 1: Fraction(1, 3)}
    # A uniform shift changes every work value, while the Gibbs law stays fixed.
    _, _, shifted, reverse = _work((0, 1), (2, 3), 1, ((1, 0), (0, 1)), 1)
    assert shifted == reverse == {2: 1}


def _exchange(levels, cycle):
    # Heat enters A. In units of log 2 the inverse temperatures are 2 and 1.
    states = list(product(range(levels), repeat=2))
    perm = dict(zip(cycle, cycle[1:] + cycle[:1]))
    assert all(sum(i) == sum(f) for i, f in perm.items())
    matrix = tuple(tuple(int(perm.get(i, i) == f) for i in states) for f in states)
    weights = [2 * a + b for a, b in states]

    def heat(i, f):
        return states[f][0] - states[i][0]

    z, forward = _law(weights, matrix, 1, heat)
    _, reverse = _law(weights, tuple(zip(*matrix)), 1, heat)
    assert forward == {-q: TWO ** (-q) * p for q, p in reverse.items()}
    return z, forward, reverse


def test_reciprocal_exchange_entropy_in_units_of_log_two():
    # On this support entropy production divided by log 2 equals heat into A.
    _, forward, reverse = _exchange(2, [(0, 1), (1, 0)])
    assert forward == reverse == {-1: Fraction(2, 15), 0: Fraction(3, 5), 1: Fraction(4, 15)}
    assert {-s: p for s, p in forward.items()} == {
        s: TWO ** (-s) * p for s, p in forward.items()
    }


def test_energy_conserving_cycle_needs_inverse():
    z, forward, reverse = _exchange(3, [(0, 2), (1, 1), (2, 0)])
    assert z == Fraction(147, 64)
    assert forward == {0: Fraction(119, 147), 1: Fraction(24, 147), -2: Fraction(4, 147)}
    assert reverse == {0: Fraction(119, 147), -1: Fraction(12, 147), 2: Fraction(16, 147)}
    assert -1 not in forward
