"""Independent controls for the finite patch and raw-bit query argument."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

import pytest

from scripts.research.toric_revealment import certificates, distance_bound, histogram, moment, tilted_sum


@pytest.mark.parametrize("exit_vertex,edges,paths", [((3, 0), 17, 7), ((2, 1), 18, 15)])
def test_patch_mass_and_limits(exit_vertex, edges, paths):
    size, path_count, counts = histogram(exit_vertex)
    assert (size, path_count) == (edges, paths)
    mass = Counter()
    for (faults, score), count in counts:
        mass[faults] += count
        assert score % 2 and -3 <= score <= min(13, faults)
    assert mass == {i: comb(edges, i) for i in range(edges + 1)}
    assert moment(exit_vertex, 0, 3) == Fraction(1, 27)
    assert moment(exit_vertex, 1, 3) == 3**9


def test_exact_replay_and_signed_orbits():
    baseline, results = certificates()
    assert baseline == Fraction(2153443413747940657080630767603742273,
                               2247557120000000000000000000000000000)
    for name, ceiling, m in (("iid", Fraction(124, 125), 23), ("bursts", Fraction(183, 200), 21)):
        value, upper, divisor, stride = results[name]
        target = Fraction(7, 10**7) if name == "iid" else Fraction(4, 10**16)
        assert 0 < distance_bound(200, stride, upper) < target
        assert distance_bound(9, stride, upper) == 1
        assert (upper, divisor) == (ceiling, m)
        assert isinstance(value, Fraction) and ceiling - Fraction(1, 1000) < value < ceiling < 1
    # At zero noise all exits have the same best score, independent of path counts.
    s = Fraction(7, 6)
    exits = [(x, y) for x, y in product(range(-3, 4), repeat=2) if abs(x) + abs(y) == 3]
    assert tilted_sum(0, 2, s) == sum(s**x for x, _ in exits) / 8


def test_short_transcripts_with_shared_flag():
    # On a five-cycle the two same-syndrome solutions are complements.
    # A majority of actual faults means the minimum-size decoder fails.
    # Query the burst first, then stop as soon as either majority is known.
    p, q = Fraction(1, 5), Fraction(1, 7)
    success = Counter()
    shifted = Counter()
    for burst, *bits in product(range(2), repeat=6):
        prob = (q if burst else 1 - q) * p**sum(bits) * (1 - p)**(5 - sum(bits))
        flips = [burst, burst, 0, 0, 0]
        for shift, law in ((0, success), (1, shifted)):
            faults = [x ^ y ^ shift for x, y in zip(bits, flips)]
            for k in range(3, 6):
                if sum(faults[:k]) >= 3:
                    break
                if k - sum(faults[:k]) >= 3:
                    law[k] += prob
                    break
    assert shifted.total() == 1 - success.total()
    for k in (3, 4, 5):
        assert shifted[k] >= (p / (1 - p))**k * success[k] > 0


def test_charge_crossing_two_segments_once():
    # Two segments, a shared burst on the two middle edges, and one
    # overlapping burst on the first two. Both XOR and OR are covered.
    for state in product(range(2), repeat=6):
        bits, (a, b) = state[:4], state[4:]
        sources = ((b,), (a, b), (a,), ())
        for combine in (any, lambda xs: sum(xs) % 2):
            errors = [combine((x, *flags)) for x, flags in zip(bits, sources)]
            score = sum(2 * sum(piece) - 2 for piece in (errors[:2], errors[2:]))
            assert score <= 2 * sum(bits) - 4 + 4 * (a + b)
    # A single shared Bernoulli(q) flip on two otherwise good edges
    # gives a joint tilt strictly above the product of the marginals.
    q, t = Fraction(1, 10), Fraction(3)
    assert q * t**2 + (1 - q) / t**2 > (q * t + (1 - q) / t)**2
