"""Exact regression controls for the D6, D1, D7 and D4 finite-model proofs."""

import cmath
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import prod
from operator import xor
from pathlib import Path
import re

from sympy import Matrix, Poly, Rational, symbols

ROOT = Path(__file__).resolve().parents[2]


def steane_controls():
    """Enumerate errors from the checked-in Boolean mask, in its own coordinate order."""
    source = (ROOT / "lean/SKEFTHawking/FaultTolerance/SteaneCode.lean").read_text()
    entries = re.findall(r"\| ⟨(\d), _⟩, ⟨(\d), _⟩ => (true|false)", source)
    assert len(entries) == 21
    rows = [
        sum(1 << int(j) for i, j, b in entries if int(i) == k and b == "true")
        for k in range(3)
    ]

    def syndrome(x, z, checks):
        return tuple((h & label).bit_count() % 2 for label in (x, z) for h in checks)

    for weight, count in ((1, 21), (2, 189)):
        detected = 0
        for sites in combinations(range(7), weight):
            for labels in product((1, 2, 3), repeat=weight):
                x = sum(1 << i for i, a in zip(sites, labels) if a & 1)
                z = sum(1 << i for i, a in zip(sites, labels) if a & 2)
                detected += any(syndrome(x, z, rows))
        assert detected == count

    span = {
        reduce(xor, subset, 0) for n in range(4) for subset in combinations(rows, n)
    }
    assert not any(syndrome(0b111, 0, rows)) and 0b111 not in span
    # Remove only the final Z check. The X stabilizer row span is unchanged.
    assert not any((h & 1).bit_count() % 2 for h in rows[:2]) and 1 not in span
    print(
        "PASS D6: 210 detected errors, weight-three logical, and a deleted-check counterexample"
    )


def noise_controls():
    """Compare the symmetrized vacuum and thermal moments with rational parameters."""
    for q, transmission, vacuum in product(
        (Fraction(1, 4), Fraction(2, 3)), (0, Fraction(2, 5), 1), (1, 3)
    ):
        population = q / (1 - q)
        full_input = vacuum * (1 + q) / (1 - q)
        alpha_sq, beta_sq = 1 / (1 - q), q / (1 - q)
        assert alpha_sq - beta_sq == 1 and beta_sq / alpha_sq == q
        # Vacuum input has <a a†>=1 and <a† a>=0. A passive receiver adds a vacuum port.
        full_output = vacuum * (transmission * (alpha_sq + beta_sq) + 1 - transmission)
        assert full_output - vacuum == 2 * vacuum * transmission * population
        assert full_output - transmission * full_input == vacuum * (1 - transmission)
        energy, bath_energy = 2, 7
        conductance = Fraction(vacuum, energy)
        one_sided_signal = 2 * (full_output - vacuum)
        one_sided_background = 4 * bath_energy * conductance
        assert one_sided_signal / one_sided_background == energy * transmission * population / bath_energy
    print(
        "PASS D1: transmitted excess and retained vacuum floor, including zero transmission"
    )


def binary_marginals(scopes, weights, target):
    """Return exact masses and the one-round repository belief from unit messages."""
    size = max(max(scope) for scope in scopes) + 1
    assignments = list(product((0, 1), repeat=size))
    exact, belief = [], []
    for x in (0, 1):
        fixed = [state for state in assignments if state[target] == x]
        exact.append(sum(prod(f(state) for f in weights) for state in fixed))
        belief.append(
            prod(
                sum(f(state) for state in fixed)
                for scope, f in zip(scopes, weights)
                if target in scope
            )
        )
    return exact, belief


def normalized(values):
    total = sum(values)
    return tuple(Fraction(v, total) for v in values) if total else None


def bp_controls():
    left = lambda s: ((2, 1), (1, 3))[s[0]][s[1]]
    right = lambda s: ((4, 1), (2, 5))[s[1]][s[2]]
    path = [(0, 1), (1, 2)]
    exact, belief = binary_marginals(path, [left, right], 1)
    assert (
        exact == [15, 28]
        and belief == [60, 112]
        and normalized(exact) == normalized(belief)
    )
    # At an endpoint one round sees only the incident factor and is not exact.
    exact, belief = binary_marginals(path, [left, right], 0)
    assert exact == [17, 26] and belief == [6, 8]
    assert normalized(exact) != normalized(belief)
    # Two nonzero factors with incompatible supports have no normalizable belief.
    supports = [lambda s: int(s[1] == 0), lambda s: int(s[1] == 1)]
    exact, belief = binary_marginals(path, supports, 1)
    assert normalized(exact) is None and normalized(belief) is None

    # Each incident factor sums independently over the variables outside its scope.
    star = [(0, 1), (0, 2), (0, 3)]
    factors = [lambda s, j=j: 1 + s[0] + j * s[j] for _, j in star]
    exact, belief = binary_marginals(star, factors, 0)
    assert normalized(exact) == normalized(belief)
    bad = lambda s: left(s) * (1 + s[2])
    exact, belief = binary_marginals(path, [bad, right], 1)
    assert normalized(exact) != normalized(belief)

    edge = lambda a, b: 2 if a == b else 1
    triangle = list(product((0, 1), repeat=3))
    weights = [prod(edge(s[i], s[(i + 1) % 3]) for i in range(3)) for s in triangle]
    pair = [
        sum(w for s, w in zip(triangle, weights) if s[:2] == state)
        for state in product((0, 1), repeat=2)
    ]
    assert normalized(pair) == (
        Fraction(5, 14),
        Fraction(1, 7),
        Fraction(1, 7),
        Fraction(5, 14),
    )
    assert Fraction(sum(weights), 6**3) == Fraction(7, 54)
    # Unit messages leave the edge factor itself as the pair belief.
    edge_belief = normalized([edge(a, b) for a, b in product((0, 1), repeat=2)])
    assert edge_belief == (Fraction(1, 3), Fraction(1, 6), Fraction(1, 6), Fraction(1, 3))
    assert all(x != y for x, y in zip(normalized(pair), edge_belief))
    for i, j in ((0, 1), (1, 2), (2, 0)):
        for target, bit in product(range(3), (0, 1)):
            # The unit bundle is fixed for every factor-to-variable coordinate.
            assert sum(Fraction(edge(s[i], s[j]), 6)
                       for s in triangle if s[target] == bit) == 1
    print(
        "PASS D7: path and star normalization, zero mass, nonlocal factor and loopy pair controls"
    )


def ising_controls():
    """Compute all ordered double-braid traces modulo z^8+1 and perturb one channel."""
    z = symbols("z")
    modulus = Poly(z**8 + 1, z)
    dim = (1, z**2 - z**6, 1)
    twice_s = ((1, dim[1], 1), (dim[1], 0, -dim[1]), (1, -dim[1], 1))

    def fusion(a, b):
        if a == 0 or b == 0:
            return [max(a, b)]
        if a == b:
            return [0, 2] if a == 1 else [0]
        return [1]

    def braid(a, b, c, mutant):
        if a == 0 or b == 0:
            return 1
        if a == b == 1:
            return -(z**7) if c == 0 else z ** (2 if mutant else 3)
        return -1 if a == b == 2 else -(z**4)

    def differences(mutant):
        for a, b in product(range(3), repeat=2):
            trace = sum(
                dim[c] * braid(a, b, c, mutant) * braid(b, a, c, mutant)
                for c in fusion(a, b)
            )
            yield (a, b), Poly(trace - twice_s[a][b], z).rem(modulus)

    assert all(v.is_zero for _, v in differences(False))
    assert [p for p, v in differences(True) if not v.is_zero] == [(1, 1)]
    # Both paths through the first pair end at sigma after the third fusion.
    assert [c for intermediate in fusion(1, 1) for c in fusion(intermediate, 1)] == [1, 1]
    reduce_poly = lambda value: Poly(value, z).rem(modulus).as_expr()
    # The nine traces see only squared phases. These identities fix the phases themselves.
    vacuum, fermion, mixed = (braid(1, 1, 0, False), braid(1, 1, 2, False),
                              braid(1, 2, 1, False))
    assert [reduce_poly(p**2) for p in (vacuum, fermion)] == [-(z**6), z**6]
    half_root = Rational(1, 2) * dim[1]
    assert reduce_poly(half_root * (1 + mixed) - vacuum**2) == 0
    assert reduce_poly(half_root * (1 - mixed) - vacuum * fermion) == 0
    # At the primitive root exp(i pi/8) the table is sqrt(2) sin(pi (a+1)(b+1)/4).
    root = cmath.exp(1j * cmath.pi / 8)
    for a, b in product(range(3), repeat=2):
        value = complex(Poly(twice_s[a][b], z).eval(root))
        assert abs(value - 2**0.5 * cmath.sin(cmath.pi * (a + 1) * (b + 1) / 4)) < 1e-12
    f_matrix = Rational(1, 2) * dim[1] * Matrix([[1, 1], [1, -1]])
    r_matrix = Matrix.diag(vacuum, fermion)
    r_inverse = Matrix.diag(z, -(z**5))
    assert (r_matrix * r_inverse).applyfunc(reduce_poly) == Matrix.eye(2)
    second_inverse = (f_matrix * r_inverse * f_matrix).applyfunc(reduce_poly)
    word = (r_matrix * second_inverse) ** 2
    ordinary = reduce_poly(word.trace())
    assert ordinary == -1
    weighted = reduce_poly(dim[1] * ordinary)
    assert weighted == -dim[1] and reduce_poly(weighted * f_matrix[0, 0]) == -1
    assert reduce_poly(dim[1]**3 - 2 * dim[1]) == 0
    print(
        "PASS D4: all nine traces agree with 2S, phase mutation fails, figure-eight closure and unlink agree"
    )


if __name__ == "__main__":
    steane_controls()
    noise_controls()
    bp_controls()
    ising_controls()
