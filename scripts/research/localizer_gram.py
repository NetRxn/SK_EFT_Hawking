"""Exact finite localizer bounds from the cross-edge Gram (issue #806).

Take the strict radius-five disk on the square lattice. The two-orbital
onsite term is sigma_z, with forward hoppings (-sigma_z - i sigma_j)/2
for j = x,y and reverse adjoints. Use kappa=3/8 and localizer

    [ H             kappa (X-iY) ]
    [ kappa (X+iY)       -H      ].

Result: signature +2 on every finite superset of this disk under the
following hypotheses. Permit any Hermitian perturbation of norm <= 1/8
inside the patch. Across the cut keep the specified nearest-neighbor
hoppings, dropping columns for absent exterior sites. Outside require
self-adjoint H and ||[X,H]|| + ||[Y,H]|| <= 2 in operator norm.

Indeed the exterior localizer D has D^2 >= alpha I, where
alpha = kappa^2 radius^2 - 2 kappa. Squaring gives the positive H^2
term and the position square plus the commutator off-diagonal blocks.
The bound persists on scaling the exterior H to zero, so D has balanced
inertia by the uncoupled position pairs. For full cut matrix B and any
retained columns C, the Schur correction satisfies

    -t BB* <= C D^-1 C* <= t BB*,     t^2 alpha >= 1, t > 0.

This uses CC* <= BB*. The endpoints below thus bracket the Schur
complement, including the perturbation. The lower endpoint's positive
subspace and upper endpoint's negative subspace remain definite for
every intermediate form. Their dimensions sum to the disk dimension,
so no nullity is possible. Block triangular congruence adds the balanced
exterior. The empty exterior works too.

In particular all onsite disorder of norm <= 1/8 works, since on the
whole lattice each directional commutator has Fourier multiplier of
norm one by Pauli anticommutation (sine and cosine coefficients).
Compression preserves that bound. One aperiodic mass perturbation is

    (2 * t(x) + t(y))/24,   t(j) = (-1)^popcount(abs(j)).

Its four values distinguish both signs. For every positive shift p,
compare t(2^k - p) and t(2^k) for arbitrarily large k. The first
popcount is k - popcount(p-1), while the second is one. Thus neither
axis admits a nonzero period, even in a joint translation.

This proves a finite signature at a fixed scale and center. A bulk
index interpretation needs separate hypotheses and an index theorem.
The radius-four control fails this sufficient test. It does not
establish that any actual completion changes the signature.
"""

from collections import defaultdict
from hashlib import sha256
from itertools import product


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def conj(a):
    return a[0], -a[1]


def mul(a, b):
    x, y = a
    u, v = b
    return x * u - y * v, x * v + y * u


def scale(t, a):
    return t * a[0], t * a[1]


def exact(a, d):
    x, r = divmod(a[0], d)
    y, s = divmod(a[1], d)
    if r or s:
        raise ArithmeticError("nonintegral bordered minor")
    return x, y


ZERO = (0, 0)
# Twice the forward hoppings, orbital row then column.
TX = (((-1, 0), (0, -1)), ((0, -1), (1, 0)))
TY = (((-1, 0), (-1, 0)), ((1, 0), (1, 0)))


def endpoint(radius, numerator, sign, mass=1):
    """256 times A ± [I/8 + (numerator/64) BB*]."""
    if radius < 3 or numerator <= 0 or sign not in (-1, 1):
        raise ValueError("invalid disk, exterior factor or sign")
    # alpha = (3/8)^2 radius^2 - (3/8) 2
    if numerator**2 * (9 * radius**2 - 48) < 64**3:
        raise ValueError("exterior factor too small")
    sites = [
        (x, y)
        for x, y in product(range(-radius, radius + 1), repeat=2)
        if x * x + y * y < radius * radius
    ]
    base = {site: 4 * j for j, site in enumerate(sites)}
    rows = [dict() for _ in range(4 * len(sites))]
    cross = defaultdict(list)
    for (x, y), start in base.items():
        for block, orb in product(range(2), repeat=2):
            i = start + 2 * block + orb
            h = 1 - 2 * block
            rows[i][i] = (h * (1 - 2 * orb) * mass * 256 + sign * 32, 0)
            rows[i][start + 2 * (1 - block) + orb] = (96 * x, -h * 96 * y)
            for dx, dy, t in ((1, 0, TX), (0, 1, TY)):
                for step in (1, -1):
                    target = (x + step * dx, y + step * dy)
                    for other in range(2):
                        coeff = t[orb][other] if step == 1 else conj(t[other][orb])
                        j = 2 * block + other
                        if target in base:
                            rows[i][base[target] + j] = scale(128 * h, coeff)
                        else:
                            cross[target, j].append((i, scale(h, coeff)))
    for column in cross.values():
        for (i, u), (j, v) in product(column, repeat=2):
            rows[i][j] = add(
                rows[i].get(j, ZERO), scale(sign * numerator, mul(u, conj(v)))
            )
    return rows


def inertia(rows):
    """Exact scalar Schur pivots. Fail closed if no nonzero diagonal remains.

    Each stored entry is a Gaussian integer divided by the signed leading
    minor at its last update. Lift to the latest minor only on demand.
    """
    a = {i: {} for i in range(len(rows))}
    for i, row in enumerate(rows):
        for j, z in row.items():
            if (
                j not in a
                or rows[j].get(i, ZERO) != conj(z)
                or any(type(x) is not int for x in z)
            ):
                raise ValueError("expected Hermitian Gaussian integers")
            if z != ZERO:
                a[i][j] = (z, 1)
    previous = 1
    positive = negative = 0
    trace = sha256()

    def lift(i, j):
        value, den = a[i].get(j, (ZERO, 1))
        if value == ZERO or den == previous:
            return value
        return exact(scale(previous, value), den)

    while a:
        k = min(
            (i for i, row in a.items() if i in row),
            key=lambda i: (len(a[i]), i),
            default=None,
        )
        if k is None:
            raise ArithmeticError("no scalar pivot")
        pivot, imag = lift(k, k)
        if imag or not pivot:
            raise ArithmeticError("invalid pivot")
        if pivot * previous > 0:
            positive += 1
        else:
            negative += 1
        trace.update(f"{k} {pivot:x}\n".encode())
        adj = sorted(i for i in a[k] if i != k)
        v = {j: lift(k, j) for j in adj}
        for ix, i in enumerate(adj):
            del a[i][k]
            for j in adj[ix:]:
                new = exact(
                    add(scale(pivot, lift(i, j)), scale(-1, mul(conj(v[i]), v[j]))),
                    previous,
                )
                if new == ZERO:
                    a[i].pop(j, None)
                    a[j].pop(i, None)
                else:
                    a[i][j] = (new, pivot)
                    a[j][i] = (conj(new), pivot)
        del a[k]
        previous = pivot
    return positive, negative, trace.hexdigest()


if __name__ == "__main__":
    for radius, num, mass, expected in (
        (4, 53, 1, ((87, 93), (95, 85))),
        (5, 39, 1, ((139, 137), (139, 137))),
        (6, 31, 1, ((219, 217), (219, 217))),
        (5, 39, 3, ((138, 138), (138, 138))),
    ):
        for sign, counts in zip((-1, 1), expected, strict=True):
            result = inertia(endpoint(radius, num, sign, mass))
            if result[:2] != counts:
                raise ArithmeticError((radius, mass, sign, result))
            print(radius, num, mass, sign, *result, flush=True)
