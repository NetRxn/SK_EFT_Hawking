"""Sign survey for all-linear covering components of the pure-cosmological ADW reference.

    uv run python scripts/research/adw_covering_sign_survey.py              # classes, relabelling, two lines (about a minute)
    uv run python scripts/research/adw_covering_sign_survey.py --lines 3    # all 105 placements (about twelve minutes)
    uv run python scripts/research/adw_covering_sign_survey.py --lines 4 --sample 10

The signed count N_G of an all-linear component G is the sum over proper 4-edge-colourings
of the product over sites of the sign of the map axis -> colour. The reduction and its
status are in docs/references/ADW_Cosmological_Covering_Reference.md. This script records
exact evidence on the open question whether N_G >= 0 for every lattice component:

* the sign of a colouring is constant on Kempe classes, and the classes of the tiled cube;
* relabelling the axes by a colouring g multiplies N_G by the sign of g, so the sign is a
  property of the labelling and not of the graph;
* the two-axis family at L = 4 (four cubes in one coordinate plane, tiled in the other two
  axes) with k odd lines of the first axis and every pattern of the 16 lines of the second.

Counts are integers carried in float64, exact below 2^53. Every half-lattice coefficient
stays far below that (the rounded coefficients are asserted to); products of two halves are
formed in Python integers, so the sign of every entry of the family is decided exactly.
"""

from __future__ import annotations

import argparse
import itertools
import random
import time

import numpy as np

N_Q4 = 38016

EPS = np.zeros((4, 4, 4, 4))
for _p in itertools.permutations(range(4)):
    _s = 1
    for _i in range(4):
        for _j in range(_i + 1, 4):
            if _p[_i] > _p[_j]:
                _s = -_s
    EPS[_p] = _s


# ---------------------------------------------------------------------------
# Dense contraction of a closed network of site tensors
# ---------------------------------------------------------------------------


def _edge(nbr, v, mu):
    w = nbr[v][mu]
    return (min(v, w), max(v, w), mu)


def greedy_order(nbr):
    """Vertex order that keeps the set of open edges small."""
    done, frontier, order = set(), set(), []
    while len(order) < len(nbr):
        best = None
        for v in range(len(nbr)):
            if v in done:
                continue
            closing = sum(1 for mu in range(4) if _edge(nbr, v, mu) in frontier)
            key = (4 - 2 * closing, -closing, v)
            if best is None or key < best:
                best = key
        v = best[2]
        for mu in range(4):
            frontier ^= {_edge(nbr, v, mu)}
        done.add(v)
        order.append(v)
    return order


def contract(nbr, cap=12):
    """N for the axis-labelled 4-regular graph ``nbr[v][mu]`` (axis-mu neighbour of v)."""
    frontier, state = [], np.array(1.0)
    for v in greedy_order(nbr):
        edges = [_edge(nbr, v, mu) for mu in range(4)]
        sa = [frontier.index(e) for e in edges if e in frontier]
        ta = [i for i, e in enumerate(edges) if e in frontier]
        state = np.tensordot(state, EPS, axes=(sa, ta))
        frontier = [e for e in frontier if e not in edges] + [e for i, e in enumerate(edges) if i not in ta]
        if len(frontier) > cap:
            raise MemoryError(f"open-edge count {len(frontier)} exceeds the cap {cap}")
    assert not frontier
    value = float(state)
    assert abs(value) < 2**53
    return int(round(value))


def q4_graph():
    return [[v ^ (1 << mu) for mu in range(4)] for v in range(16)]


# ---------------------------------------------------------------------------
# Kempe classes of the tiled cube, and relabelling
# ---------------------------------------------------------------------------

Q4_EDGES = [(v, v ^ (1 << mu), mu) for v in range(16) for mu in range(4) if not (v >> mu) & 1]
_EDGE_ID = {}
for _i, (_a, _b, _mu) in enumerate(Q4_EDGES):
    _EDGE_ID[(_a, _mu)] = _EDGE_ID[(_b, _mu)] = _i
Q4_INCIDENT = [[_EDGE_ID[(v, mu)] for mu in range(4)] for v in range(16)]


def q4_colourings():
    """All proper 4-edge-colourings of the 4-cube, as tuples indexed like ``Q4_EDGES``."""
    out, col, used = [], [-1] * 32, [set() for _ in range(16)]

    def rec(i):
        if i == 32:
            out.append(tuple(col))
            return
        a, b, _ = Q4_EDGES[i]
        for c in range(4):
            if c not in used[a] and c not in used[b]:
                col[i] = c
                used[a].add(c)
                used[b].add(c)
                rec(i + 1)
                used[a].discard(c)
                used[b].discard(c)

    rec(0)
    return out


def colouring_sign(colouring):
    sign = 1
    for v in range(16):
        sign *= int(EPS[tuple(colouring[e] for e in Q4_INCIDENT[v])])
    return sign


def kempe_classes_q4():
    """{(class size, sign): number of classes} for the tiled cube.

    A Kempe switch exchanges two colours along one alternating cycle. It transposes the
    colours at every vertex of an even cycle, so the sign is constant on a class; the
    function asserts that.
    """
    cols = q4_colourings()
    index = {c: i for i, c in enumerate(cols)}
    parent = list(range(len(cols)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    adjacent = [[f for v in Q4_EDGES[e][:2] for f in Q4_INCIDENT[v] if f != e] for e in range(32)]
    for ci, c in enumerate(cols):
        for c1, c2 in itertools.combinations(range(4), 2):
            seen = set()
            for start in range(32):
                if c[start] not in (c1, c2) or start in seen:
                    continue
                cycle, stack = [start], [start]
                seen.add(start)
                while stack:
                    e = stack.pop()
                    for f in adjacent[e]:
                        if c[f] in (c1, c2) and f not in seen:
                            seen.add(f)
                            cycle.append(f)
                            stack.append(f)
                switched = list(c)
                for e in cycle:
                    switched[e] = c1 + c2 - c[e]
                ra, rb = find(ci), find(index[tuple(switched)])
                if ra != rb:
                    parent[ra] = rb
    classes = {}
    for ci in range(len(cols)):
        classes.setdefault(find(ci), []).append(ci)
    summary = {}
    for members in classes.values():
        signs = {colouring_sign(cols[i]) for i in members}
        assert len(signs) == 1
        key = (len(members), signs.pop())
        summary[key] = summary.get(key, 0) + 1
    return summary


def relabelled_cube_count(sign=-1):
    """N for the 4-cube with its axes relabelled by a proper colouring of the given sign."""
    colouring = next(c for c in q4_colourings() if colouring_sign(c) == sign)
    nbr = [[None] * 4 for _ in range(16)]
    for e, (a, b, _) in enumerate(Q4_EDGES):
        nbr[a][colouring[e]] = b
        nbr[b][colouring[e]] = a
    return contract(nbr)


# ---------------------------------------------------------------------------
# Two-axis family at L = 4
# ---------------------------------------------------------------------------
#
# Sites (x_mu, x_nu, r, t) with x_mu, x_nu in Z_4 and r, t in {0, 1}; the last two axes are
# tiled. A line of the first axis is (x_nu, r, t); a line of the second is (x_mu, r, t).
# Cutting at the reflection planes of the first axis leaves the half x_mu in {0, 1}. An odd
# line of the first axis crosses both planes and gives the half two open legs. Each rung
# (fixed x_nu) of the half is a dense tensor in its eight second-axis legs.

LINES = [(x, r, t) for x in range(4) for r in range(2) for t in range(2)]


def rung_tensor(x_nu, odd, leg_colour):
    sites = [(xm, r, t) for xm in range(2) for r in range(2) for t in range(2)]
    state, frontier = np.array(1.0), []
    for v, (xm, r, t) in enumerate(sites):
        index, axes = [], []
        if (x_nu, r, t) in odd:
            index.append(leg_colour[(xm, x_nu, r, t)])
        else:
            index.append(slice(None))
            axes.append(("first", r, t))
        index += [slice(None)] * 3
        axes += [("open", v), ("third", xm, t), ("fourth", xm, r)]
        tensor = EPS[tuple(index)]
        sa = [frontier.index(e) for e in axes if e in frontier]
        ta = [i for i, e in enumerate(axes) if e in frontier]
        state = np.tensordot(state, tensor, axes=(sa, ta))
        frontier = [e for e in frontier if e not in axes] + [e for i, e in enumerate(axes) if i not in ta]
    assert len(frontier) == 8 and all(e[0] == "open" for e in frontier)
    return np.transpose(state, sorted(range(8), key=lambda i: frontier[i][1]))


def half_value(rungs, q):
    """Half-lattice amplitude for the pattern q of its eight second-axis lines (bit j odd).

    An even line bonds rungs 0-1 and 2-3; an odd line bonds rungs 1-2 and 3-0.
    """
    odd = [j for j in range(8) if q >> j & 1]
    even = [j for j in range(8) if not q >> j & 1]

    def mat(tensor):
        return np.transpose(tensor, even + odd).reshape(4 ** len(even), 4 ** len(odd))

    if len(odd) <= 4:
        return float(np.sum((mat(rungs[0]).T @ mat(rungs[1])) * (mat(rungs[2]).T @ mat(rungs[3])).T))
    return float(np.sum((mat(rungs[0]) @ mat(rungs[3]).T) * (mat(rungs[1]) @ mat(rungs[2]).T)))


def pairings(items):
    if not items:
        yield []
        return
    for i in range(1, len(items)):
        for rest in pairings(items[1:i] + items[i + 1 :]):
            yield [(items[0], items[i]), *rest]


def loop_count(p1, p2, n):
    n1 = {a: b for pair in p1 for a, b in (pair, pair[::-1])}
    n2 = {a: b for pair in p2 for a, b in (pair, pair[::-1])}
    seen, count = set(), 0
    for start in range(n):
        if start in seen:
            continue
        count += 1
        x = start
        while x not in seen:
            seen.add(x)
            seen.add(n1[x])
            x = n2[n1[x]]
    return count


def two_axis_family(odd_lines):
    """All 256 x 256 pairs of half-patterns for the given odd lines of the first axis.

    With k <= 4 odd lines each half is an O(4)-invariant tensor on 2k legs, a combination of
    pairings. Colouring the pairs of one pairing with distinct colours reads off its
    coefficient, so N(q, q') = a_q K a_q' with K[pi, pi'] = 4^(loops of pi and pi').
    """
    odd_lines = tuple(odd_lines)
    assert 1 <= len(odd_lines) <= 4
    legs = [(xm, *line) for line in odd_lines for xm in (0, 1)]
    n = len(legs)
    basis = list(pairings(list(range(n))))
    gram = [[4 ** loop_count(p, p2, n) for p2 in basis] for p in basis]
    coeff = []
    for pairing in basis:
        colour = [0] * n
        for c, (a, b) in enumerate(pairing):
            colour[a] = colour[b] = c
        rungs = [rung_tensor(x, set(odd_lines), dict(zip(legs, colour))) for x in range(4)]
        coeff.append([int(round(half_value(rungs, q))) for q in range(256)])
    assert max(abs(v) for row in coeff for v in row) < 2**53 // len(basis)
    rungs = [rung_tensor(x, set(odd_lines), dict.fromkeys(legs, 0)) for x in range(4)]
    for q in (0, 37, 105, 255):  # all legs one colour reads the sum of all coefficients
        assert int(round(half_value(rungs, q))) == sum(row[q] for row in coeff)

    def exact(q1, q2):
        return sum(coeff[i][q1] * gram[i][j] * coeff[j][q2] for i in range(len(basis)) for j in range(len(basis)))

    a = np.array(coeff, dtype=object).T  # exact Python integers
    values = a.dot(np.array(gram, dtype=object)).dot(a.T)
    flat = [(int(values[i, j]), i, j) for i in range(256) for j in range(256)]
    smallest, q1, q2 = min(flat)
    assert smallest == exact(q1, q2)
    return {
        "odd_lines": odd_lines,
        "negatives": sum(v < 0 for v, _, _ in flat),
        "zeros": sum(v == 0 for v, _, _ in flat),
        "min": smallest,
        "argmin": (q1, q2),
        "exact": exact,
    }


def amplitude_signs(odd_lines, colours):
    """(positive, negative) counts of the half-lattice amplitude over the 256 patterns, for
    fixed colours on the crossing legs (ordered line by line, x_mu = 0 then 1)."""
    legs = [(xm, *line) for line in odd_lines for xm in (0, 1)]
    rungs = [rung_tensor(x, set(odd_lines), dict(zip(legs, colours))) for x in range(4)]
    values = [int(round(half_value(rungs, q))) for q in range(256)]
    return sum(v > 0 for v in values), sum(v < 0 for v in values)


def placements(k):
    """Placements of k odd lines with the first line fixed.

    Translations of x_nu and the reflections of the two tiled axes act transitively on the 16
    lines of the first axis and map the family of all second-axis patterns to itself, so
    these represent every placement.
    """
    return [(LINES[0], *rest) for rest in itertools.combinations(LINES[1:], k - 1)]


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--lines", type=int, default=2, choices=(1, 2, 3, 4), help="odd lines of the first axis")
    parser.add_argument("--sample", type=int, default=0, help="number of random placements (default: all)")
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    start = time.time()

    classes = kempe_classes_q4()
    assert classes == {(41088, 1): 1, (384, -1): 8}
    print("Kempe classes of the tiled cube (size, sign) -> count:", classes)
    assert relabelled_cube_count(-1) == -N_Q4 and contract(q4_graph()) == N_Q4
    print("tiled cube:", N_Q4, " relabelled by a negative colouring:", -N_Q4)

    todo = placements(args.lines)
    if args.sample:
        random.Random(args.seed).shuffle(todo)
        todo = todo[: args.sample]
    negatives, zeros, smallest = 0, 0, None
    for odd_lines in todo:
        result = two_axis_family(odd_lines)
        negatives += result["negatives"]
        zeros += result["zeros"]
        if smallest is None or result["min"] < smallest["min"]:
            smallest = result
    print(
        f"two-axis family, {args.lines} odd lines: {len(todo)} of {len(placements(args.lines))} placements, "
        f"{len(todo) * 256 * 256} pattern pairs, negatives = {negatives}, zeros = {zeros} (exact)"
    )
    print(
        f"smallest N = {smallest['min']} ~ {smallest['min'] / N_Q4**4:.4g} N_Q4^4 "
        f"at lines {smallest['odd_lines']}, half-patterns {smallest['argmin']}"
    )
    print(f"done in {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
