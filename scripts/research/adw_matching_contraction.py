"""Exact signed colouring count of an axis-labelled bipartite regular graph, in the matching basis.

For a d-regular bipartite graph whose edges carry axis labels 0..d-1, one of each at every
vertex, the count is

    N_G = sum over proper d-edge-colourings c of prod_x sgn(axis -> colour at x).

It is the contraction of one epsilon tensor per vertex along the edges. Put an upper epsilon
on the even vertices and a lower one on the odd vertices: every edge joins an upper index to
a lower index, so every partial contraction is an SL(d) invariant, and

    eps^{a_1 .. a_(d-1) c} eps_{b_1 .. b_(d-1) c} = sum_(sigma in S_(d-1)) sgn(sigma) prod_i delta^{a_i}_{b_sigma(i)}

turns a pair of vertices joined along one axis into a signed sum of perfect matchings between
its upper and lower legs. A partial contraction is therefore an integer combination of perfect
matchings between the open upper legs and the open lower legs. Joining an upper leg to a lower
leg merges two matched pairs, or closes a loop worth d. No pairing of two legs of the same
parity ever appears.

Arithmetic is exact: coefficients are carried modulo several primes below 2^31 and recombined.
The number of primes must cover the result; `count` asserts the bound that the caller passes.

The module also builds the graphs used in the reference note
docs/references/ADW_Cosmological_Covering_Reference.md: the two-axis family at L = 4, the
three-dimensional lattice 4^3, and the fully staggered covering on a general torus.

Run it for the checks recorded in the note:

    uv run python scripts/research/adw_matching_contraction.py
    uv run python scripts/research/adw_matching_contraction.py --tori 4 5 15
    uv run python scripts/research/adw_matching_contraction.py --sample 2000 --seed 11
"""

from __future__ import annotations

import argparse
import itertools
import math
import random
import time

import numpy as np

PRIMES = [2147483647, 2147483629, 2147483587, 2147483579, 2147483563, 2147483549]
N_Q4 = 38016


def signed_perms(k):
    return [
        (p, (-1) ** sum(p[i] > p[j] for i in range(k) for j in range(i + 1, k)))
        for p in itertools.permutations(range(k))
    ]


def crt(residues, primes):
    """The integer of smallest absolute value with the given residues."""
    x, m = 0, 1
    for r, p in zip(residues, primes):
        t = ((r - x) * pow(m, -1, p)) % p
        x, m = x + m * t, m * p
    return x - m if x > m // 2 else x


def _order(supers, sup_of, nbr, axes):
    """Greedy sweep from every start; keep the one with the smallest bound on the state count."""
    k = len(axes)
    nb = [[sup_of[nbr[v][a]] for v in pair for a in axes] for pair in supers]

    def greedy(start):
        done, seq = {start}, [start]
        legs = sum(1 for j in nb[start] if j != start)
        cost = math.factorial(legs // 2 + k)
        while len(seq) < len(supers):
            best = None
            for i in range(len(supers)):
                if i in done:
                    continue
                closed = sum(1 for j in nb[i] if j in done)
                if best is None or (-closed, i) < best[0]:
                    best = ((-closed, i), i, closed)
            _, i, closed = best
            cost += math.factorial((legs + 2 * k) // 2)
            legs += 2 * k - 2 * closed - sum(1 for j in nb[i] if j == i)
            done.add(i)
            seq.append(i)
        return cost, seq

    return min(greedy(s) for s in range(len(supers)))[1]


def count(nbr, parity, bound, pair_axis=None, max_states=30_000_000):
    """N_G and the largest number of matchings held at once.

    nbr[v][axis] is the neighbour of v along that axis; parity[v] is 0 or 1 and every edge
    joins a 0 to a 1. `bound` is an upper bound on |N_G|; it fixes the number of primes.
    """
    n, dim = len(nbr), len(nbr[0])
    pair_axis = dim - 1 if pair_axis is None else pair_axis
    k = dim - 1
    axes = [a for a in range(dim) if a != pair_axis]
    supers = [(v, nbr[v][pair_axis]) for v in range(n) if parity[v] == 0]
    for v in range(n):
        for a in range(dim):
            assert parity[nbr[v][a]] != parity[v] and nbr[nbr[v][a]][a] == v
    sup_of = {}
    for i, (e, o) in enumerate(supers):
        sup_of[e] = sup_of[o] = i
    primes, modulus = [], 1
    for p in PRIMES:
        if modulus > 2 * bound:
            break
        primes.append(p)
        modulus *= p
    assert modulus > 2 * bound, "bound too large for the available primes"
    pr = np.array(primes, dtype=np.int64)[:, None]
    perms = signed_perms(k)
    upper, lower = [], []  # open legs, each a (vertex, axis)
    match = np.zeros((1, 0), dtype=np.int16)  # match[s, u] = index into `lower`
    coef = np.ones((len(primes), 1), dtype=np.int64)
    processed, peak = set(), 1
    for i in _order(supers, sup_of, nbr, axes):
        e, o = supers[i]
        m = match.shape[1]
        blocks, coefs = [], []
        for perm, sign in perms:
            ext = np.empty((match.shape[0], m + k), dtype=np.int16)
            ext[:, :m] = match
            for j in range(k):
                ext[:, m + j] = m + perm[j]
            blocks.append(ext)
            coefs.append(coef if sign == 1 else (pr - coef) % pr)
        match, coef = np.concatenate(blocks), np.concatenate(coefs, axis=1)
        upper += [(e, a) for a in axes]
        lower += [(o, a) for a in axes]
        processed.add(i)
        joins = []
        for a in axes:
            w = nbr[e][a]
            if sup_of[w] in processed:
                joins.append(((e, a), (w, a)))
            w = nbr[o][a]
            if sup_of[w] in processed:
                joins.append(((w, a), (o, a)))
        for uleg, dleg in dict.fromkeys(joins):
            u, d = upper.index(uleg), lower.index(dleg)
            rows = np.arange(match.shape[0])
            direct = match[:, u] == d
            partner = np.argmax(match == d, axis=1)  # the upper leg matched to d
            match[rows, partner] = match[rows, u]  # a no-op where the two legs were matched
            coef = np.where(direct[None, :], (coef * dim) % pr, coef)
            match = np.delete(match, u, axis=1)
            match[match > d] -= 1
            del upper[u], lower[d]
        m = match.shape[1]
        if m:
            key = np.zeros(match.shape[0], dtype=np.uint64)
            for j in range(m):
                key = key * np.uint64(m) + match[:, j].astype(np.uint64)
            idx = np.argsort(key, kind="stable")
            key, match, coef = key[idx], match[idx], coef[:, idx]
            start = np.flatnonzero(np.concatenate(([True], key[1:] != key[:-1])))
            coef = np.add.reduceat(coef, start, axis=1) % pr
            match = match[start]
            keep = (coef != 0).any(axis=0)
            match, coef = match[keep], coef[:, keep]
            if match.shape[0] == 0:
                return 0, peak
        else:
            coef = coef.sum(axis=1, keepdims=True) % pr
            match = match[:1]
        peak = max(peak, match.shape[0])
        assert m <= 16, "more than 16 open upper legs: the key would overflow"
        assert match.shape[0] <= max_states, "too wide for the matching basis"
    assert not upper and not lower
    return crt([int(c) for c in coef[:, 0]], primes), peak


def enumerate_colourings(nbr):
    """(N_G, positive colourings, negative colourings) by direct backtracking. Independent of
    `count`; for small graphs only."""
    n, dim = len(nbr), len(nbr[0])
    edges = sorted({(min(v, nbr[v][a]), max(v, nbr[v][a]), a) for v in range(n) for a in range(dim)})
    incident = [[None] * dim for _ in range(n)]
    for i, (u, v, a) in enumerate(edges):
        incident[u][a] = incident[v][a] = i
    sign = dict(signed_perms(dim))
    colour, used, tally = [-1] * len(edges), [0] * n, [0, 0]

    def place(i):
        if i == len(edges):
            s = 1
            for v in range(n):
                s *= sign[tuple(colour[incident[v][a]] for a in range(dim))]
            tally[0 if s > 0 else 1] += 1
            return
        u, v, _ = edges[i]
        for c in range(dim):
            if not (used[u] >> c & 1 or used[v] >> c & 1):
                colour[i] = c
                used[u] |= 1 << c
                used[v] |= 1 << c
                place(i + 1)
                used[u] &= ~(1 << c)
                used[v] &= ~(1 << c)

    place(0)
    return tally[0] - tally[1], tally[0], tally[1]


def components(nbr):
    seen, sizes = set(), []
    for s in range(len(nbr)):
        if s in seen:
            continue
        size, stack = 0, [s]
        seen.add(s)
        while stack:
            v = stack.pop()
            size += 1
            for w in nbr[v]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        sizes.append(size)
    return sizes


# ---------------------------------------------------------------------------
# Graphs
# ---------------------------------------------------------------------------


def hypercube(dim):
    nbr = [[v ^ (1 << a) for a in range(dim)] for v in range(1 << dim)]
    return nbr, [bin(v).count("1") % 2 for v in range(1 << dim)]


LINES = [(x, r, t) for x in range(4) for r in range(2) for t in range(2)]


def two_axis(odd_first, odd_second, tiles=2):
    """Two-axis family at L = 4: a 4 x 4 plane with `tiles` further axes tiled.

    With tiles = 2 this is the family of adw_covering_sign_survey: sites (x_mu, x_nu, r, t), a
    first-axis line is (x_nu, r, t) and a second-axis line (x_mu, r, t). With tiles = 1 it is
    the three-dimensional analogue, with lines (x_nu, r) and (x_mu, r).
    """
    sites = [(a, b, *rest) for a in range(4) for b in range(4) for rest in itertools.product(range(2), repeat=tiles)]
    index = {s: i for i, s in enumerate(sites)}
    nbr = []
    for s in sites:
        a, b, rest = s[0], s[1], s[2:]
        da = (1 if a % 2 == 0 else -1) * (-1 if (b, *rest) in odd_first else 1)
        db = (1 if b % 2 == 0 else -1) * (-1 if (a, *rest) in odd_second else 1)
        row = [index[((a + da) % 4, b, *rest)], index[(a, (b + db) % 4, *rest)]]
        for j in range(tiles):
            flipped = list(rest)
            flipped[j] = 1 - rest[j]
            row.append(index[(a, b, *flipped)])
        nbr.append(row)
    return nbr, [sum(s) % 2 for s in sites]


def second_axis_lines(q1, q2):
    """The odd second-axis lines for the half-patterns (q1, q2) of adw_covering_sign_survey."""
    odd = set()
    for j in range(8):
        xm, r, t = j >> 2, j >> 1 & 1, j & 1
        if q1 >> j & 1:
            odd.add((xm, r, t))
        if q2 >> j & 1:
            odd.add((3 - xm, r, t))
    return odd


def lattice(odd):
    """The lattice 4^d with one set of odd lines per axis; a line is the tuple of the other
    coordinates. An even line pairs (0,1) and (2,3), an odd line (1,2) and (3,0)."""
    dim = len(odd)
    sites = list(itertools.product(range(4), repeat=dim))
    index = {s: i for i, s in enumerate(sites)}
    nbr = []
    for s in sites:
        row = []
        for a in range(dim):
            line = tuple(s[b] for b in range(dim) if b != a)
            step = (1 if s[a] % 2 == 0 else -1) * (-1 if line in odd[a] else 1)
            t = list(s)
            t[a] = (s[a] + step) % 4
            row.append(index[tuple(t)])
        nbr.append(row)
    return nbr, [sum(s) % 2 for s in sites]


def staggered(extents):
    """The fully staggered covering of a rectangular torus: every even site is paired with its
    forward neighbour along every axis. Extents are even; an extent 2 is a tiled axis."""
    sites = list(itertools.product(*[range(n) for n in extents]))
    index = {s: i for i, s in enumerate(sites)}
    nbr = []
    for s in sites:
        step = 1 if sum(s) % 2 == 0 else -1
        row = []
        for a, n in enumerate(extents):
            t = list(s)
            t[a] = (s[a] + step) % n
            row.append(index[tuple(t)])
        nbr.append(row)
    return nbr, [sum(s) % 2 for s in sites]


def component(nbr, parity, start=0):
    """The connected component of `start`, relabelled."""
    seen, stack = {start: 0}, [start]
    order = [start]
    while stack:
        v = stack.pop()
        for w in nbr[v]:
            if w not in seen:
                seen[w] = len(order)
                order.append(w)
                stack.append(w)
    return [[seen[w] for w in nbr[v]] for v in order], [parity[v] for v in order]


def hermite_forms(rank, index):
    """Upper-triangular Hermite normal forms of the sublattices of Z^rank of the given index."""
    out = []

    def diagonals(i, diag, left):
        if i == rank:
            if left == 1:
                slots = [(a, b) for a in range(rank) for b in range(a + 1, rank)]
                for vals in itertools.product(*[range(diag[b]) for _, b in slots]):
                    form = [[diag[a] if a == b else 0 for b in range(rank)] for a in range(rank)]
                    for (a, b), v in zip(slots, vals):
                        form[a][b] = v
                    out.append(form)
            return
        for d in range(1, left + 1):
            if left % d == 0:
                diagonals(i + 1, [*diag, d], left // d)

    diagonals(0, [], index)
    return out


def _reduce(v, form):
    v = list(v)
    for i in range(len(v)):
        q = v[i] // form[i][i]
        if q:
            for j in range(i, len(v)):
                v[j] -= q * form[i][j]
    return tuple(v)


def staggered_torus(dim, form):
    """A component of the fully staggered covering on a general torus.

    Its even sites are the points of the root lattice A_(dim-1) = {x in Z^dim : sum x = 0},
    taken modulo the sublattice whose rows, in the basis b_i = e_i - e_0, are `form`. The even
    site x is joined along axis mu to the odd site x + e_mu. Returns None unless the dim
    neighbours of a site are distinct.

    The component lies on the torus Z^dim / (sublattice + Z u) for any u with coordinate sum 4.
    There the 2 dim neighbours of every site are distinct and the lattice is bipartite, which
    is all that the occupancy analysis and the component weight use.
    """
    rank = dim - 1
    cells = sorted({_reduce(v, form) for v in itertools.product(*[range(form[i][i]) for i in range(rank)])})
    index = {c: i for i, c in enumerate(cells)}
    n = len(cells)
    steps = [tuple(0 for _ in range(rank))] + [tuple(int(j == i) for j in range(rank)) for i in range(rank)]
    if len({_reduce(b, form) for b in steps}) < dim:
        return None
    nbr = [None] * (2 * n)
    for c, i in index.items():
        nbr[i] = [n + index[_reduce(tuple(c[j] + b[j] for j in range(rank)), form)] for b in steps]
        nbr[n + i] = [index[_reduce(tuple(c[j] - b[j] for j in range(rank)), form)] for b in steps]
    return nbr, [0] * n + [1] * n


def host_neighbours_distinct(dim, form):
    """On the torus Z^dim / (sublattice + Z u), u = 4 e_0, are the 2 dim neighbours of a site
    distinct from each other and from the site?"""

    def in_lattice(v):
        if sum(v) % 4:
            return False
        return not any(_reduce(tuple(v[1:]), form))  # v - (sum/4) u has the same last coordinates

    units = [tuple(sg * int(j == a) for j in range(dim)) for a in range(dim) for sg in (1, -1)]
    if any(in_lattice(v) for v in units):
        return False
    return not any(
        in_lattice(tuple(x - y for x, y in zip(v, w))) for v, w in itertools.combinations(units, 2)
    )


def colouring_bound(nbr):
    """|N_G| is at most the number of proper colourings, itself at most (d!)^(n/2)."""
    return math.factorial(len(nbr[0])) ** (len(nbr) // 2)


# ---------------------------------------------------------------------------
# Reports
# ---------------------------------------------------------------------------


def tori_table(dim, lo, hi, max_states=400_000):
    """Fully staggered components on every torus with lo..hi cells: values and weight signs.

    The component weight is (3/16)^n (-1)^(n/2) N_G with n sites, so its sign is the sign of
    N_G when the number of cells n/2 is even and the opposite when it is odd.
    """
    rows = []
    for cells in range(lo, hi + 1):
        values, skipped = {}, 0
        for form in hermite_forms(dim - 1, cells):
            graph = staggered_torus(dim, form)
            if graph is None:
                continue
            try:
                value = count(*graph, bound=colouring_bound(graph[0]), max_states=max_states)[0]
            except AssertionError:
                skipped += 1
                continue
            values.setdefault(value, []).append(form)
        flip = -1 if cells % 2 else 1
        negative = {v: forms for v, forms in values.items() if flip * v < 0}
        rows.append(
            {
                "cells": cells,
                "tori": sum(len(f) for f in values.values()),
                "negative_weight": sum(len(f) for f in negative.values()),
                "zero": len(values.get(0, [])),
                "values": sorted(values),
                "example": min(negative.items())[1][0] if negative else None,
                "skipped": skipped,
            }
        )
    return rows


COUNTEREXAMPLE = [[1, 0, 3], [0, 1, 4], [0, 0, 12]]  # 12 cells, 24 sites, N = -297024


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n", maxsplit=1)[0])
    parser.add_argument("--tori", nargs=3, type=int, metavar=("DIM", "LO", "HI"))
    parser.add_argument("--sample", type=int, default=0, help="random members of the two-axis family")
    parser.add_argument("--seed", type=int, default=11)
    parser.add_argument("--wide", action="store_true", help="also the staggered 4x4x2x2 torus (minutes, 2 GB)")
    args = parser.parse_args()

    if args.tori:
        dim, lo, hi = args.tori
        for row in tori_table(dim, lo, hi):
            print(
                f"d = {dim}, {row['cells']} cells, {2 * row['cells']} sites: {row['tori']} tori, "
                f"negative weight {row['negative_weight']}, zero {row['zero']}, "
                f"N from {row['values'][0]} to {row['values'][-1]}, example {row['example']}, "
                f"too wide {row['skipped']}",
                flush=True,
            )
        return
    if args.sample:
        rng = random.Random(args.seed)
        nonpositive, smallest, start = 0, None, time.time()
        for i in range(args.sample):
            p = rng.choice([0.5, 0.5, 0.3, 0.7])
            first = {line for line in LINES if rng.random() < p}
            second = {line for line in LINES if rng.random() < p}
            value = count(*two_axis(first, second), bound=N_Q4**4)[0]
            nonpositive += value <= 0
            if smallest is None or value < smallest[0]:
                smallest = (value, sorted(first), sorted(second))
            if (i + 1) % 500 == 0:
                print(f"{i + 1} configurations, nonpositive {nonpositive}, {time.time() - start:.0f} s", flush=True)
        print(f"{args.sample} random configurations, nonpositive = {nonpositive}, smallest {smallest}")
        return

    print("4-cube:", count(*hypercube(4), bound=N_Q4)[0])
    graph = staggered((4, 4, 2))
    print("three dimensions, staggered 4x4x2 (32 sites):", count(*graph, bound=colouring_bound(graph[0]))[0])
    graph = component(*staggered((4, 4, 4)))
    print("three dimensions, staggered component at L = 4 (32 sites):", count(*graph, bound=colouring_bound(graph[0]))[0])
    graph = staggered_torus(4, COUNTEREXAMPLE)
    value = count(*graph, bound=colouring_bound(graph[0]))[0]
    print(f"four dimensions, staggered torus {COUNTEREXAMPLE} ({len(graph[0])} sites): N = {value}")
    print("  direct enumeration (N, positive, negative):", enumerate_colourings(graph[0]))
    if args.wide:
        graph = staggered((4, 4, 2, 2))
        print("four dimensions, staggered 4x4x2x2 (64 sites):", count(*graph, bound=N_Q4**4)[0])


if __name__ == "__main__":
    main()
