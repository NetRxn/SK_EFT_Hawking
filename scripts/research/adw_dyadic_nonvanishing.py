"""The cosmological reference coefficient c_V is not zero on (Z/L)^4 for L = 4, 8, 16, ...

Companion to the reference note docs/references/ADW_Cosmological_Covering_Reference.md
(section 7, items 13 and 14). The note proves that

    c_V 2^(5V) / 3^(V/2)  =  F  modulo 2^16,

where F is the sum of 3^m(X) over pairs X = (P, H): P splits the lattice into doubled sites D
and empty sites E, each D choosing one of its two links on every axis and each E receiving
four links; H is a spanning 2-factor of the occupied graph; and m(X) is the number of cycles
of H plus the number of cycles of its complement. This script computes F modulo a small
power of two, which is enough when the residue is not zero.

Group. Translations, the 16 axis reflections, the 8 axis permutations that preserve the split
{01|23} and the exchange of H with its complement form a 2-group G of order 256 V that acts on
the pairs and preserves m. An element that fixes X and a site of D is determined by its axis
permutation. If the stabiliser S of X has orbits i on D with local groups K_i, then

    index(X) := sum_i 8 / |K_i| = 4 V / |S|,

a power of two, and the orbit of X has 64 index(X) elements.

Normalised pairs. G is transitive on (site, choice of its four links). So an orbit of size s
contains s / 32 pairs in which site 0 is doubled and uses its four forward links, and

    F = 32 * sum of 3^m(X) over normalised pairs with index(X) <= 2^J,   modulo 2^(7 + J).

Search. Give every doubled site a label: its links, its H axes, the orbit it belongs to and
the coset of the local group that carries the base site of the orbit to it. The label fixes
an element of S up to the local group. Starting from the base site, a search assigns labels
one at a time and closes the partial configuration under all symmetries found so far. It
lists every pair with index at most 2^J, whatever its translation period.

All L = 2^k. A pair on (Z/L)^4 lifts to a pair on Z^4 with the same index. The same search on
Z^4, with propagation cut off at a finite box, stops at a node when the translations in the
group generated so far contain 16 Z^4. If it stops everywhere, every pair of index at most
2^J has period 16, and the count at L = 16 is the count for every L = 2^k >= 16. Cutting off
the propagation can only leave more nodes, never fewer.

    uv run python scripts/research/adw_dyadic_nonvanishing.py --residue 4 2
    uv run python scripts/research/adw_dyadic_nonvanishing.py --residue 8 1
    uv run python scripts/research/adw_dyadic_nonvanishing.py --residue 16 1
    uv run python scripts/research/adw_dyadic_nonvanishing.py --periods 1
"""

from __future__ import annotations

import argparse
import itertools

import numba
import numpy as np

DIM = 4
UNKNOWN, EMPTY = -1, 1 << 14
MAX_GENERATORS = 160
MAX_ORBITS = 8

# --------------------------------------------------------------------------------------
# The dihedral group of axis permutations and its subgroups
# --------------------------------------------------------------------------------------

AXES = np.array(sorted(p for p in itertools.permutations(range(DIM)) if (p[0] > 1) == (p[1] > 1)), dtype=np.int64)
_POSITION = {tuple(p): i for i, p in enumerate(AXES.tolist())}
PRODUCT = np.array([[_POSITION[tuple(p[q[k]] for k in range(DIM))] for q in AXES.tolist()] for p in AXES.tolist()])
IMAGE = np.array([[sum(1 << p[k] for k in range(DIM) if mask >> k & 1) for mask in range(16)] for p in AXES.tolist()])
SUBGROUPS = [
    bits
    for bits in range(1, 256, 2)
    if all(bits >> PRODUCT[i, j] & 1 for i in range(8) if bits >> i & 1 for j in range(8) if bits >> j & 1)
]
# COSET[K, p] is the smallest member of the left coset p K.
COSET = np.zeros((256, 8), dtype=np.int64)
for _bits in SUBGROUPS:
    for _p in range(8):
        COSET[_bits, _p] = min(PRODUCT[_p, k] for k in range(8) if _bits >> k & 1)
H_AXES = np.array([3, 12, 5, 10, 9, 6], dtype=np.int64)


def preserves_split(bits, mask):
    """Whether the subgroup maps the H axes `mask` to themselves or to the complement."""
    return all(IMAGE[k, mask] in (mask, 15 - mask) for k in range(8) if bits >> k & 1)


SPLIT_OK = np.array([[preserves_split(bits, int(mask)) for mask in range(16)] for bits in range(256)])
SUBGROUP_LIST = np.array(SUBGROUPS, dtype=np.int64)


# --------------------------------------------------------------------------------------
# Geometry: the torus (Z/n)^4, or the box of side n = 2R + 1 around the origin of Z^4
# --------------------------------------------------------------------------------------


class Geometry:
    def __init__(self, side, torus):
        self.side, self.torus = side, torus
        self.offset = 0 if torus else side // 2
        self.sites = side**DIM
        index = np.arange(self.sites)
        self.coordinates = np.stack([index // side**k % side - self.offset for k in range(DIM)], axis=1).astype(np.int64)
        self.origin = int(sum(self.offset * side**k for k in range(DIM)))
        self.order = np.argsort((self.coordinates**2).sum(axis=1), kind="stable").astype(np.int64)
        self.neighbours = _neighbours(self.coordinates, side, self.offset, torus)


@numba.njit
def _site(c, side, offset, torus):
    out, step = 0, 1
    for k in range(4):
        v = c[k] + offset
        if torus:
            v %= side
        elif v < 0 or v >= side:
            return -1
        out += v * step
        step *= side
    return out


@numba.njit
def _neighbours(coordinates, side, offset, torus):
    """Row x: x + e_0, x - e_0, x + e_1, ...; -1 outside the box."""
    out = np.empty((len(coordinates), 8), dtype=np.int64)
    c = np.empty(4, dtype=np.int64)
    for x in range(len(coordinates)):
        for d in range(8):
            c[:] = coordinates[x]
            c[d // 2] += 1 - 2 * (d % 2)
            out[x, d] = _site(c, side, offset, torus)
    return out


# --------------------------------------------------------------------------------------
# Symmetries. A symmetry is (p, s, w, t): axis k goes to axis AXES[p, k], then the target axes
# in the bit set s are reversed, then t is added; w = 1 exchanges H with its complement.
# --------------------------------------------------------------------------------------


@numba.njit
def _move(g, c, out):
    for k in range(4):
        a = AXES[g[0], k]
        out[a] = (-c[k] if g[1] >> a & 1 else c[k]) + g[3 + a]


@numba.njit
def _signs(g, s):
    """Image of a set s of reversed axes under the linear part of g."""
    out = 0
    for k in range(4):
        a = AXES[g[0], k]
        out |= ((s >> k & 1) ^ (g[1] >> a & 1)) << a
    return out


@numba.njit
def _multiply(g, h):
    out = np.empty(7, dtype=np.int64)
    out[0], out[1], out[2] = PRODUCT[g[0], h[0]], _signs(g, h[1]), g[2] ^ h[2]
    _move(g, h[3:], out[3:])
    return out


@numba.njit
def _inverse(g):
    out = np.zeros(7, dtype=np.int64)
    for q in range(8):
        if PRODUCT[g[0], q] == 0:
            out[0] = q
    out[2] = g[2]
    for k in range(4):
        a = AXES[g[0], k]
        reverse = g[1] >> a & 1
        out[1] |= reverse << k
        out[3 + k] = g[3 + a] if reverse else -g[3 + a]
    return out


# Label of a doubled site: links (4 bits, 1 = backward), H axes (4 bits), coset (3), orbit (3).


@numba.njit
def _relabel(g, label, groups):
    if label == EMPTY:
        return EMPTY
    h = IMAGE[g[0], label >> 4 & 15]
    if g[2]:
        h ^= 15
    orbit = label >> 11
    return _signs(g, label & 15) | h << 4 | COSET[groups[orbit], PRODUCT[g[0], label >> 8 & 7]] << 8 | orbit << 11


@numba.njit
def _frame(label, c, h_base):
    """The symmetry carrying forward links and H axes h_base at the origin to `label` at c."""
    g = np.empty(7, dtype=np.int64)
    g[0], g[1] = label >> 8 & 7, label & 15
    g[2] = IMAGE[g[0], h_base] != (label >> 4 & 15)
    g[3:] = c
    return g


# --------------------------------------------------------------------------------------
# Search
# --------------------------------------------------------------------------------------


@numba.njit
def _close(a, seen, n_seen, start, gens, n_gens, old_gens, groups, geometry):
    """Close under the generators; `seen[start:]` and the generators from `old_gens` on are new.

    Returns the number of labelled sites, or -1 on a contradiction."""
    coordinates, neighbours, side, offset, torus = geometry
    c = np.empty(4, dtype=np.int64)
    i = 0
    while i < n_seen:
        x = seen[i]
        label = a[x]
        for j in range(old_gens if i < start else 0, n_gens):
            _move(gens[j], coordinates[x], c)
            y = _site(c, side, offset, torus)
            if y >= 0:
                new = _relabel(gens[j], label, groups)
                if a[y] == UNKNOWN:
                    a[y] = new
                    seen[n_seen] = y
                    n_seen += 1
                elif a[y] != new:
                    return -1
        if i >= start and label != EMPTY:
            for k in range(4):
                y = neighbours[x, 2 * k + (label >> k & 1)]
                if y >= 0:
                    if a[y] == UNKNOWN:
                        a[y] = EMPTY
                        seen[n_seen] = y
                        n_seen += 1
                    elif a[y] != EMPTY:
                        return -1
        i += 1
    for i in range(n_seen):
        x = seen[i]
        if a[x] != EMPTY:
            continue
        incoming = in_h = unknown = 0
        for d in range(8):
            y = neighbours[x, d]
            if y < 0 or a[y] == UNKNOWN:
                unknown += 1
            elif a[y] != EMPTY and (a[y] >> (d // 2) & 1) == 1 - d % 2:
                incoming += 1
                in_h += a[y] >> (4 + d // 2) & 1
        if incoming > 4 or in_h > 2 or incoming - in_h > 2 or incoming + unknown < 4:
            return -1
    return n_seen


@numba.njit
def _try(state, y, label, new_group, geometry):
    """Put `label` on site y (with a new orbit if new_group > 0); None on a contradiction."""
    a, seen, gens, groups, bases, sizes = state
    if label != EMPTY:
        for k in range(4):
            far = geometry[1][y, 2 * k + (label >> k & 1)]
            if far >= 0 and a[far] != UNKNOWN and a[far] != EMPTY:
                return None
    gens, groups, bases, sizes = gens.copy(), groups.copy(), bases.copy(), sizes.copy()
    n_seen, n_gens, n_orbits, index = sizes
    coordinates = geometry[0]
    old_gens, start = n_gens, n_seen
    if label != EMPTY:
        if new_group:
            groups[n_orbits], bases[n_orbits] = new_group, y
            index += 8 // sum([new_group >> k & 1 for k in range(8)])
            h = label >> 4 & 15
            frame = _frame(label, coordinates[y], h)
            back = _inverse(frame)
            for k in range(1, 8):
                if new_group >> k & 1:
                    g = np.zeros(7, dtype=np.int64)
                    g[0], g[2] = k, IMAGE[k, h] != h
                    gens[n_gens] = _multiply(_multiply(frame, g), back)
                    n_gens += 1
            n_orbits += 1
        else:
            base = bases[label >> 11]
            h = a[base] >> 4 & 15
            gens[n_gens] = _multiply(_frame(label, coordinates[y], h), _inverse(_frame(a[base], coordinates[base], h)))
            n_gens += 1
    if n_gens > MAX_GENERATORS - 8:
        raise ValueError("generator table full")
    a, seen = a.copy(), seen.copy()
    a[y] = label
    seen[n_seen] = y
    n_seen = _close(a, seen, n_seen + 1, start, gens, n_gens, old_gens, groups, geometry)
    if n_seen < 0:
        return None
    sizes[0], sizes[1], sizes[2], sizes[3] = n_seen, n_gens, n_orbits, index
    return a, seen, gens, groups, bases, sizes


@numba.njit
def _next_site(state, order, geometry):
    """An unlabelled neighbour of the first unsaturated empty site, else the first unlabelled site."""
    a, neighbours = state[0], geometry[1]
    for x in order:
        if a[x] == EMPTY:
            for y in neighbours[x]:
                if y >= 0 and a[y] == UNKNOWN:
                    return y
    for x in order:
        if a[x] == UNKNOWN:
            return x
    return -1


@numba.njit
def _children(state, y, max_index, geometry):
    a, seen, gens, groups, bases, sizes = state
    out = []
    child = _try(state, y, EMPTY, 0, geometry)
    if child is not None:
        out.append(child)
    for orbit in range(sizes[2]):
        h = a[bases[orbit]] >> 4 & 15
        for p in range(8):
            if COSET[groups[orbit], p] != p:
                continue
            for mask in (IMAGE[p, h], 15 - IMAGE[p, h]):
                for links in range(16):
                    child = _try(state, y, links | mask << 4 | p << 8 | orbit << 11, 0, geometry)
                    if child is not None:
                        out.append(child)
    for group in SUBGROUP_LIST:
        if sizes[3] + 8 // sum([group >> k & 1 for k in range(8)]) > max_index:
            continue
        for mask in H_AXES:
            if SPLIT_OK[group, mask]:
                for links in range(16):
                    child = _try(state, y, links | mask << 4 | sizes[2] << 11, group, geometry)
                    if child is not None:
                        out.append(child)
    return out


def _roots(geo, max_index, h_axes):
    data = (geo.coordinates, geo.neighbours, geo.side, geo.offset, geo.torus)
    for group in SUBGROUPS:
        if 8 // bin(group).count("1") <= max_index and SPLIT_OK[group, h_axes]:
            blank = (
                np.full(geo.sites, UNKNOWN, dtype=np.int16),
                np.zeros(geo.sites, dtype=np.int32),
                np.zeros((MAX_GENERATORS, 7), dtype=np.int64),
                np.zeros(MAX_ORBITS, dtype=np.int64),
                np.zeros(MAX_ORBITS, dtype=np.int64),
                np.zeros(4, dtype=np.int64),
            )
            root = _try(blank, geo.origin, h_axes << 4, group, data)
            if root is not None:
                yield root


# H axes {0,1} at the origin stand for two of the six choices, {0,2} for the other four.
H_CLASSES = ((3, 2), (5, 4))


def _check_level(J):
    # An index above 2^3 allows more orbits than the orbit field of a label can hold.
    if not 0 <= J <= 3:
        raise ValueError("J must be between 0 and 3")


def normalised_pairs(L, J):
    """All pairs of index at most 2^J on (Z/L)^4 with site 0 doubled and using its forward links.

    Returns {label array as bytes: multiplicity}; a label is 0 for an empty site and
    links + 16 * (H axes) for a doubled one. The multiplicity 2 or 4 counts the choices of
    H axes at site 0 that the axis permutations and the exchange make equivalent."""
    _check_level(J)
    geo = Geometry(L, True)
    data = (geo.coordinates, geo.neighbours, geo.side, geo.offset, geo.torus)
    out = {}
    for h_axes, multiplicity in H_CLASSES:
        for root in _roots(geo, 2**J, h_axes):
            stack = [root]
            while stack:
                state = stack.pop()
                y = _next_site(state, geo.order, data)
                if y < 0:
                    a = state[0]
                    out[np.where(a == EMPTY, 0, a & 255).astype(np.uint8).tobytes()] = multiplicity
                else:
                    stack.extend(_children(state, y, 2**J, data))
    return out


# --------------------------------------------------------------------------------------
# Cycles and the residue of F
# --------------------------------------------------------------------------------------


@numba.njit
def _cycles(labels, neighbours):
    """m(X), or -1 if the labels are not a pair (packing, spanning 2-factor)."""
    n, total = len(labels), 0
    partner = np.empty((n, 2), dtype=np.int64)
    degree, done = np.empty(n, dtype=np.int64), np.empty(n, dtype=np.bool_)
    for part in range(2):
        degree[:] = 0
        for x in range(n):
            if labels[x] == 0:
                continue
            for k in range(4):
                if (labels[x] >> (4 + k) & 1) == part:
                    y = neighbours[x, 2 * k + (labels[x] >> k & 1)]
                    if labels[y] != 0 or degree[x] == 2 or degree[y] == 2:
                        return -1
                    partner[x, degree[x]], partner[y, degree[y]] = y, x
                    degree[x] += 1
                    degree[y] += 1
        for x in range(n):
            if degree[x] != 2:
                return -1
        done[:] = False
        for x in range(n):
            if not done[x]:
                total += 1
                previous, here = -1, x
                while not done[here]:
                    done[here] = True
                    a, b = partner[here]
                    previous, here = here, (b if a == previous else a)
    return total


def cycles(labels, L):
    return _cycles(np.frombuffer(labels, dtype=np.uint8).astype(np.int64), Geometry(L, True).neighbours)


def evaluate(L, J):
    """(orbits of size 64, 128, ..., 64 * 2^J; F modulo 2^(7 + J)) on (Z/L)^4, L a power of two."""
    if L < 4 or L & (L - 1):
        raise ValueError("L must be a power of two, at least 4")
    orbits, below = [], 0
    for j in range(J + 1):
        pairs = normalised_pairs(L, j)
        total = sum(pairs.values())
        number, rest = divmod(total - below, 2 * 2**j)
        if rest:
            raise AssertionError("normalised pairs do not fill whole orbits")
        orbits.append(number)
        below = total
    modulus, neighbours, value = 2 ** (7 + J), Geometry(L, True).neighbours, 0
    for labels, multiplicity in pairs.items():
        m = _cycles(np.frombuffer(labels, dtype=np.uint8).astype(np.int64), neighbours)
        if m < 0:
            raise AssertionError("not a pair")
        value += multiplicity * pow(3, m, modulus)
    return orbits, 32 * value % modulus


# --------------------------------------------------------------------------------------
# Periods on the infinite lattice
# --------------------------------------------------------------------------------------


@numba.njit
def _contains_multiples(basis, m):
    """Whether m Z^4 lies in the lattice with the given echelon basis."""
    for axis in range(4):
        v = np.zeros(4, dtype=np.int64)
        v[axis] = m
        for c in range(4):
            if v[c]:
                if basis[c, c] == 0 or v[c] % basis[c, c]:
                    return False
                v -= v[c] // basis[c, c] * basis[c]
    return True


@numba.njit
def translation_basis(gens):
    """Echelon basis of the pure translations in the group generated by `gens` (Schreier)."""
    basis = np.zeros((4, 4), dtype=np.int64)
    known = np.zeros(256, dtype=np.bool_)
    members = np.zeros((256, 7), dtype=np.int64)
    queue = np.zeros((256, 7), dtype=np.int64)
    known[0], size, i = True, 1, 0
    while i < size:
        for g in gens:
            r = _multiply(g, queue[i])
            key = r[0] << 5 | r[1] << 1 | r[2]
            if not known[key]:
                known[key] = True
                members[key] = r
                queue[size] = r
                size += 1
                continue
            v = _multiply(_inverse(members[key]), r)[3:].copy()
            for c in range(4):
                while v[c]:
                    if basis[c, c] == 0:
                        basis[c] = v
                        v = np.zeros(4, dtype=np.int64)
                    else:
                        rest = basis[c] - basis[c, c] // v[c] * v
                        basis[c] = v
                        v = rest
        i += 1
    return basis


def period_search(J, period=16, radius=3):
    """Search Z^4 for pairs of index at most 2^J, stopping where the symmetries found so far
    contain the translations by period * Z^4.

    Returns (nodes, stopped, open): `open` counts nodes with a full box that did not stop. If
    it is 0, every such pair is periodic under period * Z^4."""
    _check_level(J)
    geo = Geometry(2 * radius + 1, False)
    data = (geo.coordinates, geo.neighbours, geo.side, geo.offset, geo.torus)
    nodes = stopped = unresolved = 0
    for h_axes, _ in H_CLASSES:
        stack = list(_roots(geo, 2**J, h_axes))
        while stack:
            state = stack.pop()
            nodes += 1
            if _contains_multiples(translation_basis(state[2][: state[5][1]]), period):
                stopped += 1
                continue
            y = _next_site(state, geo.order, data)
            if y < 0:
                unresolved += 1
            else:
                stack.extend(_children(state, y, 2**J, data))
    return nodes, stopped, unresolved


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--residue", nargs=2, type=int, metavar=("L", "J"), help="F modulo 2^(7+J) on (Z/L)^4")
    parser.add_argument("--periods", type=int, metavar="J", help="periods of all pairs of index at most 2^J on Z^4")
    args = parser.parse_args()
    if args.residue:
        L, J = args.residue
        orbits, value = evaluate(L, J)
        print(f"L = {L}: orbits of size 64, 128, ...: {orbits}")
        print(f"F = {value} modulo {2 ** (7 + J)}" + ("" if value == 0 else ": c_V is not zero"))
    if args.periods is not None:
        for period in (8, 16):
            nodes, stopped, unresolved = period_search(args.periods, period)
            print(f"period {period}: {nodes} nodes, {stopped} stopped, {unresolved} left open")


if __name__ == "__main__":
    main()
