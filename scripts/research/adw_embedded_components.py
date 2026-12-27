"""Which coverings of the 4-cube occur as lattice components, and what their signed counts are.

Companion to adw_matching_contraction.py for the reference note
docs/references/ADW_Cosmological_Covering_Reference.md (section 7, items 10 to 12). It asks
the question of that note, the sign of the signed colouring count N_G of an all-linear
component, on three families that separate what a proof may and may not use.

1. Small bipartite tori Z^4 / Lambda with distinct neighbours. The sum over all coverings in
   which every site is linear, each weighted by the product of (-1)^(n/2) N_G over its
   components, is computed for every such torus up to the hyperoctahedral group.

2. Two-sheeted coverings of the 4-cube with the lifted axis labelling. They are the Z_2
   voltages on the 32 edges of the cube up to gauge, 2^17 in all. Each class under the
   labelled symmetries of the cube is evaluated, and tested for whether it embeds in a
   rectangular lattice.

3. Components of the 4^4 lattice. A set of sites is the site set of a union of components
   exactly when every axis line meets it in 0, 2 adjacent or 4 sites; it then has the same
   number of sites in each parity class, and a line met in 4 sites has two pairings. The
   sets are listed and sampled. Such a set need not carry a connected component.

Embedding. Write a site of a rectangular lattice with even extents as p = v + 2q with v in
{0,1}^4. A step along axis a changes v_a and leaves q_b alone for every b other than a. So
in a component the coordinate q_b is constant along the edges of the axes other than b, and
the sites over one vertex v of the cube are told apart by such coordinates. For two sheets
this forces an axis b for which both 3-cubes perpendicular to b lift trivially.

    uv run python scripts/research/adw_embedded_components.py --tori 16 16 --max-lines 16
    uv run python scripts/research/adw_embedded_components.py --tori 18 28
    uv run python scripts/research/adw_embedded_components.py --double-covers
    uv run python scripts/research/adw_embedded_components.py --site-sets 2
    uv run python scripts/research/adw_embedded_components.py --sample 300 --seed 1
"""

from __future__ import annotations

import argparse
import collections
import importlib.util
import itertools
import random
import sys
from pathlib import Path


def _sibling(name):
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(f"{name}.py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


mc = _sibling("adw_matching_contraction")

DIM = 4

# --------------------------------------------------------------------------------------
# 1. Bipartite tori Z^4 / Lambda
# --------------------------------------------------------------------------------------


class Torus:
    """Z^4 modulo the sublattice whose rows are `form`, an upper-triangular Hermite form."""

    def __init__(self, form):
        self.form = [list(row) for row in form]
        reps = sorted({mc._reduce(v, self.form) for v in itertools.product(*[range(self.form[i][i]) for i in range(DIM)])})
        index = {c: i for i, c in enumerate(reps)}
        self.sites = len(reps)
        self.forward = [[index[self._step(c, a, 1)] for a in range(DIM)] for c in reps]
        self.backward = [[index[self._step(c, a, -1)] for a in range(DIM)] for c in reps]
        self.parity = [sum(c) % 2 for c in reps]

    def _step(self, c, axis, sign):
        return mc._reduce(tuple(c[j] + sign * int(j == axis) for j in range(DIM)), self.form)

    def admissible(self):
        """Bipartite, and the eight neighbours of a site distinct from each other and from it."""
        if any(sum(row) % 2 for row in self.form):
            return False
        return all(len({x, *self.forward[x], *self.backward[x]}) == 2 * DIM + 1 for x in range(self.sites))

    def lines(self):
        """(axis, sites in order along the axis) for every axis line."""
        out = []
        for a in range(DIM):
            seen = set()
            for x in range(self.sites):
                if x in seen:
                    continue
                line, y = [], x
                while y not in seen:
                    seen.add(y)
                    line.append(y)
                    y = self.forward[y][a]
                out.append((a, line))
        return out


_SIGNED_PERMUTATIONS = [
    (perm, signs) for perm in itertools.permutations(range(DIM)) for signs in itertools.product((1, -1), repeat=DIM)
]


def hyperoctahedral_class(form):
    """The least Hermite form among the images of a sublattice under axis permutations and reversals."""
    return min(
        tuple(tuple(r) for r in mc._hermite([[signs[a] * row[perm[a]] for a in range(DIM)] for row in form]))
        for perm, signs in _SIGNED_PERMUTATIONS
    )


def bipartite_tori(sites):
    """{class representative: number of sublattices in the class} for the admissible tori with `sites` sites."""
    classes = collections.Counter()
    for form in mc.hermite_forms(DIM, sites):
        if any(sum(row) % 2 for row in form):
            continue
        if Torus(form).admissible():
            classes[hyperoctahedral_class(form)] += 1
    return dict(sorted(classes.items()))


def _pair_line(nbr, axis, line, shift):
    length = len(line)
    for i in range(shift, length + shift, 2):
        u, v = line[i % length], line[(i + 1) % length]
        nbr[u][axis] = v
        nbr[v][axis] = u


def _components(nbr):
    seen, out = set(), []
    for start in range(len(nbr)):
        if start in seen:
            continue
        comp, stack = [], [start]
        seen.add(start)
        while stack:
            x = stack.pop()
            comp.append(x)
            for y in nbr[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        out.append(sorted(comp))
    return out


def _component_values(nbr, parity, cache, labels=None):
    """(key, number of sites, N_G) for every component; `cache` is keyed by the labelled component."""
    out = []
    for comp in _components(nbr):
        local = {x: i for i, x in enumerate(comp)}
        graph = tuple(tuple(local[y] for y in nbr[x]) for x in comp)
        key = (tuple(comp) if labels is None else tuple(labels[x] for x in comp), graph)
        if key not in cache:
            cache[key] = mc.count([list(r) for r in graph], [parity[x] for x in comp])[0]
        out.append((key, len(comp), cache[key]))
    return out


def all_linear_total(torus, max_lines=14):
    """Sum over the all-linear coverings of prod over components of (-1)^(n/2) N_G.

    Returns None when the torus has more than max_lines lines (2^lines coverings). The common
    factor (3/16)^sites of the weights of the note is left out.
    """
    lines = torus.lines()
    if len(lines) > max_lines:
        return None
    cache, positive, negative, negative_coverings = {}, 0, 0, 0
    for shifts in itertools.product((0, 1), repeat=len(lines)):
        nbr = [[None] * DIM for _ in range(torus.sites)]
        for (axis, line), shift in zip(lines, shifts):
            _pair_line(nbr, axis, line, shift)
        weight = 1
        for _, n, value in _component_values(nbr, torus.parity, cache):
            weight *= (-1) ** (n // 2) * value
        if weight > 0:
            positive += weight
        else:
            negative += weight
            negative_coverings += weight < 0
    return {
        "lines": len(lines),
        "coverings": 2 ** len(lines),
        "negative_coverings": negative_coverings,
        "total": positive + negative,
        "average_sign": (positive + negative) / (positive - negative),
    }


NEGATIVE_TORUS = [[1, 0, 1, 2], [0, 1, 1, 4], [0, 0, 3, 3], [0, 0, 0, 6]]  # 18 sites, total -18192384

# --------------------------------------------------------------------------------------
# 2. Two-sheeted coverings of the 4-cube
# --------------------------------------------------------------------------------------

# An edge of the cube is (v, a) with bit a of v clear; it joins v to v | 1 << a.
EDGES = [(v, a) for v in range(16) for a in range(DIM) if not v >> a & 1]
_EDGE_INDEX = {e: i for i, e in enumerate(EDGES)}


def edge_index(v, axis):
    return _EDGE_INDEX[(v & ~(1 << axis), axis)]


def _low_bit(v):
    return (v & -v).bit_length() - 1


# Spanning tree: v is joined to v with its lowest set bit cleared.
_TREE = {edge_index(v, _low_bit(v)) for v in range(1, 16)}
FREE_EDGES = [i for i in range(len(EDGES)) if i not in _TREE]


def gauge_fix(voltage):
    """Exchange the two sheets over suitable vertices so that the tree edges carry 0."""
    flip = [0] * 16
    for v in range(1, 16):
        flip[v] = flip[v & (v - 1)] ^ voltage[edge_index(v, _low_bit(v))]
    return tuple(voltage[i] ^ flip[v] ^ flip[v | 1 << a] for i, (v, a) in enumerate(EDGES))


def voltage_from_code(code):
    voltage = [0] * len(EDGES)
    for k, e in enumerate(FREE_EDGES):
        voltage[e] = code >> k & 1
    return voltage


def _code(voltage):
    return sum(voltage[e] << k for k, e in enumerate(FREE_EDGES))


def double_cover(voltage):
    """(nbr, parity) of the covering: the sheet changes along an edge exactly when its voltage is 1."""
    nbr = [[None] * DIM for _ in range(32)]
    for v in range(16):
        for a in range(DIM):
            w, s = v ^ 1 << a, voltage[edge_index(v, a)]
            for sheet in (0, 1):
                nbr[2 * v + sheet][a] = 2 * w + (sheet ^ s)
    return nbr, [bin(x >> 1).count("1") % 2 for x in range(32)]


def _cube_symmetry_generators():
    """Edge permutations induced by generators of the labelled symmetries of the cube."""
    out = []
    for perm, shift in (((1, 0, 2, 3), 0), ((1, 2, 3, 0), 0), ((0, 1, 2, 3), 1)):

        def image(v, perm=perm, shift=shift):
            w = 0
            for a in range(DIM):
                if v >> a & 1:
                    w |= 1 << perm[a]
            return w ^ shift

        out.append([edge_index(image(v), perm[a]) for v, a in EDGES])
    return out


def double_cover_classes():
    """{gauge-fixed voltage of a representative: class size} under the 384 labelled symmetries."""
    parent = list(range(1 << len(FREE_EDGES)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    generators = _cube_symmetry_generators()
    for code in range(len(parent)):
        voltage = voltage_from_code(code)
        for image in generators:
            moved = [0] * len(EDGES)
            for i, target in enumerate(image):
                moved[target] = voltage[i]
            a, b = find(code), find(_code(gauge_fix(moved)))
            if a != b:
                parent[max(a, b)] = min(a, b)
    sizes = collections.Counter(find(code) for code in range(len(parent)))
    return {tuple(voltage_from_code(code)): size for code, size in sorted(sizes.items())}


def cube_lifts_trivially(voltage, axis, side):
    """Does the 3-cube {v_axis = side} carry even voltage around each of its faces?"""
    for v in range(16):
        if (v >> axis & 1) != side:
            continue
        for a1, a2 in itertools.combinations([a for a in range(DIM) if a != axis], 2):
            if v >> a1 & 1 or v >> a2 & 1:
                continue
            around = (
                voltage[edge_index(v, a1)]
                ^ voltage[edge_index(v | 1 << a1, a2)]
                ^ voltage[edge_index(v | 1 << a2, a1)]
                ^ voltage[edge_index(v, a2)]
            )
            if around:
                return False
    return True


def embeds(voltage):
    """Does the two-sheeted covering occur as a component of a rectangular lattice with even extents?

    Necessary: the two sites over v differ in a coordinate q_b that is constant along the
    axes other than b, so the 3-cube through v perpendicular to b lifts trivially. Every
    vertex has such an axis exactly when some axis has both of its 3-cubes trivial:
    otherwise the vertex that lies, for every axis, on the side whose 3-cube does not lift
    trivially has none. Sufficient: with both 3-cubes of axis b trivial the voltage can be
    moved onto the edges of b, which is a single-axis re-pairing in a lattice of extent 4
    along b.
    """
    trivial = {(b, c): cube_lifts_trivially(voltage, b, c) for b in range(DIM) for c in (0, 1)}
    by_vertex = all(any(trivial[(b, v >> b & 1)] for b in range(DIM)) for v in range(16))
    by_axis = any(trivial[(b, 0)] and trivial[(b, 1)] for b in range(DIM))
    if by_vertex != by_axis:
        raise AssertionError("the two forms of the embedding criterion disagree")
    return by_vertex


NEGATIVE_DOUBLE_COVER = [(1, 1), (1, 2), (1, 3), (2, 2), (5, 1)]  # edges of voltage 1; N = -9616896


def voltage_on(edges):
    voltage = [0] * len(EDGES)
    for e in edges:
        voltage[_EDGE_INDEX[e]] = 1
    return voltage


# --------------------------------------------------------------------------------------
# 3. Site sets of the 4^4 lattice
# --------------------------------------------------------------------------------------
# A site is (v, q) with v, q in 0..15 read as bit vectors: coordinate a is v_a + 2 q_a.
# The fibre over v is the set of q, stored as a 16-bit mask.

_GRAY = [0, 1, 3, 2, 6, 7, 5, 4, 12, 13, 15, 14, 10, 11, 9, 8]


def _projection(mask, axis):
    """How many sites of the fibre lie on each axis line, as a tuple over the 8 lines."""
    count = [0] * 8
    for q in range(16):
        if mask >> q & 1:
            count[(q & ((1 << axis) - 1)) | (q >> (axis + 1)) << axis] += 1
    return tuple(count)


def site_sets(sheets, anchored=True):
    """Fibres {v: mask} of every site set with `sheets` sites over each vertex of the cube
    that each axis line meets in 0, 2 adjacent or 4 sites.

    A line of axis a holds two sites over v and two over v ^ (1 << a), alternately, so the
    condition is that the two fibres have the same projection along a. With `anchored` the
    site q = 0 over v = 0 belongs to the set, which fixes the translations by even vectors.
    """
    masks = [sum(1 << q for q in c) for c in itertools.combinations(range(16), sheets)]
    projection = [{m: _projection(m, a) for m in masks} for a in range(DIM)]
    by_projection = [collections.defaultdict(set) for _ in range(DIM)]
    for a in range(DIM):
        for m in masks:
            by_projection[a][projection[a][m]].add(m)
    first = [m for m in masks if m & 1] if anchored else masks
    fibre = {}

    def place(i):
        if i == 16:
            yield dict(fibre)
            return
        v = _GRAY[i]
        candidates = None
        for a in range(DIM):
            w = v ^ 1 << a
            if w in fibre:
                allowed = by_projection[a][projection[a][fibre[w]]]
                candidates = allowed if candidates is None else candidates & allowed
        for m in first if i == 0 else sorted(candidates):
            fibre[v] = m
            yield from place(i + 1)
        fibre.pop(v, None)

    yield from place(0)


def site_set(points):
    """The fibre masks {v: mask} of a set of points of the 4^4 lattice."""
    fibre = dict.fromkeys(range(16), 0)
    for p in points:
        v = sum((p[a] % 2) << a for a in range(DIM))
        q = sum((p[a] // 2 % 2) << a for a in range(DIM))
        fibre[v] |= 1 << q
    return fibre


def lattice_lines(fibre):
    """(sites, forced pairs, full lines) of a site set.

    sites: list of (v, q). forced pairs: (axis, i, j) for the lines met in two sites. full
    lines: (axis, [i0, i1, i2, i3]) in cyclic order along the axis, for the lines met in four.
    """
    sites = [(v, q) for v in range(16) for q in range(16) if fibre[v] >> q & 1]
    index = {s: i for i, s in enumerate(sites)}
    forced, full = [], []
    for a in range(DIM):
        for v0 in range(16):
            if v0 >> a & 1:
                continue
            v1 = v0 | 1 << a
            for q0 in range(16):
                if q0 >> a & 1:
                    continue
                q1 = q0 | 1 << a
                line = [(v0, q0), (v1, q0), (v0, q1), (v1, q1)]
                places = [k for k, s in enumerate(line) if s in index]
                present = [index[line[k]] for k in places]
                if len(present) == 2 and (places[1] - places[0]) % 4 in (1, 3):
                    forced.append((a, *present))
                elif len(present) == 4:
                    full.append((a, present))
                elif present:
                    raise ValueError("a line meets the site set in 1, 3 or 2 separated sites")
    return sites, forced, full


def lattice_graph(sites, forced, full, shifts):
    nbr = [[None] * DIM for _ in sites]
    for a, i, j in forced:
        nbr[i][a], nbr[j][a] = j, i
    for (a, line), shift in zip(full, shifts, strict=True):
        _pair_line(nbr, a, line, shift)
    return nbr, [bin(v).count("1") % 2 for v, _ in sites]


def two_axis_48():
    """(nbr, parity) of a 48-site component of the 4^4 lattice, re-paired along axes 0 and 3
    and tiled along axes 1 and 2.

    Its sites are the points with coordinates 1 and 2 in {0, 1} and, when coordinate 0 is
    2 or 3, coordinate 3 in {1, 2}. Its count, 8,832,129,024, is the smallest known for a
    48-site component of the 4^4 lattice and lies below every value of the random samples
    of item 12. Smaller 48-site counts occur off that lattice: 7,046,332,416 for the
    staggered component of 6 x 2^3 and 3,760,490,496 in the 24-cell row of item 9.
    """
    points = [p for p in itertools.product(range(4), (0, 1), (0, 1), range(4)) if p[0] < 2 or p[3] in (1, 2)]
    sites, forced, full = lattice_lines(site_set(points))
    return lattice_graph(sites, forced, full, TWO_AXIS_48_SHIFTS)


TWO_AXIS_48_SHIFTS = [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0]


def sample_components(sheets, sets, pairings, seed, min_sites=48):
    """N_G of the components with at least min_sites sites of random site sets and pairings.

    Returns {(labelled component): (number of sites, N_G)}. The site sets are drawn uniformly
    from the anchored list by reservoir sampling, in one pass over it.
    """
    rng = random.Random(seed)
    chosen = []
    for seen, fibre in enumerate(site_sets(sheets)):
        if len(chosen) < sets:
            chosen.append(fibre)
        else:
            slot = rng.randrange(seen + 1)
            if slot < sets:
                chosen[slot] = fibre
    cache, found = {}, {}
    for fibre in chosen:
        sites, forced, full = lattice_lines(fibre)
        for _ in range(pairings):
            nbr, parity = lattice_graph(sites, forced, full, [rng.randrange(2) for _ in full])
            for key, n, value in _component_values(nbr, parity, cache, labels=sites):
                if n >= min_sites:
                    found[key] = (n, value)
    return found


# --------------------------------------------------------------------------------------
# Independent check: direct enumeration of the colourings, compiled
# --------------------------------------------------------------------------------------


_SEARCH = None


def _compiled_search():
    """The backtracking kernel, compiled on first use."""
    global _SEARCH
    if _SEARCH is not None:
        return _SEARCH
    import numba
    import numpy as np

    @numba.njit(cache=False)
    def search(nbr, order, perms, signs):
        n, levels = nbr.shape[0], order.shape[0]
        colour = -np.ones((n, 4), dtype=np.int64)
        choice = -np.ones(levels, dtype=np.int64)
        sign = np.ones(levels + 1, dtype=np.int64)
        positive, negative, k = 0, 0, 0
        while k >= 0:
            v = order[k]
            if choice[k] >= 0:
                for a in range(4):
                    colour[nbr[v, a], a] = -1
            choice[k] += 1
            if choice[k] >= (1 if k == 0 else 24):
                choice[k] = -1
                k -= 1
                continue
            p = choice[k]
            s = sign[k] * signs[p]
            for a in range(4):
                colour[nbr[v, a], a] = perms[p, a]
            good = True
            for a in range(4):
                w, used, filled = nbr[v, a], 0, 0
                for b in range(4):
                    c = colour[w, b]
                    if c >= 0:
                        if (used >> c) & 1:
                            good = False
                        used |= 1 << c
                        filled += 1
                if not good:
                    break
                if filled == 4:
                    inversions = 0
                    for i in range(4):
                        for j in range(i + 1, 4):
                            if colour[w, i] > colour[w, j]:
                                inversions += 1
                    if inversions & 1:
                        s = -s
            if not good:
                continue
            if k == levels - 1:
                if s > 0:
                    positive += 1
                else:
                    negative += 1
                continue
            sign[k + 1] = s
            k += 1
        return positive, negative

    _SEARCH = search
    return search


def enumerate_colourings_compiled(nbr, parity):
    """(N_G, positive colourings, negative colourings) of a connected 4-regular component.

    A backtracking search over the permutations at the even vertices, with the permutation at
    one vertex fixed to the identity: permuting the colours of a colouring by pi multiplies
    its sign by sgn(pi)^n = 1, so every count is 24 times the restricted one. It shares no
    code with the matching basis. Needs numba (the `fermion-bag` extra).
    """
    import numpy as np

    if len(_components(nbr)) != 1:
        raise ValueError("the graph must be connected")
    even = [x for x in range(len(nbr)) if parity[x] == 0]
    order, seen = [even[0]], {even[0]}
    for v in order:
        for a in range(DIM):
            for u in nbr[nbr[v][a]]:
                if u not in seen:
                    seen.add(u)
                    order.append(u)
    perms = list(itertools.permutations(range(DIM)))
    signs = [(-1) ** sum(p[i] > p[j] for i in range(DIM) for j in range(i + 1, DIM)) for p in perms]
    positive, negative = _compiled_search()(
        np.array(nbr, dtype=np.int64), np.array(order, dtype=np.int64), np.array(perms, dtype=np.int64), np.array(signs, dtype=np.int64)
    )
    return 24 * (positive - negative), 24 * positive, 24 * negative


# --------------------------------------------------------------------------------------


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--tori", nargs=2, type=int, metavar=("LO", "HI"))
    parser.add_argument("--max-lines", type=int, default=14)
    parser.add_argument("--double-covers", action="store_true")
    parser.add_argument("--site-sets", type=int, metavar="SHEETS")
    parser.add_argument("--sample", type=int, metavar="SETS")
    parser.add_argument("--pairings", type=int, default=4)
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args(argv)

    if args.tori:
        for sites in range(args.tori[0], args.tori[1] + 1, 2):
            classes = bipartite_tori(sites)
            print(f"{sites} sites: {sum(classes.values())} tori in {len(classes)} classes", flush=True)
            for form, size in classes.items():
                result = all_linear_total(Torus(form), args.max_lines)
                if result is None:
                    print(f"  {form} x{size}: more than {args.max_lines} lines, not evaluated", flush=True)
                else:
                    print(
                        f"  {form} x{size}: {result['coverings']} coverings, {result['negative_coverings']} negative, "
                        f"total {result['total']}, average sign {result['average_sign']:.3f}",
                        flush=True,
                    )
    if args.double_covers:
        classes = double_cover_classes()
        rows = []
        for voltage, size in classes.items():
            value = mc.count(*double_cover(voltage))[0]
            rows.append((value, size, embeds(voltage)))
        negative = [r for r in rows if r[0] < 0]
        embedded = sorted(r[0] for r in rows if r[2])
        print(f"{len(rows)} classes of {sum(r[1] for r in rows)} coverings")
        print(f"negative: {len(negative)} classes, {sum(r[1] for r in negative)} coverings, from {min(r[0] for r in negative)} to {max(r[0] for r in negative)}")
        print(f"negative and embedding: {sum(1 for r in negative if r[2])}")
        print(f"embedding: {len(embedded)} classes with values {embedded}")
    if args.site_sets:
        by_full = collections.Counter()
        for fibre in site_sets(args.site_sets):
            by_full[len(lattice_lines(fibre)[2])] += 1
        print(f"{sum(by_full.values())} site sets with {args.site_sets} sites per class (one site fixed)")
        for full, number in sorted(by_full.items()):
            print(f"  {full} full lines: {number}")
    if args.sample:
        found = sample_components(4, args.sample, args.pairings, args.seed)
        values = collections.defaultdict(list)
        for n, value in found.values():
            values[n].append(value)
        for n, vs in sorted(values.items()):
            print(f"{n} sites: {len(vs)} components, {sum(v <= 0 for v in vs)} not positive, smallest {min(vs)} = {min(vs) / mc.N_Q4 ** (n // 16):.3e} N_Q4^{n // 16}")


if __name__ == "__main__":
    main()
