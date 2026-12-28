"""Bounds on the pure-cosmological ADW reference around the tilings by 16-site cubes.

Companion to the reference note docs/references/ADW_Cosmological_Covering_Reference.md
(section 8). The note proves that no all-linear component outweighs the cube per site and that
doubled components filling a region lose a fixed factor per site. The script checks the finite
parts:

* the ten factors of the region bound, in exact rational arithmetic, and the growth that the
  same count gives when the region is not fixed;
* the cost of re-pairing lines of one axis in a long column of cubes (floating point);
* the 48-site doubled component, and a CNF file whose unsatisfiability says that no doubled
  component of the open box 4^4 other than the cube is smaller. Any SAT solver can read it.

    uv run python scripts/research/adw_large_volume_bounds.py
    uv run python scripts/research/adw_large_volume_bounds.py --cnf out.cnf --doubled 23
"""

from __future__ import annotations

import argparse
import importlib.util
import itertools
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

import numpy as np


def _load(path):
    if path.stem in sys.modules:
        return sys.modules[path.stem]
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[path.stem] = module
    spec.loader.exec_module(module)
    return module


replay = _load(Path(__file__).resolve().parents[1] / "replay_adw_cosmological_reference.py")

N_CUBE = 38016
W_CUBE = 317466

# Potentials of a link whose earlier end is doubled (A) or empty (B).
A, B = Fraction(8, 5), Fraction(3, 5)
# Upper bound on u = (3/1024) W_CUBE^(1/8) / z^2 = (W_CUBE / N_CUBE)^(1/8) / 12, where
# z = (3/16) N_CUBE^(1/16) is the weight per site of a cube tiling.
U = Fraction(10866, 100000)


def region_factors():
    """Factors of a site with k links from earlier sites: ([doubled k=0..4], [empty k=0..4])."""
    doubled = [U * A ** (4 - k) / B**k for k in range(5)]
    empty = [comb(4, k) * B ** (4 - k) / A**k for k in range(5)]
    return doubled, empty


def rooted_growth():
    """Growth per site of the same count when a component is explored from one of its sites,
    in both directions along each axis, minimized over the two potentials (floating point)."""

    def worst(a, b):
        u = float(U)
        doubled = (u * (2 * a) ** (4 - k) / b**k for k in range(1, 5))
        empty = (comb(8 - k, 4 - k) * b ** (4 - k) / a**k for k in range(1, 5))
        return max(*doubled, *empty)

    return min((worst(a / 500, b / 500), a / 500, b / 500) for a in range(500, 626) for b in range(200, 251))


# ---------------------------------------------------------------- columns along one axis


def _cube_amplitude():
    """The 3-cube with one open leg per vertex: the part of a cube on one side of an axis."""
    eps = np.zeros((4,) * 4)
    for perm, sign in replay.PERMS:
        eps[perm] = sign
    label = {e: i for i, e in enumerate((v, a) for v in range(8) for a in range(3) if not v >> a & 1)}
    slots = [[label[v & ~(1 << a), a] for a in range(3)] + [12 + v] for v in range(8)]
    tensor, legs = eps, slots[0]
    for v in range(1, 8):
        after = sorted(set(legs) ^ set(slots[v]))
        tensor, legs = np.einsum(tensor, legs, eps, slots[v], after), after
    return tensor


def line_spectra():
    """Eigenvalues of rho_S / N_CUBE for the sets S of re-paired lines, given as bit masks.

    A mask and its complement have the same nonzero eigenvalues, so the smaller set is used."""
    tensor = _cube_amplitude()
    norm = (tensor**2).sum()
    spectra = {}
    for mask in range(256):
        lines = [v for v in range(8) if mask >> v & 1]
        rest = [v for v in range(8) if not mask >> v & 1]
        if (len(lines), lines) > (len(rest), rest):
            continue
        m = tensor.transpose(lines + rest).reshape(4 ** len(lines), -1)
        spectra[mask] = spectra[255 - mask] = np.linalg.eigvalsh(m @ m.T) / norm
    return spectra


# ---------------------------------------------------------------- doubled components in a box


def _links(dims):
    for site in itertools.product(*map(range, dims)):
        for axis in range(4):
            if site[axis] + 1 < dims[axis]:
                yield site, axis


def _step(site, axis, by=1):
    return site[:axis] + (site[axis] + by,) + site[axis + 1 :]


def _ends(link):
    return link[0], _step(*link)


def cube_links(corner):
    points = [tuple(c + d for c, d in zip(corner, shift)) for shift in itertools.product((0, 1), repeat=4)]
    return [(p, a) for p in points for a in range(4) if p[a] == corner[a]]


def cross_times_square():
    """The 48-site component: the 4 x 4 square without its corners, times a 2 x 2 square.

    Returns (doubled sites, links); each link is (lower end, axis)."""
    plane = [p for p in itertools.product(range(4), repeat=2) if not (p[0] in (0, 3) and p[1] in (0, 3))]
    # In the plane the sites form one 12-cycle that turns at every site.
    ring = [((x, y), 0) for x, y in ((1, 0), (0, 1), (2, 1), (0, 2), (2, 2), (1, 3))]
    ring += [((y, x), 1) for (x, y), _ in ring]
    square = list(itertools.product((0, 1), repeat=2))
    links = {(p + q, a) for p, a in ring for q in square}
    links |= {(p + q, 2 + a) for p in plane for q in square for a in range(2) if q[a] == 0}
    return {p + q for p in plane for q in square if sum(p + q) % 2 == 0}, links


def is_packing(doubled, links):
    """Occupancy rules of section 3 for doubled and empty sites."""
    at = {}
    for link in links:
        lower, upper = _ends(link)
        if (lower in doubled) == (upper in doubled):
            return False
        at.setdefault(lower, []).append(link[1])
        at.setdefault(upper, []).append(link[1])
    return set(doubled) <= set(at) and all(
        len(axes) == 4 and (site not in doubled or len(set(axes)) == 4) for site, axes in at.items()
    )


def component_sizes(links):
    root = {}

    def find(x):
        while root.setdefault(x, x) != x:
            x = root[x]
        return x

    for link in links:
        lower, upper = _ends(link)
        root[find(lower)] = find(upper)
    sizes = {}
    for site in list(root):
        sizes[find(site)] = sizes.get(find(site), 0) + 1
    return sorted(sizes.values())


def packing_clauses(dims):
    """Clauses for a nonempty packing of an open box that contains no fully linked 16-site cube.

    Variables: ("D", site), ("E", site), ("L", link). A component that is not a cube is itself
    such a packing, so the smallest solution is the smallest such component."""
    sites = list(itertools.product(*map(range, dims)))
    links = list(_links(dims))
    names = [("D", s) for s in sites] + [("E", s) for s in sites] + [("L", k) for k in links]
    var = {name: i for i, name in enumerate(names, 1)}
    clauses = [[var["D", s] for s in sites]]
    for s in sites:
        d, e = var["D", s], var["E", s]
        clauses.append([-d, -e])
        around = []
        for a in range(4):
            own = [var["L", k] for k in ((s, a), (_step(s, a, -1), a)) if ("L", k) in var]
            around += own
            clauses.append([-d, *own])
            clauses += [[-d, -x, -y] for x, y in itertools.combinations(own, 2)]
        clauses += [[-e, *(-x for x in five)] for five in itertools.combinations(around, 5)]
        clauses += [[-e, *rest] for rest in itertools.combinations(around, len(around) - 3)]
    for k in links:
        x = var["L", k]
        lower, upper = _ends(k)
        for role in "DE":
            clauses.append([-x, -var[role, lower], -var[role, upper]])
        for end in (lower, upper):
            clauses.append([-x, var["D", end], var["E", end]])
    for corner in itertools.product(*(range(d - 1) for d in dims)):
        clauses.append([-var["L", k] for k in cube_links(corner)])
    return var, clauses


def at_most(variables, bound, top):
    """Sequential counter for `at most bound of the variables`; returns (clauses, last index)."""
    n = len(variables)
    s = [[top + i * bound + j + 1 for j in range(bound)] for i in range(n)]
    clauses = []
    for i, x in enumerate(variables):
        clauses.append([-x, s[i][0]])
        if i:
            clauses += [[-s[i - 1][j], s[i][j]] for j in range(bound)]
            clauses += [[-x, -s[i - 1][j - 1], s[i][j]] for j in range(1, bound)]
            clauses.append([-x, -s[i - 1][bound - 1]])
    return clauses, top + n * bound


def write_cnf(path, dims, doubled):
    var, clauses = packing_clauses(dims)
    more, top = at_most([i for (kind, _), i in var.items() if kind == "D"], doubled, len(var))
    clauses += more
    with open(path, "w") as out:
        out.write(f"p cnf {top} {len(clauses)}\n")
        out.writelines(" ".join(map(str, c)) + " 0\n" for c in clauses)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--cnf", help="write the CNF for the box to this file and stop")
    parser.add_argument("--box", type=int, nargs=4, default=(4, 4, 4, 4))
    parser.add_argument("--doubled", type=int, default=23, help="largest number of doubled sites")
    args = parser.parse_args()
    if args.cnf:
        write_cnf(args.cnf, tuple(args.box), args.doubled)
        return
    doubled, empty = region_factors()
    print("factors of a doubled site:", [f"{float(x):.4f}" for x in doubled])
    print("factors of an empty site: ", [f"{float(x):.4f}" for x in empty])
    print("largest for k >= 1:", max(doubled[1:] + empty[1:]), " sum for k = 0:", f"{float(doubled[0] + empty[0]):.4f}")
    print("growth per site when explored from one site: {:.3f} at a = {:.3f}, b = {:.3f}".format(*rooted_growth()))
    print("doubled cube / linear cube, one role:", f"{float(Fraction(3, 1024) ** 8 * W_CUBE / (Fraction(3, 16) ** 16 * N_CUBE)):.3e}")
    spectra = line_spectra()
    for name, mask in (("one line", 0b1), ("two adjacent lines", 0b11), ("a face", 0b1111)):
        print(f"{name}: factor {spectra[mask].max():.4f} per pair of layers")
    for length in (4, 6, 8, 12, 16, 32):
        total = sum((w ** (length // 2)).sum() for w in spectra.values())
        print(f"length {length}: sum over the patterns of one column / tiled value = {total:.4f}")
    sites, links = cross_times_square()
    print("48-site component:", is_packing(sites, links), component_sizes(links))


if __name__ == "__main__":
    main()
