"""Compute n and k of the quarter-turn fermionic-toric code of arXiv:2611.09538 by exact ranks.

Usage: uv run python scripts/research/quarter_turn_code_parameters.py [--L 4] [--J 2]

The code of Hsin (arXiv:2611.09538) lives on a triangulation of the quarter-turn space
`T²_L ⋊_{C4} S¹`: one qubit per triangle, a check `W_t = Z(∂t)` per tetrahedron and a check
`G_e = X(δe) · Z(λ_e)` per edge, with `λ_e(f) = ∫ δe ∪₁ f`. This script rebuilds a triangulation
of that space, verifies that all checks commute, and reports `n` (the number of triangles) and
`k = n − rank` with the rank of the check matrix taken over `F₂` in exact integer arithmetic.

Triangulation. Each unit square of the `L × L` torus is cut into four triangles by its centre.
The quarter turn about a lattice site acts freely on the site–site edges, so they carry an
orientation invariant under it; with every edge into a centre oriented towards the centre this
orders the vertices `a < b < c` of every fibre triangle invariantly. The prism over a fibre
triangle between consecutive layers is cut into the tetrahedra `(a₀ b₀ c₀ c₁)`, `(a₀ b₀ b₁ c₁)`,
`(a₀ a₁ b₁ c₁)`, and layer `J` is glued to layer `0` by the quarter turn. The result is an
ordered Δ-complex (two simplices may share a vertex set), which is what the cup products need.

Scope. `k` is `dim H²(M; F₂)`, which depends only on the manifold: the rank splits into the rank
of the tetrahedron checks and the rank of the `X` parts of the edge checks, so `k` does not test
the decoration `λ_e`. The cup-1 formula is tested only through the commutation of the checks,
which some other formulas also pass. `n` counts the triangles of this triangulation and equals
the paper's `24 L² J` because the cell counts agree. `k = n − rank` assumes the signs of the
checks are chosen so that `−1` is not in the group they generate; the script carries no signs.
The paper does not state its edge-orientation rule; the distance depends on the triangulation
and is not computed here.
"""

import argparse
import itertools


def build_complex(L, J):
    """Ordered simplices of the quarter-turn space, as tuples of `(layer, fibre vertex)`.

    Fibre vertices are `("s", x, y)` for sites and `("c", x, y)` for the centre of the square
    with lower-left corner `(x, y)`.
    """

    def turn(v):
        kind, x, y = v
        if kind == "s":
            return ("s", (-y) % L, x)
        return ("c", (-y - 1) % L, x)

    # Site–site edges are keyed by their endpoints, which needs L ≥ 4 to be unambiguous.
    assert L % 2 == 0 and L >= 4, "L must be even and at least 4"
    # An orientation of the site–site edges invariant under the quarter turn.
    tail = {}
    for x, y in itertools.product(range(L), repeat=2):
        for other in (((x + 1) % L, y), (x, (y + 1) % L)):
            edge = frozenset([("s", x, y), ("s", *other)])
            if edge in tail:
                continue
            a = ("s", x, y)
            members = [a, ("s", *other)]
            for _ in range(4):
                assert tail.setdefault(frozenset(members), members[0]) == members[0], \
                    "the quarter turn does not act freely on the edges"
                members = [turn(members[0]), turn(members[1])]

    triangles = []
    for x, y in itertools.product(range(L), repeat=2):
        corners = [("s", x, y), ("s", (x + 1) % L, y),
                   ("s", (x + 1) % L, (y + 1) % L), ("s", x, (y + 1) % L)]
        for i in range(4):
            p, q = corners[i], corners[(i + 1) % 4]
            a = tail[frozenset([p, q])]
            b = q if a == p else p
            triangles.append((a, b, ("c", x, y)))
    assert len(set(triangles)) == 4 * L * L
    assert {tuple(turn(v) for v in t) for t in triangles} == set(triangles), \
        "the vertex ordering is not invariant under the quarter turn"

    def canonical(simplex):
        """Identify layer `J` with layer `0` through the quarter turn."""
        if all(layer == J for layer, _ in simplex):
            return tuple((0, turn(v)) for _, v in simplex)
        return simplex

    tetrahedra = []
    for j in range(J):
        for a, b, c in triangles:
            a0, b0, c0, a1, b1, c1 = [(j + d, v) for d in (0, 1) for v in (a, b, c)]
            tetrahedra += [(a0, b0, c0, c1), (a0, b0, b1, c1), (a0, a1, b1, c1)]
    faces, edges = set(), set()
    for t in tetrahedra:
        for drop in range(4):
            faces.add(canonical(t[:drop] + t[drop + 1:]))
        for pair in itertools.combinations(t, 2):
            edges.add(canonical(pair))
    vertices = {canonical((v,))[0] for e in edges for v in e}
    return sorted(vertices), sorted(edges), sorted(faces), tetrahedra, canonical


def check_matrix(L, J):
    """Rows `(x, z)` of the checks as integer bit masks over the triangles, and the counts."""
    vertices, edges, faces, tetrahedra, canonical = build_complex(L, J)
    face_index = {f: i for i, f in enumerate(faces)}
    assert len(vertices) - len(edges) + len(faces) - len(tetrahedra) == 0, "Euler characteristic"

    def face(t, *positions):
        return face_index[canonical(tuple(t[p] for p in positions))]

    def coboundary(edge):
        """`δe` as a bit mask over triangles (with multiplicity mod 2)."""
        mask = 0
        for f, i in face_index.items():
            for drop in range(3):
                if canonical(f[:drop] + f[drop + 1:]) == edge:
                    mask ^= 1 << i
        return mask

    rows = []
    for t in tetrahedra:
        z = 0
        for drop in range(4):
            z ^= 1 << face(t, *[p for p in range(4) if p != drop])
        rows.append((0, z))
    for e in edges:
        x = coboundary(e)
        # λ_e(f) = Σ_t (δe ∪₁ f)(t), with (a ∪₁ b)(0123) = a(023) b(012) + a(013) b(123).
        z = 0
        for t in tetrahedra:
            if (x >> face(t, 0, 2, 3)) & 1:
                z ^= 1 << face(t, 0, 1, 2)
            if (x >> face(t, 0, 1, 3)) & 1:
                z ^= 1 << face(t, 1, 2, 3)
        rows.append((x, z))
    counts = {"vertices": len(vertices), "edges": len(edges), "triangles": len(faces),
              "tetrahedra": len(tetrahedra)}
    return rows, counts


def all_commute(rows):
    """Whether every pair of checks commutes: `x·z' + z·x' = 0` over `F₂`."""
    for (x1, z1), (x2, z2) in itertools.combinations(rows, 2):
        if (bin(x1 & z2).count("1") + bin(z1 & x2).count("1")) % 2:
            return False
    return True


def rank_f2(vectors):
    """Rank over `F₂` of integer bit masks."""
    pivots = {}
    for v in vectors:
        while v:
            top = v.bit_length() - 1
            if top not in pivots:
                pivots[top] = v
                break
            v ^= pivots[top]
    return len(pivots)


def code_parameters(L, J):
    rows, counts = check_matrix(L, J)
    n = counts["triangles"]
    assert all_commute(rows), "the checks do not commute"
    rank = rank_f2([(x << n) | z for x, z in rows])
    return {"L": L, "J": J, "n": n, "k": n - rank, "rank": rank, "checks": len(rows), **counts}


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--L", type=int, default=4, help="fibre side (even)")
    parser.add_argument("--J", type=int, default=2, help="number of layers")
    args = parser.parse_args()
    print(code_parameters(args.L, args.J))


if __name__ == "__main__":
    main()
