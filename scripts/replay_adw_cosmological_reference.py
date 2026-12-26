"""Exact replay of the pure-cosmological ADW lattice reference as a signed covering model.

    uv run python scripts/replay_adw_cosmological_reference.py            # core receipt (about two and a half minutes)
    uv run python scripts/replay_adw_cosmological_reference.py --rings    # adds all 4,096 four-cube rings (about four minutes)

The regulator is the declared hypercubic one: four barred and four unbarred Grassmann
generators per site, one compact Spin(4) = SU(2)_L x SU(2)_R link per anchored edge, the
quarter coframe T_(x,mu,A), and the weight exp(g1 * sum_x D_x) with
D_x = eps_ABCD T_(x,0,A) T_(x,1,B) T_(x,2,C) T_(x,3,D), at g2 = 0 and zero source.

Every number below is exact: Gaussian rationals for the Grassmann/Haar algebra, Python
integers for the colouring counts. The derivation, scope and status of each statement are
in docs/references/ADW_Cosmological_Covering_Reference.md.
"""

from __future__ import annotations

import argparse
import itertools
import json
import time
from fractions import Fraction as Fr
from itertools import permutations

# --------------------------------------------------------------------------------------
# Gaussian rationals as (re, im) tuples of Fractions
# --------------------------------------------------------------------------------------


def g(re=0, im=0):
    return (Fr(re), Fr(im))


ZERO, ONE, I_ = g(0), g(1), g(0, 1)


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gneg(a):
    return (-a[0], -a[1])


def gscale(a, r):
    return (a[0] * r, a[1] * r)


def gconj(a):
    return (a[0], -a[1])


def giszero(a):
    return a[0] == 0 and a[1] == 0


def ginv(a):
    d = a[0] * a[0] + a[1] * a[1]
    return (a[0] / d, -a[1] / d)


def greal(a):
    assert a[1] == 0, a
    return a[0]


# --------------------------------------------------------------------------------------
# Small matrices over Q(i); gamma matrices and the quaternion basis of a Spin(4) link
# --------------------------------------------------------------------------------------


def mat(rows):
    return [[x if isinstance(x, tuple) else g(x) for x in r] for r in rows]


def mmul(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    out = [[ZERO] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s = ZERO
            for l in range(k):
                if not giszero(A[i][l]) and not giszero(B[l][j]):
                    s = gadd(s, gmul(A[i][l], B[l][j]))
            out[i][j] = s
    return out


def madd(A, B):
    return [[gadd(a, b) for a, b in zip(r, s)] for r, s in zip(A, B)]


def mscale(A, c):
    return [[gmul(a, c) for a in r] for r in A]


def mdag(A):
    return [[gconj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]


def mtrans(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def block(a, b, c, d):
    return [ra + rb for ra, rb in zip(a, b)] + [rc + rd for rc, rd in zip(c, d)]


I2 = mat([[1, 0], [0, 1]])
Z2 = mat([[0, 0], [0, 0]])
SIG = [mat([[0, 1], [1, 0]]), mat([[0, gneg(I_)], [I_, 0]]), mat([[1, 0], [0, -1]])]
# gamma_j = [[0, -i sigma_j], [i sigma_j, 0]], gamma_4 = [[0, I], [I, 0]]
GAMMA = [block(Z2, mscale(s, gneg(I_)), mscale(s, I_), Z2) for s in SIG] + [block(Z2, I2, I2, Z2)]
# Omega = diag(U_L, U_R); each SU(2) factor is q0 I + i q.sigma with (q0..q3) on the unit S^3.
_QB2 = [I2] + [mscale(s, I_) for s in SIG]
LINK_BASIS = [block(q, Z2, Z2, Z2) for q in _QB2] + [block(Z2, Z2, Z2, q) for q in _QB2]
LINK_BASIS_DAG = [mdag(E) for E in LINK_BASIS]


def _perm_sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s


PERMS = [(p, _perm_sign(p)) for p in permutations(range(4))]
EPS = dict(PERMS)

# --------------------------------------------------------------------------------------
# Grassmann polynomials: dict bitmask -> coefficient; monomials are increasing products.
# Site s owns generators 8s..8s+3 (barred) and 8s+4..8s+7 (unbarred); the site top is
# barpsi_1..barpsi_4 psi_1..psi_4, so the Berezin integral is the full-mask coefficient.
# --------------------------------------------------------------------------------------


def gen_bar(site, i):
    return 8 * site + i


def gen_psi(site, i):
    return 8 * site + 4 + i


def mono_mul_sign(a, b):
    s = 0
    bb = b
    while bb:
        low = bb & -bb
        s += bin(a >> low.bit_length()).count("1")
        bb ^= low
    return -1 if s & 1 else 1


def pmul(P, Q):
    out = {}
    for a, ca in P.items():
        for b, cb in Q.items():
            if a & b:
                continue
            c = gmul(ca, cb)
            if mono_mul_sign(a, b) < 0:
                c = gneg(c)
            m = a | b
            out[m] = gadd(out[m], c) if m in out else c
    return {m: c for m, c in out.items() if not giszero(c)}


def padd(P, Q, s=ONE):
    out = dict(P)
    for m, c in Q.items():
        c = gmul(c, s)
        out[m] = gadd(out[m], c) if m in out else c
    return {m: c for m, c in out.items() if not giszero(c)}


def pscale(P, s):
    return {m: gmul(c, s) for m, c in P.items()}


def mono2(i, j):
    a, b = 1 << i, 1 << j
    return {a | b: (ONE if mono_mul_sign(a, b) > 0 else gneg(ONE))}


def bilinear(site_bar, M, site_psi):
    out = {}
    for i in range(4):
        for j in range(4):
            if not giszero(M[i][j]):
                out = padd(out, mono2(gen_bar(site_bar, i), gen_psi(site_psi, j)), M[i][j])
    return out


def top_coeff(P, nsites):
    return P.get((1 << (8 * nsites)) - 1, ZERO)


# --------------------------------------------------------------------------------------
# Coframe pieces on one anchored link  x --Omega--> y  (y = x + mu)
# --------------------------------------------------------------------------------------

QUARTER = g(Fr(1, 4))


def tail_components(x, y, A, second_sign=-1):
    """Part of T_(x,mu,A) on Omega_(x,mu): (1/4)[barpsi_x g_A Om^dag psi_y - barpsi_y Om g_A psi_x].

    Returned as the list of its eight quaternion-coordinate components. ``second_sign`` exists
    only so that a mutant can drop the relative sign.
    """
    comps = []
    for E, Ed in zip(LINK_BASIS, LINK_BASIS_DAG):
        p = bilinear(x, mmul(GAMMA[A], Ed), y)
        p = padd(p, bilinear(y, mmul(E, GAMMA[A]), x), g(second_sign))
        comps.append(pscale(p, QUARTER))
    return comps


def head_components(x, y, B, second_sign=-1):
    """Part of T_(y,mu,B) on Omega_(x,mu): (1/4)[barpsi_x Om^dag g_B psi_y - barpsi_y g_B Om psi_x]."""
    comps = []
    for E, Ed in zip(LINK_BASIS, LINK_BASIS_DAG):
        p = bilinear(x, mmul(Ed, GAMMA[B]), y)
        p = padd(p, bilinear(y, mmul(GAMMA[B], E), x), g(second_sign))
        comps.append(pscale(p, QUARTER))
    return comps


def haar2(c1, c2):
    """E[B B'] for B = sum_c q_c B_c under normalized Haar on S^3 x S^3: E[q_c q_c'] = delta/4."""
    out = {}
    for a, b in zip(c1, c2):
        out = padd(out, pmul(a, b))
    return pscale(out, QUARTER)


# --------------------------------------------------------------------------------------
# Local kernels
# --------------------------------------------------------------------------------------


def chiral_scalars(site):
    out = {}
    for chi in (0, 1):
        i1, i2 = 2 * chi, 2 * chi + 1
        n = padd(mono2(gen_bar(site, i1), gen_psi(site, i1)), mono2(gen_bar(site, i2), gen_psi(site, i2)))
        b = mono2(gen_bar(site, i1), gen_bar(site, i2))
        p = mono2(gen_psi(site, i1), gen_psi(site, i2))
        out[chi] = (n, b, p)
    return out


def scalar_kernel(x, y):
    """K_xy = sum_chi [ n_(x,opp) n_(y,chi) - 2 b_(x,opp) p_(y,chi) - 2 p_(x,opp) b_(y,chi) ]."""
    ox, oy = chiral_scalars(x), chiral_scalars(y)
    out = {}
    for chi in (0, 1):
        n_x, b_x, p_x = ox[1 - chi]
        n_y, b_y, p_y = oy[chi]
        out = padd(out, pmul(n_x, n_y))
        out = padd(out, pmul(b_x, p_y), g(-2))
        out = padd(out, pmul(p_x, b_y), g(-2))
    return out


_EPS2 = mat([[0, 1], [-1, 0]])
_EPS2INV = mat([[0, -1], [1, 0]])


def _quad(rows, M, cols):
    out = {}
    for i in range(2):
        for j in range(2):
            if not giszero(M[i][j]):
                out = padd(out, mono2(rows[i], cols[j]), M[i][j])
    return out


def vector_multiplets(site):
    """The four copies V_a^A (a = 0..3) of the Spin(4) vector inside the degree-two site algebra."""
    barL = [gen_bar(site, 0), gen_bar(site, 1)]
    barR = [gen_bar(site, 2), gen_bar(site, 3)]
    psiL = [gen_psi(site, 0), gen_psi(site, 1)]
    psiR = [gen_psi(site, 2), gen_psi(site, 3)]

    def lr(A):
        return [r[2:] for r in GAMMA[A][:2]]

    def rl(A):
        return [r[:2] for r in GAMMA[A][2:]]

    return [
        [_quad(barL, lr(A), psiR) for A in range(4)],
        [_quad(barR, rl(A), psiL) for A in range(4)],
        [_quad(barL, mmul(lr(A), _EPS2INV), barR) for A in range(4)],
        [_quad(psiL, mmul(mtrans(_EPS2), lr(A)), psiR) for A in range(4)],
    ]


def _solve(rows, n):
    M = [r[0][:] + [r[1]] for r in rows]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if not giszero(M[i][c])), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = ginv(M[r][c])
        M[r] = [gmul(x, inv) for x in M[r]]
        for i in range(len(M)):
            if i != r and not giszero(M[i][c]):
                f = M[i][c]
                M[i] = [gadd(x, gneg(gmul(f, y))) for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    consistent = all(giszero(M[i][n]) for i in range(r, len(M)))
    sol = [ZERO] * n
    for i, c in enumerate(piv):
        sol[c] = M[i][n]
    return sol, consistent, len(piv)


def local_kernels():
    """Return (C, t) and assert every local identity on a single anchored link 0 -> 1."""
    F = [tail_components(0, 1, A) for A in range(4)]
    B = [head_components(0, 1, A) for A in range(4)]
    K = scalar_kernel(0, 1)
    for A in range(4):
        for Bi in range(4):
            expect = K if A == Bi else {}
            assert pscale(haar2(F[A], F[Bi]), g(16)) == expect
            assert pscale(haar2(B[A], B[Bi]), g(16)) == expect
    H = [[pscale(haar2(F[A], B[Bi]), g(16)) for Bi in range(4)] for A in range(4)]
    Vx, Vy = vector_multiplets(0), vector_multiplets(1)
    basis = [(a, b) for a in range(4) for b in range(4)]
    rows = []
    for A in range(4):
        for Bi in range(4):
            prods = [pmul(Vx[a][A], Vy[b][Bi]) for a, b in basis]
            monos = set(H[A][Bi])
            for p in prods:
                monos |= set(p)
            for m in monos:
                rows.append(([p.get(m, ZERO) for p in prods], H[A][Bi].get(m, ZERO)))
    sol, consistent, rank = _solve(rows, 16)
    assert consistent and rank == 16
    C = [[greal(sol[4 * a + b]) for b in range(4)] for a in range(4)]
    tops = {}
    for idx in itertools.product(range(4), repeat=4):
        tot = ZERO
        for p, s in PERMS:
            poly = pmul(pmul(Vx[idx[0]][p[0]], Vx[idx[1]][p[1]]), pmul(Vx[idx[2]][p[2]], Vx[idx[3]][p[3]]))
            tot = gadd(tot, gscale(top_coeff(poly, 1), s))
        if not giszero(tot):
            tops[idx] = tot
    assert set(tops) == set(EPS)
    tvals = {gscale(v, EPS[k]) for k, v in tops.items()}
    assert len(tvals) == 1
    return C, greal(tvals.pop())


def one_site_quartic():
    """Convention check against the recorded one-site coefficient 25/128 of J_(mu A)^4."""
    out = []
    for A in (0, 3):
        comps = []
        for E, Ed in zip(LINK_BASIS, LINK_BASIS_DAG):
            D = madd(Ed, mscale(E, g(-1)))
            M = madd(mmul(GAMMA[A], D), mmul(D, GAMMA[A]))
            comps.append(pscale(bilinear(0, M, 0), QUARTER))
        SL, SR = {}, {}
        for k in range(4):
            SL = padd(SL, pmul(comps[k], comps[k]))
        for k in range(4, 8):
            SR = padd(SR, pmul(comps[k], comps[k]))
        # E[u^4]-type moments on S^3: E[(u.a)^4] = 3|a|^4/24, independent factors multiply
        e4 = padd(padd(pscale(pmul(SL, SL), g(Fr(1, 8))), pscale(pmul(SR, SR), g(Fr(1, 8)))), pscale(pmul(SL, SR), g(Fr(6, 16))))
        out.append(greal(gscale(top_coeff(e4, 1), Fr(1, 24))))
    return out


# --------------------------------------------------------------------------------------
# Complete two-site control: direct top-coefficient extraction with no occupancy filter
# --------------------------------------------------------------------------------------


def two_site_direct(second_sign=-1, merge_anchors=False, square_factor=Fr(1, 2), misplaced_gamma=False):
    """[exp(g1 (D_0 + D_1))]_(g1^2) on the two-site lattice Z^4 modulo its even sublattice.

    Both neighbours of a site along every axis are the other site, through two independent
    links, so there are eight anchored links. (This is not the 2 x 1 x 1 x 1 torus, whose
    six self-links make the coefficient vanish.)

    Uses only independence of the four axes and the quaternion second moment.

    ``second_sign=+1`` flips the relative sign inside the coframe. On a bipartite lattice that is
    the substitution psi -> -psi on one sublattice, so the result must NOT change (a symmetry
    control). Mutants that must change it: ``misplaced_gamma`` puts gamma on the wrong side of
    the link in the backward hop; ``merge_anchors`` treats the two anchored links of an axis as
    one variable; ``square_factor=1`` drops the Taylor factorial.
    """

    def parts(u):
        w = 1 - u
        return {
            u: [tail_components(u, w, A, second_sign) for A in range(4)],
            w: [(tail_components if misplaced_gamma else head_components)(w, u, A, second_sign) for A in range(4)],
        }

    TP = [parts(0), parts(1)]

    def P(u, v, A, B):
        if merge_anchors:
            cu = [padd(a, b) for a, b in zip(TP[u][0][A], TP[u][1][A])]
            cv = [padd(a, b) for a, b in zip(TP[v][0][B], TP[v][1][B])]
            return haar2(cu, cv)
        out = {}
        for link in (0, 1):
            out = padd(out, haar2(TP[u][link][A], TP[v][link][B]))
        return out

    full = (1 << 16) - 1

    def top_of_product(X, Y):
        tot = ZERO
        for a, ca in X.items():
            cb = Y.get(full ^ a)
            if cb is None:
                continue
            c = gmul(ca, cb)
            tot = gadd(tot, c if mono_mul_sign(a, full ^ a) > 0 else gneg(c))
        return tot

    def integral(u, v):
        Pt = [[P(u, v, A, B) for B in range(4)] for A in range(4)]
        R = {}
        for A0, A1, B0, B1 in itertools.product(range(4), repeat=4):
            if A0 != A1 and B0 != B1:
                R[(A0, A1, B0, B1)] = pmul(Pt[A0][B0], Pt[A1][B1])
        tot = ZERO
        for pa, sa in PERMS:
            for pb, sb in PERMS:
                c = top_of_product(R[(pa[0], pa[1], pb[0], pb[1])], R[(pa[2], pa[3], pb[2], pb[3])])
                tot = gadd(tot, gscale(c, sa * sb))
        return greal(tot)

    i00, i01, i11 = integral(0, 0), integral(0, 1), integral(1, 1)
    return {"I[D0^2]": i00, "I[D0 D1]": i01, "I[D1^2]": i11, "c2": square_factor * (i00 + i11) + i01}


# --------------------------------------------------------------------------------------
# Signed epsilon-networks on graphs with one edge per axis at every vertex
# --------------------------------------------------------------------------------------


def greedy_order(nbr):
    n = len(nbr)
    done = [False] * n
    order, open_edges, cand = [], set(), set()

    def edge(v, mu):
        w = nbr[v][mu]
        return (min(v, w), max(v, w), mu)

    while len(order) < n:
        pool = cand if cand else [next(v for v in range(n) if not done[v])]
        best = min(pool, key=lambda v: (sum(-1 if edge(v, mu) in open_edges else 1 for mu in range(4)), v))
        done[best] = True
        order.append(best)
        cand.discard(best)
        for mu in range(4):
            e = edge(best, mu)
            open_edges.symmetric_difference_update({e})
            if not done[nbr[best][mu]]:
                cand.add(nbr[best][mu])
    return order


def eps_network(nbr, order=None, form=None, legcol=None):
    """sum over edge colourings of prod_x eps(colours at x in axis order) prod_e form(e).

    ``nbr[v][mu]`` is the axis-mu neighbour of v, or ('leg', id) for a dangling half-edge whose
    colour is fixed to ``legcol[id]``. ``form`` is None (identity bond form: the signed count N_G
    of proper 4-edge-colourings) or a dict colour -> (partner colour, factor) describing a
    monomial symmetric bond matrix such as the kernel C.
    """
    n = len(nbr)
    if order is None:
        order = greedy_order(nbr) if legcol is None else list(range(n))

    def edge(v, mu):
        w = nbr[v][mu]
        return w if isinstance(w, tuple) else (min(v, w), max(v, w), mu)

    frontier, states = [], {(): 1}
    for v in order:
        es = [edge(v, mu) for mu in range(4)]
        fidx = {e: i for i, e in enumerate(frontier)}
        legfix = [legcol[e[1]] if e[0] == "leg" else None for e in es]
        pos = [fidx.get(e) if e[0] != "leg" else None for e in es]
        keep = [i for i in range(len(frontier)) if frontier[i] not in es]
        newslots = [mu for mu in range(4) if pos[mu] is None and legfix[mu] is None]
        new = {}
        for st, val in states.items():
            fixed = [st[p] if p is not None else legfix[mu] for mu, p in enumerate(pos)]
            fc = [c for c in fixed if c is not None]
            if len(set(fc)) < len(fc):
                continue
            base = tuple(st[i] for i in keep)
            for p, s in PERMS:
                if any(fixed[mu] is not None and fixed[mu] != p[mu] for mu in range(4)):
                    continue
                if form is None:
                    key, w = base + tuple(p[mu] for mu in newslots), s * val
                else:
                    w = s * val
                    out = []
                    for mu in newslots:
                        partner, factor = form[p[mu]]
                        out.append(partner)
                        w *= factor
                    key = base + tuple(out)
                new[key] = new.get(key, 0) + w
        frontier = [frontier[i] for i in keep] + [es[mu] for mu in newslots]
        states = {k: x for k, x in new.items() if x != 0}
    assert not frontier
    return states.get((), 0)


def q4_graph():
    return [[v ^ (1 << mu) for mu in range(4)] for v in range(16)]


def torus_covering(L, flipped):
    """All-linear covering of the L^4 torus: on each axis-mu line the dimers start at even
    positions, or at odd positions if (mu, transverse coordinates) is in ``flipped``."""

    def idx(x):
        i = 0
        for c in x:
            i = i * L + c
        return i

    nbr = [[None] * 4 for _ in range(L**4)]
    for x in itertools.product(range(L), repeat=4):
        for mu in range(4):
            p = 1 if (mu, x[:mu] + x[mu + 1 :]) in flipped else 0
            s = 1 if (x[mu] - p) % 2 == 0 else -1
            y = list(x)
            y[mu] = (y[mu] + s) % L
            nbr[idx(x)][mu] = idx(tuple(y))
    return nbr


def components(nbr):
    seen = [-1] * len(nbr)
    comps = []
    for v in range(len(nbr)):
        if seen[v] >= 0:
            continue
        seen[v] = len(comps)
        stack, comp = [v], [v]
        while stack:
            u = stack.pop()
            for w in nbr[u]:
                if seen[w] < 0:
                    seen[w] = len(comps)
                    stack.append(w)
                    comp.append(w)
        comps.append(comp)
    return comps


def subgraph(nbr, comp):
    m = {v: i for i, v in enumerate(comp)}
    return [[m[w] for w in nbr[v]] for v in comp]


def cube_sorted(comp, L):
    """Order the sites of a torus component cube by cube, Gray-coded inside each 2^4 cube, so the
    contraction frontier stays small when cubes are joined by few re-paired lines."""

    def key(v):
        x = []
        for _ in range(4):
            x.append(v % L)
            v //= L
        x.reverse()
        inner = sum((c % 2) << ax for ax, c in enumerate(x))
        return (tuple(c // 2 for c in x), _GRAY.index(inner))

    return sorted(comp, key=key)


# --------------------------------------------------------------------------------------
# Doubled-centre loop sum
# --------------------------------------------------------------------------------------


def two_factor_loop_sum(n, edges):
    """W_G = sum over spanning 2-factors H of 3^(c(H) + c(G - H)) for a 4-regular multigraph."""
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        inc[u].append(i)
        inc[v].append(i)
    assert all(len(x) == 4 for x in inc)

    def cycles(sel):
        adj = [[] for _ in range(n)]
        for i in sel:
            u, v = edges[i]
            adj[u].append((v, i))
            adj[v].append((u, i))
        seen, c = [False] * n, 0
        for s in range(n):
            if seen[s]:
                continue
            c += 1
            prev, cur = None, s
            while not seen[cur]:
                seen[cur] = True
                w, i = next((w, i) for (w, i) in adj[cur] if i != prev)
                prev, cur = i, w
        return c

    total, count = 0, 0
    choice, deg = [0] * len(edges), [0] * n

    def rec(k):
        nonlocal total, count
        if k == len(edges):
            H = [i for i in range(len(edges)) if choice[i]]
            Hc = [i for i in range(len(edges)) if not choice[i]]
            total += 3 ** (cycles(H) + cycles(Hc))
            count += 1
            return
        u, v = edges[k]
        rem_u = sum(1 for i in inc[u] if i > k)
        rem_v = sum(1 for i in inc[v] if i > k)
        for c in (1, 0):
            du, dv = deg[u] + c, deg[v] + c
            if du > 2 or dv > 2 or du + rem_u < 2 or dv + rem_v < 2:
                continue
            choice[k] = c
            deg[u] += c
            deg[v] += c
            rec(k + 1)
            deg[u] -= c
            deg[v] -= c
        choice[k] = 0

    rec(0)
    return total, count


# --------------------------------------------------------------------------------------
# Cube tensors with two cut edges, for ring coverings
# --------------------------------------------------------------------------------------

_GRAY = [0, 1, 3, 2, 6, 7, 5, 4, 12, 13, 15, 14, 10, 11, 9, 8]


def two_cut_coefficients(cuts):
    """A Q4 cube with two cut edges is an SO(4)-invariant in V^(x4):
    alpha d_aa' d_bb' + beta d_ab d_a'b' + gamma d_ab' d_a'b + eta eps_aa'bb'."""
    nbr = q4_graph()
    for k, (mu, v) in enumerate(cuts):
        assert not (v >> mu) & 1
        nbr[v][mu] = ("leg", 2 * k)
        nbr[v | (1 << mu)][mu] = ("leg", 2 * k + 1)

    def ev(cols):
        return eps_network(nbr, order=_GRAY, legcol=cols)

    al, be, ga, et = ev((0, 0, 1, 1)), ev((0, 1, 0, 1)), ev((0, 1, 1, 0)), ev((0, 1, 2, 3))
    assert ev((0, 0, 0, 0)) == al + be + ga and ev((2, 3, 3, 2)) == ga and ev((3, 3, 2, 2)) == al
    return al, be, ga, et


def ring_survey():
    """Signed counts of all 8^4 coverings in which four cubes are joined in a ring by one re-paired
    line per side (two axis-0 lines and two axis-1 lines)."""
    tr = list(itertools.product((0, 1), repeat=3))

    def vert(mu, t):
        v, k = 0, 0
        for ax in range(4):
            if ax != mu:
                v |= t[k] << ax
                k += 1
        return v

    def tensor(co):
        al, be, ga, et = co
        return {
            (a, b, c, d): al * (a == b) * (c == d) + be * (a == c) * (b == d) + ga * (a == d) * (b == c) + et * EPS.get((a, b, c, d), 0)
            for a, b, c, d in itertools.product(range(4), repeat=4)
        }

    M = {(a, b): tensor(two_cut_coefficients([(0, vert(0, a)), (1, vert(1, b))])) for a in tr for b in tr}
    idx = list(itertools.product(range(4), repeat=2))

    def pair(MA, MB):
        # A[al,au,bl,bu] B[au,al,cl,cu] -> X[(bl,bu),(cl,cu)]
        return {(r, s): sum(MA[(p, q) + r] * MB[(q, p) + s] for p, q in idx) for r in idx for s in idx}

    hist = {}
    for ab, cd in itertools.product(tr, repeat=2):
        for ad, bc in itertools.product(tr, repeat=2):
            X = pair(M[(ab, ad)], M[(ab, bc)])
            # D[dl,du,bu,bl] C[du,dl,cu,cl] -> Y[(bl,bu),(cl,cu)]
            MD, MC = M[(cd, ad)], M[(cd, bc)]
            Y = {(r, s): sum(MD[(p, q) + (r[1], r[0])] * MC[(q, p) + (s[1], s[0])] for p, q in idx) for r in idx for s in idx}
            val = sum(X[k] * Y[k] for k in X)
            hist[val] = hist.get(val, 0) + 1
    return hist


# --------------------------------------------------------------------------------------
# Receipt
# --------------------------------------------------------------------------------------


def link_parity_support(V):
    """Does some assignment of V link-linear coframes to the V links of one axis on a cyclic
    line (each coframe on its forward or backward link) give every link an even degree?

    An illustration of the odd-volume zero by piece counting on one line. The statement itself
    is proved in the note by a centre flip on all links of one axis, which needs no counting."""
    for choice in itertools.product((0, 1), repeat=V):
        deg = [0] * V
        for x, c in enumerate(choice):
            deg[(x - c) % V] += 1
        if all(d % 2 == 0 for d in deg):
            return True
    return False


def tree_covering_L4():
    """A connected all-linear covering of the 4^4 torus: 15 re-paired lines joining the 16 cubes
    along a Gray-code path of cube positions."""
    flipped = set()
    for a, b in zip(_GRAY, _GRAY[1:]):
        mu = (a ^ b).bit_length() - 1
        cube = [2 * ((a >> ax) & 1) for ax in range(4)]
        flipped.add((mu, tuple(cube[:mu] + cube[mu + 1 :])))
    return flipped


def run(rings=False, verbose=True):
    out = {}
    t0 = time.time()

    def say(*a):
        if verbose:
            print(*a, flush=True)

    out["one_site_J4"] = [str(x) for x in one_site_quartic()]
    assert out["one_site_J4"] == ["25/128", "25/128"]
    say("convention check: one-site J^4 coefficients", out["one_site_J4"], "(recorded 25/128)")

    C, t = local_kernels()
    out["C"] = [[str(x) for x in r] for r in C]
    out["t"] = str(t)
    detC = C[0][0] * C[1][1] * (C[2][2] * C[3][3] - C[2][3] * C[3][2])
    assert C == [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]] and t == -48 and detC == -1
    say("anchor kernels: 16 E[T_x T_x] = delta K ;  16 E[T_x T_y] = sum C_ab V_a V_b ;  C =", C, " t =", t)

    direct = two_site_direct()
    reduced_L = Fr(1, 8) ** 4 * t * t * 24 * detC
    reduced_D = Fr(1, 2) * 24 * Fr(1, 8) ** 4 * (2**4 * 6 * 9)
    assert direct["I[D0 D1]"] == reduced_L and Fr(1, 2) * direct["I[D0^2]"] == reduced_D == Fr(1, 2) * direct["I[D1^2]"]
    assert direct["c2"] == Fr(-135, 16)
    out["two_site"] = {k: str(v) for k, v in direct.items()}
    say("two-site direct extraction:", out["two_site"], " reduced:", reduced_L, "+ 2 x", reduced_D)
    assert two_site_direct(second_sign=+1)["c2"] == Fr(-135, 16)
    say("symmetry control: flipping the relative coframe sign leaves the two-site value unchanged")
    mutants = {
        "misplaced gamma": two_site_direct(misplaced_gamma=True)["c2"],
        "merged anchors": two_site_direct(merge_anchors=True)["c2"],
        "dropped factorial": two_site_direct(square_factor=Fr(1))["c2"],
    }
    assert all(v != Fr(-135, 16) for v in mutants.values())
    out["two_site_mutants"] = {k: str(v) for k, v in mutants.items()}
    say("mutants (all rejected):", out["two_site_mutants"])

    n_q4 = eps_network(q4_graph())
    form = {0: (0, 1), 1: (1, 1), 2: (3, -1), 3: (2, -1)}
    assert eps_network(q4_graph(), form=form) == detC**8 * n_q4
    unsigned = _unsigned(q4_graph())
    out["N_Q4"], out["N_Q4_unsigned"] = n_q4, unsigned
    assert n_q4 == 38016 and unsigned == 44160
    say("tiled cube: signed colouring count N_Q4 =", n_q4, " (unsigned", unsigned, ")")

    q4_edges = [(v, v ^ (1 << mu)) for v in range(16) for mu in range(4) if not (v >> mu) & 1]
    assert two_factor_loop_sum(2, [(0, 1)] * 4) == (54, 6)
    W, nfac = two_factor_loop_sum(16, q4_edges)
    out["W_Q4"], out["Q4_two_factors"] = W, nfac
    a_l = Fr(48**16 * n_q4, 8**32)
    b_e = Fr(24**8 * 2**32 * W, 8**32)
    c16 = a_l + Fr(2, 2**8) * b_e
    assert W >= 3**8 and c16 >= Fr(3**16, 2**47)
    out["N16"] = {"A_L": str(a_l), "B_E": str(b_e), "c16": str(c16)}
    say("16-site double-anchor torus: W =", W, " A_L =", a_l, " B_E = B_O =", b_e, " c16 =", c16, "~", float(c16))

    out["odd_volume_support"] = {V: link_parity_support(V) for V in range(2, 9)}
    assert all(ok == (V % 2 == 0) for V, ok in out["odd_volume_support"].items())
    say("link-parity support per axis by volume:", out["odd_volume_support"])

    cov = {}
    for label, flipped in (
        ("one line", {(0, (0, 0, 0))}),
        ("two lines, same cube pair, adjacent", {(0, (0, 0, 0)), (0, (0, 0, 1))}),
        ("two lines, same cube pair, face diagonal", {(0, (0, 0, 0)), (0, (0, 1, 1))}),
        ("two lines, same cube pair, antipodal", {(0, (0, 0, 0)), (0, (1, 1, 1))}),
        ("two lines, chain of three cubes", {(0, (0, 0, 0)), (1, (0, 0, 0))}),
    ):
        nbr = torus_covering(4, flipped)
        comps = components(nbr)
        big = [c for c in comps if len(c) != 16]
        assert len(big) == 1
        N = eps_network(subgraph(nbr, cube_sorted(big[0], 4)), order=list(range(len(big[0]))))
        cov[label] = {"sites": len(big[0]), "N": N, "ratio": str(Fr(N, n_q4 ** (len(big[0]) // 16)))}
        assert N > 0
        say("covering:", label, cov[label])
    assert cov["one line"]["ratio"] == "1/4" and cov["two lines, chain of three cubes"]["ratio"] == "1/16"
    assert cov["two lines, same cube pair, adjacent"]["ratio"] == "53/243"
    assert cov["two lines, same cube pair, face diagonal"]["ratio"] == "2033/29403"
    assert cov["two lines, same cube pair, antipodal"]["ratio"] == "23/363"
    # The connected 256-site covering is not contracted here: each of its 15 re-paired lines
    # joins two distinct components, so its count follows from the two-edge rule. Only its
    # connectivity is computed.
    tree = tree_covering_L4()
    comps = components(torus_covering(4, tree))
    assert len(tree) == 15 and len(comps) == 1 and len(comps[0]) == 256
    cov["tree-connected, all 256 sites"] = {
        "sites": 256,
        "N": str(Fr(n_q4**16, 4**15)),
        "ratio": "1/4^15",
        "basis": "two-edge rule; connectivity computed",
    }
    say("connected covering of all 256 sites (15 re-paired lines), by the two-edge rule: N = N_Q4^16 / 4^15 =", n_q4**16 // 4**15)
    out["coverings_L4"] = cov
    w_tiled = Fr(3, 16) ** 256 * n_q4**16
    out["weight_tiled_L4"] = float(w_tiled)
    out["weight_tree_L4"] = float(w_tiled / 4**15)
    say("L=4 weights: tiled (3/16)^256 N_Q4^16 ~ %.6e ; tree-connected ~ %.6e" % (out["weight_tiled_L4"], out["weight_tree_L4"]))

    if rings:
        hist = ring_survey()
        assert sum(hist.values()) == 4096 and min(hist) > 0 and len(hist) == 7
        assert Fr(min(hist), n_q4**4) == Fr(1000621, 256158936) and Fr(max(hist), n_q4**4) == Fr(1, 216)
        out["rings"] = {str(Fr(k, n_q4**4)): v for k, v in sorted(hist.items())}
        say("four-cube rings, N / N_Q4^4 -> multiplicity:", out["rings"])
    out["seconds"] = round(time.time() - t0, 1)
    say("done in", out["seconds"], "s")
    return out


def _unsigned(nbr):
    global PERMS
    saved = PERMS
    PERMS = [(p, 1) for p, _ in saved]
    try:
        return eps_network(nbr)
    finally:
        PERMS = saved


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--rings", action="store_true", help="also evaluate all 4,096 four-cube ring coverings (about four minutes)")
    ap.add_argument("--json", help="write the receipt to this path")
    args = ap.parse_args()
    out = run(rings=args.rings)
    if args.json:
        with open(args.json, "w") as fh:
            json.dump(out, fh, indent=2, sort_keys=True, default=str)


if __name__ == "__main__":
    main()
