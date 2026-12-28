"""The reference coefficient c_V of a torus, compared modulo p with that of a small quotient.

Companion to the reference note docs/references/ADW_Cosmological_Covering_Reference.md
(section 7, item 15). Let L be contained in L0, both inside the even sublattice of Z^4, with
index a power of an odd prime p, and let the eight neighbours of a site be distinct modulo L.
The translations L0 / L act on the configurations of the torus Z^4 / L as a p-group, and c_V
is a sum of local weights. Modulo p only the invariant configurations count, and

    c_V(Z^4 / L)  =  c(L0)   modulo p,

where c(L0) is the same sum of weights on Z^4 / L0, taken link by link if links are parallel.
Two quotients with parallel links have a known coefficient: the 2^4 torus and the two-site
lattice. The first gives c_V != 0 on (Z / 2p^r)^4 unless p divides the numerator of c_16.

The script rebuilds both known values from the one-link weights that the argument uses,
factors their numerators, and checks the congruence for the all-linear total on the tori with
22 and 26 sites against the two-site lattice.

    uv run python scripts/research/adw_prime_congruence.py
"""

from __future__ import annotations

import argparse
import importlib.util
import sys
from fractions import Fraction
from pathlib import Path


def _load(path):
    if path.stem in sys.modules:
        return sys.modules[path.stem]
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[path.stem] = module
    spec.loader.exec_module(module)
    return module


HERE = Path(__file__).resolve().parent
replay = _load(HERE.parent / "replay_adw_cosmological_reference.py")
embedded = _load(HERE / "adw_embedded_components.py")

LINEAR_SITE = Fraction(3, 16)
DOUBLED_SITE = Fraction(3, 1024)


def quotient_value(sites, edges, linear_count, loop_sum):
    """c_V of a bipartite quotient in which each site has one neighbour per axis, reached by
    two parallel links; `edges` counts the pairs of parallel links.

    One of the two links is occupied at every edge, in the all-linear class and in each of the
    two classes in which one parity class of sites is doubled and the other is empty."""
    linear = (-1) ** (sites // 2) * LINEAR_SITE**sites * linear_count
    return 2**edges * (linear + 2 * DOUBLED_SITE ** (sites // 2) * loop_sum)


def sixteen_site_value():
    edges = [(v, v ^ 1 << a) for v in range(16) for a in range(4) if not v >> a & 1]
    cube_count = replay.eps_network(replay.q4_graph())
    return quotient_value(16, len(edges), cube_count, replay.two_factor_loop_sum(16, edges)[0])


# eps_abcd contracted with itself: the all-linear count of two sites joined by four edges.
TWO_SITE_COUNT = 24


def two_site_value():
    return quotient_value(2, 4, TWO_SITE_COUNT, replay.two_factor_loop_sum(2, [(0, 1)] * 4)[0])


def odd_prime_factors(n):
    n, out, p = abs(n), {}, 3
    if n == 0:
        raise ValueError("zero has no factorization")
    while n % 2 == 0:
        n //= 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def all_linear_residues(p):
    """All-linear totals modulo p, without the factor (3/16)^V: the tori Z^4 / L with 2p sites
    and distinct neighbours, and the two-site lattice."""
    totals = [embedded.all_linear_total(embedded.Torus(form), 14)["total"] % p for form in sorted(embedded.bipartite_tori(2 * p))]
    return totals, -(2**4) * TWO_SITE_COUNT % p


def main():
    argparse.ArgumentParser(description=__doc__.splitlines()[0]).parse_args()
    for name, value in (("two sites", two_site_value()), ("16 sites", sixteen_site_value())):
        print(f"{name}: c = {value}, odd prime factors of the numerator {odd_prime_factors(value.numerator)}")
    for p in (11, 13):
        totals, quotient = all_linear_residues(p)
        print(f"all-linear total modulo {p}: {totals} on the tori with {2 * p} sites, {quotient} on two sites")


if __name__ == "__main__":
    main()
