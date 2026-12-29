"""Radius-three matching bounds and exact decision trees for toric faults (#799).

Run with uv run python scripts/research/toric_revealment.py. This is a
mathematical argument with finite integer checks, without Lean verification.

Model and results
-----------------
Use one binary sector on the d by d nearest-neighbor square torus, d >= 9,
perfect syndrome and unit weights. A correction C has the same odd vertices
as the faulty edge set E. Failure means E xor C has nonzero mod-two homology.
For any minimum-size correction, even counting a tie as failure if *some*
minimizer fails, the probability is at most

    U(d) = 4 d^2 s^(-(d-2)) R^floor(d/3) / (1-R).

Cap this at one. Below, p is the independent background edge probability.
The second law also has independent burst flags, independent of the background.
Each active flag adds its fixed footprint by union or by parity (pick one law).
Incidence counts how many footprints contain any given edge.

    p       extra faults                       t      s      R
    3/100   none                               19/4   7/6    124/125
    1/100   size <= 8, incidence <= 8,         3      5/4    183/200
            each flag probability <= 20^-8

At d=200 these give U < 7/10^7 and U < 4/10^16 respectively.
The same U bounds existence of a simple nontrivial cycle with at least half
its edges faulty. At 3% this latter event requires asymptotically at least
half the edge bits on average to decide exactly. Even exact testing of a
fixed decoder's actual failure requires a positive fraction, as shown below.
The input consists solely of raw fault bits. No syndrome is provided.

Why the patch works
-------------------
Decompose E xor C into edge-disjoint simple cycles by splitting Euler tours.
Homology adds, so failure gives a cycle with an odd winding component. On it,
each edge belongs to exactly one of E and C. Toggling the cycle preserves
syndrome, so minimality forces K = 2 * faults - length >= 0 on the cycle.
Compare Tomar, https://hexagonmath.org/pdf/2611.00371v2, section 3.2.
The independent toric 0.046 bound there (Theorem 2.3) is stronger in noise
rate. Its labelled-window exclusions are separate from this calculation.

Lift the cycle to the square lattice. Start just after a minimum of the
partial scores, including the empty prefix. Every prefix now has K >= 0,
also after wrapping since the total is nonnegative. Cut at successive first
hits of Manhattan distance three from the previous cut. After n full hits
the residual displacement has norm <= 2. For some signed coordinate the
full hits therefore advance in total by at least d-2, so n >= floor(d/3).
Their combined score is nonnegative. This rotation avoids a worst-case
penalty on the residual path. No assumption on the sign of each piece is needed.

Fix start, signed coordinate, n and the ordered exit displacements. A piece
uses a simple path inside the open diamond plus its designated endpoint.
These graphs embed locally for the stated d. For displacement z let A(z)
be the mean of the maximum t^K over those paths under background errors alone.
For a fixed sequence, take the maximum product of the background weights
over choices with pairwise disjoint *torus edges*, zero for no choices.
Its expectation is at most the product of A(z) by Goldstein and Rinott,
https://arxiv.org/pdf/1508.07267, Theorem 1.3. Each function depends only
on its path coordinates. The candidate graphs may overlap arbitrarily.

For the sequence let J be the union of all burst indices touching any of
its candidate graphs. Each graph has <= 18 edges. With incidence <= b,
|J| <= 18 b n. Each active flag can increase the combined score on disjoint
pieces by at most 2h for footprint size <= h, even across many pieces.
Multiply the background maximum by t^(2h times the active count in J).
This upper bounds the actual maximum pointwise. The extra factor is
independent of the background and has mean <= F^n, where

    F = (1 + q (t^(2h) - 1))^(18 b)

for flag probabilities <= q. This counts each elementary source once before
bounding the size of J. Multiplying expectations for the *resulting* edge
bits would be unjustified. Arbitrarily correlated flags are outside scope.
The bound discards cancellations. It makes no circuit or hardware claim.

Weight also by s to the signed advance. On a witness the product is at
least s^(d-2). Markov's inequality and summation over displacement lists
give s^(-(d-2)) R^n, where any R >= F sum_z A(z) s^z_x suffices by symmetry.
Sum the geometric series and union bound over four directions and d^2 starts.
At s=1, F=1 the replay recovers the exact ratio in issue #799 comment
8170329956. Using s>1 keeps information about winding at the same radius.

For a concrete union example use one flag of probability 20^-8 per starting
vertex and positive axis, covering eight consecutive edges in that direction.
Each edge lies in eight footprints. Even a single such footprint is entirely
faulty with probability >= 20^-8. Thus any dominating iid edge field needs
rate >= 1/20. This tests the value of retaining the elementary coordinates.
It does not compare decoder performance under the two laws.

Exact tree obstruction
----------------------
Query one bit at a time, adaptively, with independent random coins allowed.
For the iid half-fault event and a negative leaf, completing every unqueried edge
as faulty must still be negative. Each straight logical row and column must
therefore contain at least floor(d/2)+1 queried good edges. They partition
the edges. For iid bits the expected number of queried good edges equals
(1-p) times the expected number queried, since the decision to query
an edge for the first time is independent of its answer. Counting distinct
queries, the mean over edges of their query probabilities is at least

    (1-U(d)) (floor(d/2)+1) / (d (1-p)).

Use zero if this is negative. For a rectangular left-right crossing only
the horizontal rows are needed, giving the same bound on those edges
with d the row length and the actual negative probability in place of 1-U.
Horizontal edges form half the edges of a square grid. This is a
path-event test. Adding faults can repair an actual decoder failure.

For actual failure fix a syndrome-only minimum correction with deterministic
ties. Take any straight logical line L. Write P for the input law, P_L for
the law after flipping all background bits in L. This works for iid or
parity bursts, with raw background and flag queries. Flipping L preserves
the syndrome and changes the residual homology. Two such inputs cannot
both succeed. Thus P_L(success) <= P(failure) <= U. The same implication
holds if success requires every minimizer to succeed.

For any success leaf with <= k distinct background queries in L, its mass
under P_L is at least (p/(1-p))^k times its mass under P. Indeed a leaf fixes
just the queried bits and the path is deterministic given those answers
and the coins. Sum over those leaves, then average over coins. With Q_L the
number queried on L, this proves

    P(Q_L <= k) <= U(d) (1 + ((1-p)/p)^k).

This finite change-of-measure argument is related to Kaufmann, Cappe and
Garivier, https://arxiv.org/pdf/1407.4443, Lemmas 1 and 18. Here we use a likelihood
ratio on short transcripts directly. With k=floor(d/m), the bound vanishes
exponentially when s^m > (1-p)/p. Even a union over all 2d lines vanishes.
Thus with probability approaching one, more than 1/m of background bits
are read. The replay verifies m=23 for iid and m=21 for parity bursts.
A union burst could mask a logical flip, hence the parity restriction here.

These obstructions concern exact decisions. They do not exclude approximate
stopping rules with a separately controlled residual, or more general
inequalities that weight queries by influences.

Heralded erasure contrast
-------------------------
In a finite graph with integer levels 0 through d changing by at most one
per edge, consider an erased crossing from 0 to d. Each erased edge is
the OR of its incident independent Bernoulli(p) source flags, 0<p<1.
Work on these flags. The observed edge law need not be monotonic in the
conditional sense of Theorem 1.1 below. For edges X,Y,X OR Y with iid flags
X,Y, conditioning on the third being one, switching the second from zero
to one lowers the conditional probability of the first from one to p.
Choose a uniform level from 1 through d. Explore all erased components
meeting it, querying all flags touching each visited vertex and tracking
connectivity separately. A distant edge of a revealed footprint does not
become connected merely because it shares a flag. Every crossing meets
the level, so this decides the event.

For source j let H_j contain the endpoints of its footprint. Its revealment
is at most 1/d times the expected number of distinct levels met by the
union of erased components of H_j. Let M(p) be the maximum of these
expectations. This increasing quantity accounts for footprint size.
For example, if |H_j| <= B and each vertex touches <= D flags, then
M(p) <= B/(1-D(B-1)p) when the denominator is positive. For this upper
bound connect all endpoints of each active flag as a hyperedge. From B
seeds each processed vertex tests <= D fresh flags and each success adds
<= B-1 new vertices. Summing expectations gives the geometric bound.

Apply Duminil-Copin, Raoufi and Tassion, https://arxiv.org/pdf/1705.03104,
Theorem 1.1, on source flags and average over levels (compare Lemma 3.2).
For nonconstant crossing probability P(p), differentiating the product law
gives sum_j Cov(crossing, flag_j) = p(1-p) P'(p). Thus

    P(1-P) <= M(p) p(1-p) P'(p) / d.

Integrating from a to b, 0<a<b<1, bounds the odds at a by the odds at b
times [a(1-b)/(b(1-a))]^(d/M(b)). A uniform M(b) bound and subexponential
upper bound on the initial odds suffice. Raw sample estimates need uncertainty
control. Positive association alone supplies no such derivative identity.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil


@cache
def histogram(exit_vertex):
    """Count configurations by (total faults, best signed score) for one exit."""
    interior = {(x, y) for x in range(-2, 3) for y in range(-2, 3)
                if abs(x) + abs(y) < 3}
    if (len(exit_vertex) != 2 or any(type(x) is not int for x in exit_vertex)
            or sum(map(abs, exit_vertex)) != 3):
        raise ValueError("expected a radius-three lattice exit")
    vertices = sorted(interior | {exit_vertex})
    adjacency = {v: [] for v in vertices}
    edges = 0
    for u, v in combinations(vertices, 2):
        if abs(u[0] - v[0]) + abs(u[1] - v[1]) == 1:
            adjacency[u].append((v, 1 << edges))
            adjacency[v].append((u, 1 << edges))
            edges += 1

    # Reverse paths stop on first arrival at the centre.
    def paths(v, visited, mask):
        if v == (0, 0):
            yield mask, mask.bit_count()
            return
        for w, bit in adjacency[v]:
            if w not in visited:
                yield from paths(w, visited | {w}, mask | bit)

    candidates = tuple(paths(exit_vertex, {exit_vertex}, 0))
    counts = Counter()
    for faults in range(1 << edges):
        score = max(2 * (faults & mask).bit_count() - length
                    for mask, length in candidates)
        counts[faults.bit_count(), score] += 1
    return edges, len(candidates), tuple(counts.items())


def moment(exit_vertex, p, t):
    """Average the path maximum, retaining the common probability denominator."""
    p, t = Fraction(p), Fraction(t)
    if not 0 <= p <= 1 or t <= 1:
        raise ValueError("expected a probability and a score tilt above one")
    edges, _, counts = histogram(exit_vertex)
    weights = [p.numerator**i * (p.denominator - p.numerator)**(edges - i)
               for i in range(edges + 1)]
    total = sum(count * weights[i] * t**score for (i, score), count in counts)
    return total / p.denominator**edges


def tilted_sum(p, t, s):
    """Sum the twelve first-exit moments, tilted in one signed direction."""
    s = Fraction(s)
    if s < 1:
        raise ValueError("expected a displacement tilt of at least one")
    axis = moment((3, 0), p, t)
    off_axis = moment((2, 1), p, t)
    return axis * (2 + s**3 + s**-3) + 2 * off_axis * (s + s**-1 + s**2 + s**-2)


def distance_bound(d, s, upper):
    """Capped union bound for a certified stride and geometric factor."""
    s, upper = Fraction(s), Fraction(upper)
    if type(d) is not int or d < 9 or s < 1 or not 0 < upper < 1:
        raise ValueError("expected d >= 9, s >= 1 and 0 < R < 1")
    return min(Fraction(1), 4 * d**2 * s**(2 - d) * upper**(d // 3) / (1 - upper))


def certificates():
    """Return rational factors and conservative thousandth ceilings for U."""
    p = Fraction(3, 100)
    t = Fraction(19, 4)
    baseline = tilted_sum(p, t, Fraction(1))
    burst_factor = (1 + Fraction(3**16 - 1, 20**8))**(18 * 8)
    cases = (
        ("iid", p, t, Fraction(7, 6), 1, 23),
        ("bursts", Fraction(1, 100), Fraction(3), Fraction(5, 4), burst_factor, 21),
    )
    results = {}
    for name, rate, tilt, stride, cost, m in cases:
        value = cost * tilted_sum(rate, tilt, stride)
        ceiling = Fraction(ceil(1000 * value), 1000)
        if not (0 < value <= ceiling < 1 and stride**m > (1 - rate) / rate):
            raise ArithmeticError(f"certificate failed for {name}")
        results[name] = value, ceiling, m, stride
    return baseline, results


if __name__ == "__main__":
    original, bounds = certificates()
    print(f"3% sum at s=1 = {original}")
    for law, (_, upper, divisor, stride) in bounds.items():
        bound = distance_bound(200, stride, upper)
        print(f"{law}: R <= {upper}, m = {divisor}, U(200) <= {ceil(bound * 10**16)}/10^16")
