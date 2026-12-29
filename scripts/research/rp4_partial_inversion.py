"""Finite limits on extracting a logical T from a partial inversion (#397).

Run with uv run python scripts/research/rp4_partial_inversion.py.
The proofs below are mathematical arguments. The replay checks exact finite
examples and the field obstruction. There is no Lean verification here.

Question and scope
------------------
Kobayashi and Zhu (arXiv:2310.06917, V) propose a Pin+ response on RP^4
with phases exp(±i pi/8). The invariant datum up to global phase is the
ratio, a primitive eighth root. A candidate way to extract that response
uses the partial inversion of Shapourian, Shiozaki and Ryu (arXiv:1607.03896,
App. H) and Shiozaki, Shapourian and Ryu (arXiv:1609.05970, V A, Eqs.
5.4 and 5.27). The latter uses i on creation operators. Reversing this
convention exchanges the two answers. Their numerical phases and surface
limit do not require exact equality of finite overlaps.

We test the following *ansatz*. Prepare the same state in both sectors.
Apply inversion on a subsystem with one of two lifts differing by subsystem
fermion parity, then undo preparation. Read the amplitude for return.
There is no extra relative scalar between lifts. We do not assume this
constructs a gauged pump. The distinction matters already for the projected
RP^3 partial rotation in arXiv:2311.05674, Eqs. 57-59. The layered pump in
arXiv:2611.09538, Prop. 4.24, and the higher-form CCZ in arXiv:2405.11719
are different constructions.

1. A single parity insertion
----------------------------
Even allow arbitrary common unit vectors u,v on the same Hilbert space.
Absorb all common gates on either side into them. If the amplitudes are
a = <u|v> and b = <u|P|v> with P a Hermitian involution, then

    |a+b| + |a-b| <= 2.

Indeed (1±P)/2 are complementary projections. Apply Cauchy-Schwarz in
each part and to the two norms. If b/a is any primitive eighth root,
the equal return probabilities are at most 1/(1+sin(pi/4)) = 2-sqrt(2).
Thus an exact unitary T is impossible through this one insertion. The
same inequality excludes a limit with return tending to one and ratio
tending to T. Nothing here bounds circuits with several separated uses
of the sector sign or a different action on extra output degrees of freedom.

2. A sharp Gaussian bound
-------------------------
Take an even Gaussian state invariant as a density matrix under full
inversion and spinful time reversal. The subsystem is invariant under both
mode maps. On it let J be the vacuum-fixed lift c† -> i R c† of a real
orthogonal spatial involution R acting identically on both spins. Time
reversal acts on the annihilators by the real matrix i sigma_y on each spin
pair and conjugates scalars. Write N for the subsystem particle number.
J^2 = (-1)^N, so the opposite lift is J†. The amplitudes are Z = <J> and
conj(Z). Global symmetry gives invariance of subsystem correlators under
the restricted transformations, even though applying J alone to the state
need not preserve it.

With P± = (1±R)/2 define new annihilators d = P+ c + P- c† (column
notation). These obey the CAR by orthogonality. In a real eigenbasis of R
this just turns the negative modes into holes. J acts by -i on every d,
so anomalous d correlators vanish by symmetry. With r = rank(P-) counting
spin, J = (-i)^r i^N_d by checking occupations. In particular r is even.
For C_ab = <d_a† d_b>, Wick's rule gives each joint occupation moment as
the corresponding principal minor of C. Expand the product of 1+(i-1)n_a
over all d modes to get

    Z = (-i)^r det(1+(i-1)C).

This uses only finite Gaussian correlations (compare arXiv:quant-ph/0404180,
Eq. 17). The change to d preserves the time-reversal rule since P± are real
and spin independent. Thus C commutes with an antiunitary squaring to -1.
Each eigenvector is paired with an orthogonal one of the same eigenvalue,
and the orthogonal complement of the pair is invariant. Since 0 <= C <= 1,

    Z = (-i)^r product_j (1-lambda_j + i lambda_j)^2,

with one eigenvalue per pair. No factor vanishes. Write each unsquared
factor as rho_j exp(i theta_j), 0 <= theta_j <= pi/2. Its inverse modulus
is cos(theta_j)+sin(theta_j). The sum of absolute real and imaginary
parts is submultiplicative by the triangle inequality. Applying it to the
product of the unit phases gives, with theta = sum_j theta_j,

    |Z|^2 <= (|cos(theta)|+|sin(theta)|)^(-4).

If conj(Z)/Z is a primitive eighth root, 4 theta is an odd multiple of
pi/4 modulo 2 pi. Hence |sin(2 theta)| >= sin(pi/8), giving

    |Z|^2 <= 1/(1+sin(pi/8))^2 < 524/1000.

The bound is attained in this symmetry class. Take spin pairs a,b of
opposite spatial eigenvalue (+,-), invert only a, and prepare the product
over spins of (sqrt(1-lambda) + sqrt(lambda) a†_s b†_s) on the vacuum.
Each factor is a two-mode pairing rotation. The pair creation operators
are interchanged by time reversal, commute with one another and are fixed
by full inversion. The two occupations in a are independent Bernoulli
variables. Choose lambda/(1-lambda) = tan(pi/16). Then theta = pi/16,
Z has phase pi/8 and the inequality is equality. This is a sharpness
example only. It supplies neither topology nor a protected logical gate.

3. Even the projected ratio can be impossible
----------------------------------------------
Suppose the entries of C lie in a conjugation-stable field K containing i.
The polynomial det(1+xC) is a square over the complex numbers by pairing.
Its square root with constant term one lies in K[x] since matching degree
j determines twice coefficient j from the lower coefficients. Thus Z is
a square in K (the sign is itself a square). An odd eighth-root ratio
would make conj(Z)/Z the square of an element of K of order 16.

Apply this to the cubic BdG model of Eq. 5.27 with rational t, Delta, mu,
a gapped periodic L by L by L lattice, spin-independent spatial inversion
preserving the chosen region, and the quasiparticle vacuum. Specifically

    h(k) = xi tau_z + Delta tau_x sum_j sigma_j sin(k_j)
    xi = -t sum_j cos(k_j) - mu
    E(k)^2 = xi^2 + Delta^2 sum_j sin(k_j)^2.

In the time-reversed hole convention, conjugation by tau_z implements
inversion of momentum. Spinful time reversal also sends h(k) to h(-k)
since it negates all three spin matrices. For inversion x -> r0 - x, an
integral r0 contributes only Fourier phases. The gapped ground-state
projector (1-h/E)/2 therefore gives the symmetries used above. Its entries
and all real-space normal and anomalous two-point functions lie in

    K = F(E(k) for all k),   F = Q(zeta_lcm(L,4)).

Indeed the Pauli matrices, Fourier phases, sines and cosines are over F,
the Fourier normalization in a covariance is 1/L^3 and the d change uses
rational projectors for a spatial permutation. K is stable under conjugation.
Each E(k)^2 lies in F. Every F-automorphism of K only changes signs of
square roots, so its square is the identity. If 8 does not divide L, the
base conductor has exactly two factors of 2. By the Chinese remainder
theorem the action zeta_16 -> zeta_16^5 fixes F on the compositum (use
exponent 1 on the odd part). It has order four. Were zeta_16 in K, this
automorphism would extend to K since K/F is finite Galois, impossible.

Thus for every such L, including periodic L=12, even the exact projected
T ratio is excluded for this model. The numerical example in Fig. 11 has
size 12^3 and subsystem 6^3. Our boundary conditions and rational inputs
are explicit hypotheses, not inferred simulation settings. For 8 dividing
L this field test is inconclusive. The probability bound still applies.
For the replay t = Delta = 1 and mu = -2. With c_j = cos(k_j), E^2 is
7 - 4 sum c_j + 2 sum_{a<b} c_a c_b. This is affine in each variable
separately, so the minimum on the cube is attained at a corner and is 1.
This example is gapped for every L. Other boundaries, interacting pumps,
arbitrary Pin+ models and asymptotic phase quantization are outside the
arithmetic obstruction.
"""

from itertools import product
from math import gcd, lcm

from sympy import I, Rational, conjugate, expand, sqrt
from sympy.ntheory.modular import solve_congruence


def field_witness(length):
    """Return (conductor, automorphism exponent) or None if inconclusive."""
    if type(length) is not int or length < 1:
        raise ValueError("expected a positive integer lattice length")
    base = lcm(length, 4)
    solution = solve_congruence((1, base), (5, 16))
    if solution is None:
        return None
    exponent, conductor = map(int, solution)
    if not (conductor == lcm(16, base) and gcd(exponent, conductor) == 1
            and exponent % base == 1 and exponent % 16 == 5
            and pow(exponent, 4, conductor) == 1 and pow(exponent, 2, conductor) != 1):
        raise ArithmeticError("invalid cyclotomic witness")
    return conductor, exponent


def energy_squared(cosines):
    """Squared energy at t = Delta = 1, mu = -2."""
    return (2 - sum(cosines))**2 + sum(1 - c*c for c in cosines)


def one_site_occupation():
    """Exact per-spin density of the periodic 3^3 vacuum at the inversion centre.

    The particle diagonal of the negative-energy projector is (1-xi/E)/2
    at each k. Inversion kills onsite pairing and time reversal makes the
    two spin occupations equal. This one-site example tests the algebra only.
    """
    cosines = (1, Rational(-1, 2), Rational(-1, 2))
    return sum(1 - (2 - sum(c)) / sqrt(energy_squared(c))
               for c in product(cosines, repeat=3)) / 54


def paired_overlap(occupation):
    """Amplitude of i to the particle number for one pair of equally occupied modes."""
    return expand((1 - occupation + I * occupation)**2)


def exact_controls():
    """Check the cubic gap, finite projected phase and saturating paired example."""
    gap_squared = min(energy_squared(c) for c in product((-1, 1), repeat=3))
    if gap_squared != 1:
        raise ArithmeticError("unexpected gap")
    p = one_site_occupation()
    # A primitive ratio would give z^4 + conj(z)^4 = 0, hence zero
    # trace. The two square classes 22 and 58 are independent, so
    # the two signs can be chosen separately. Test the rational trace.
    def occupation(a, b):
        return Rational(25, 54) - 4*a*sqrt(22)/99 - 14*b*sqrt(58)/783

    if expand(p - occupation(1, 1)) != 0:
        raise ArithmeticError("unexpected cubic occupation")
    trace = 0
    for a, b in product((-1, 1), repeat=2):
        z = paired_overlap(occupation(a, b))
        trace += expand(z**4 + conjugate(z)**4)
    if not isinstance(trace, Rational) or trace == 0:
        raise ArithmeticError("missing nonzero rational trace")

    # Half-angle identity for tan(pi/16), using sin and cos of pi/8.
    cosine = sqrt(2 + sqrt(2)) / 2
    sine = (sqrt(2) - 1) * cosine  # tan(pi/8) = sqrt(2) - 1
    tangent = sine / (1 + cosine)
    optimum = tangent / (1 + tangent)
    # Work with the unnormalized amplitude to avoid nested denominators.
    numerator = (1 + cosine + I * sine)**2
    denominator = (1 + cosine + sine)**2
    ratio = (1 - I) / sqrt(2)
    if expand(conjugate(numerator) - ratio * numerator) != 0:
        raise ArithmeticError("wrong relative phase")
    residual = numerator * conjugate(numerator) * (1 + sine)**2 - denominator**2
    # Positive roots and rational comparisons avoid numerical sign tests.
    upper, lower = Rational(99, 70), Rational(382, 1000)
    if not (upper**2 > 2 and lower**2 < (2 - upper)/4
            and 1 / (1 + lower)**2 < Rational(524, 1000)):
        raise ArithmeticError("invalid radical enclosure")
    if expand(residual) != 0 or expand(4*sine**2 - (2 - sqrt(2))) != 0:
        raise ArithmeticError("wrong return probability")
    return p, optimum


if __name__ == "__main__":
    density, _ = exact_controls()
    print("Cubic example, squared gap >= 1")
    print(f"L=3 one-site occupation = {density}, projected ratio is not primitive eighth")
    for size in (3, 8, 12, 16):
        result = field_witness(size)
        if result is None:
            print(f"L={size} field test inconclusive")
        else:
            modulus, power = result
            print(f"L={size} excluded by order-four exponent {power} mod {modulus}")
    print("Sharp paired return probability 1/(1+sin(pi/8))^2 < 524/1000")
