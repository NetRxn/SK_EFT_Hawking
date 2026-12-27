"""Check the sector phases of the quarter-turn p+ip pump of arXiv:2611.09538 in exact arithmetic.

Usage: uv run python scripts/research/quarter_turn_pump_certificate.py [--L 4] [--J 2] [--json]

Hsin (arXiv:2611.09538, Proposition 4.24) pumps a p+ip layer through the quarter-turn space
`T²_L ⋊_{C4} S¹` and reports the logical gate `V = T_τ^{∓1} · CZ_{τz} · Z_τ^ε` from a
double-precision computation (check T21), leaving the global phase and the Clifford factors
outside the proposition. This script recomputes the four sector phases
`θ(s) = ⟨Ω_s| e^{-iH₂} e^{-iH₁} |Ω_s⟩` of Proposition 4.22(c) without floating point, given
the Onishi formula and the model as transcribed below: every number is an element of a
cyclotomic field `ℚ(ζ_m)` or of its extension by one band energy `E`, held as exact rationals.

Model (Lemma B.15). Fibre momenta `k`, Bloch Hamiltonian `h(k) = [[ξ, Δ], [Δ̄, −ξ]]` with
`ξ = −2(cos kx + cos ky) − μ`, `Δ = sin kx + i sin ky`, occupied projector `P = (1 − h/E)/2`,
`x = P₂₂`. On a pair of layers the nucleation unitary is `W Q = e^{iK}` with spectrum
`x ± i√(1−x²)`, so `K` has spectrum `±ϑ`, `cos ϑ = x`. Step 1 applies `K` on the layer pairs
`(2j, 2j+1)`, step 2 on the pairs `(2j, 2j−1)` with the antiperiodic sign on the pair that wraps
the circle; `H₁ = −½ Ψ†K₁Ψ`, `H₂ = ½ Ψ†K₂Ψ`. The deck generator is the quarter turn of the
fibre, acting on the Nambu spinor by `diag(η, η̄)` on the first layer of a pair and by its
conjugate on the second (`η = e^{iπ/4}`), composed with the translation by `J` layers. A sector
is a fibre spin structure (doubly periodic or doubly antiperiodic) and a character `±1` of the
deck group; its single-particle space is the eigenspace of the deck generator.

The Fock space of a sector factorizes over the C4-orbits of fibre momenta, and `x` is constant
on an orbit. Each orbit is settled by one of three exact arguments.

* `x = 1` (`Δ = 0`, `ξ > 0`): `W Q = 1` is checked, so `K = 0` and the orbit contributes `1`.
* `x = 0` (`Δ = 0`, `ξ < 0`): `K = −i(π/2) W Q`, so `H_i = (π/2) H̃_i` with `H̃_i` a quadratic
  operator with entries in `ℚ(ζ_m)`. On a state annihilated by `∏_{m ∈ S} (H̃ − m)`, with `S`
  the integers of absolute value at most half the number of modes, `e^{-i(π/2)H̃}` equals the
  Lagrange polynomial through `m ↦ (−i)^m`. The annihilation is checked exactly on the states
  used, the two steps are applied to the vacuum in the Fock space of the orbit, and the result
  is checked to be an exact multiple of the vacuum. That multiple is the contribution.
* `0 < x < 1`: Lemma (Onishi formula with a continuity argument). For `H = ½ Ψ†kΨ` in symmetric
  Nambu form, `⟨0|e^{-itH}|0⟩² = det A(t)` with `A(t)` the hole–hole block of `e^{-itk}`. If the
  spectrum of `k` lies in `[−ϑ, ϑ]` with `ϑ < π/2`, the Hermitian part of `A(t)` is at least
  `cos(tϑ) > 0` for `0 ≤ t ≤ 1`, every eigenvalue of `A(t)` has positive real part, and the
  product of the principal square roots of the eigenvalues is a continuous square root of
  `det A(t)` equal to `1` at `t = 0`; so it is `⟨0|e^{-itH}|0⟩`. Here the hole–hole blocks `B₁`,
  `B₂` of the two step unitaries are checked to satisfy `(B − x)² = −x(1−x)` and
  `tr(B − x) = 0`, and the step unitaries themselves to satisfy `(A − x)² = x² − 1` and the
  Nambu symmetry, so each block has eigenvalues `x ± i√(x(1−x))` in equal numbers and both
  `⟨0|e^{-iH₁}|0⟩` and `⟨0|e^{iH₂}|0⟩` equal the same positive number. The
  single-particle unitary `A₂†A₁` of the whole pump is checked to have no entry between a
  particle and a hole component, so the pump maps annihilators to annihilators and returns the
  vacuum up to a phase: `e^{-iH₁}|0⟩ = θ e^{iH₂}|0⟩`. Hence the orbit contributes `θ = 1`. The
  Onishi formula is taken from the literature and is not proved here; the floating-point
  Fock-space computation in `tests/test_quarter_turn_pump_certificate.py` checks the conclusion
  without using any of the three arguments (it shares the transcription of the model).

Also checked exactly for every orbit, on the cover with `4J` layers: the deck generator has order
four, both step unitaries are unitary and commute with it.

Closed form for the family (`closed_form_exponent`). For even `L`, even `J` and `μ` outside
`{−4, 0, 4}`, the antiperiodic sectors have `θ = 1` and the periodic sector with deck character
`ε = ±1` has

    θ = ((−1)^{J/2−1} ε ζ₈)^{n_Γ + n_M} · (−i)^{n_X} · (−1)^{c (n_X + n_M)},

where `n_Γ`, `n_X`, `n_M` are 1 when `ξ < 0` at `(0,0)`, at the pair `(0,π), (π,0)` and at
`(π,π)` (that is, `μ > −4`, `μ > 0`, `μ > 4`), and `c = 1` for the rotation about a plaquette
centre. The argument covers every such `L`, `J`, `μ`, given the Onishi formula and the model as
transcribed (the matrix `W`, the deck generator, the vacuum reference state). Status of its
parts: lemma A is checked symbolically for all sizes by the test suite; lemmas B, D and E are
hand arguments; the code checks B on each cover it builds and D against the exact computation
at the sizes the tests pin. The lemmas:

* A (one pair of layers). As identities in `ξ`, `Δ`, `E` with `E² = ξ² + |Δ|²` and `Δ ≠ 0`
  (the only case lemma C uses):
  `W Q` is unitary with `(W Q − x)² = x² − 1`; its hole–hole block minus `x` is off-diagonal
  between the two layers with square `−x(1−x)`; `σ · conj(W Q(Δ)) · σ = W Q(−Δ)` for the swap
  `σ` of particle and hole components (Nambu symmetry); `W Q(iΔ) = Φ W Q(Δ) Φ†` with
  `Φ = diag(η, η̄, η̄, η)` (covariance under the quarter turn, since `Δ(Rk) = iΔ(k)`); and with
  `S = diag(1, 1, z, z)` the product `(S W Q S†)† W Q` has no particle–hole entry. The last
  identity, with `z` a free symbol, gives entry by entry that `U₂†U₁` has no particle–hole entry
  on the cover: an entry between two layers passes through one middle layer, and the
  coefficients of `z⁰` and `z^{∓1}` are the two kinds of products. The test suite checks all of
  these with `sympy`.
* B (cover and deck generator). `U₁` is the block sum of `W Q` over the pairs `(2j, 2j+1)` and
  `U₂` the block sum over `(2j, 2j−1)` conjugated by a sign on one layer. The deck generator
  `G` commutes with both by the covariance in A (`J` even keeps both pairings, its antiperiodic
  sign moves the wrap sign consistently, the plaquette phase is a scalar per momentum), with
  the Nambu conjugation (its phases are conjugate on particle and hole, `ε` is real) and with
  the layer parity `Λ`; it preserves the particle–hole index. So the identities of A restrict
  to each eigenspace of `G`, and `tr(B − x) = 0` there because `Λ` anticommutes with `B − x`.
* C (momenta with `Δ ≠ 0`). Then `0 < x < 1`, and A, B and the lemma above (Onishi formula with
  the continuity argument) give the factor 1.
* D (momenta with `Δ = 0`; these are `(0,0)`, `(π,π)`, `(0,π)`, `(π,0)`). For `ξ > 0`, `W Q = 1`.
  For `ξ < 0`, `Ψ†(W Q)Ψ = 2(a†b† − b a)` on a pair with modes `a`, `b`, so step 1 is
  `exp((π/2)(a†b† − b a))` on each pair `(2j, 2j+1)` and sends `|0⟩` to `a†b†|0⟩`, and step 2 is
  `exp(−(π/2)(a†b† − b a))` on each pair `(2j, 2j−1)` and sends `a†b†|0⟩` to `|0⟩`. In the
  eigenspace `G = ε` the pair that wraps the circle couples layer `0` at momentum `k` to layer
  `J−1` at `Rk` with `b` replaced by `s b`, `s = g ε η`, where `g = e^{i(Rk)_x}` for the
  plaquette centre and `1` for the site centre. At a momentum fixed by the quarter turn,
  `a†_0 ⋯ a†_{J−1} = (−1)^{J/2−1} a†_0 a†_{J−1} ∏_j a†_{2j} a†_{2j−1}`, so the factor is
  `(−1)^{J/2−1} ε ζ₈ g` with `g = 1` at `(0,0)` and `(−1)^c` at `(π,π)`. For the exchanged pair
  the two signs `(−1)^{J/2−1}` cancel, re-pairing the two wrap pairs crosswise gives `−1`, and
  the factor is `−s s′ = −(εη)² (−1)^c = −i (−1)^c`.
* E (antiperiodic sectors). `Δ = 0` needs `π(2n+1)/L ∈ πℤ`, impossible for even `L`.

Odd `L` and odd `J` are excluded for a reason: for odd `L` the point `(π,π)` moves to the
antiperiodic sector, and for odd `J` the deck generator exchanges the two layers of a pair. The
exact computation agrees with the formula in every case run, including `L = 2, 4, 6, 8` and
`J = 2, 4, 6, 8`; the tests pin `L = 2, 4, 6, 8` and `J = 2, 4, 6, 8`. For `|μ| > 4` the formula gives `θ = 1` in every
sector, as it must for a trivial band.

Scope. This gives the phases `θ(s)` of the free-fermion pump for the `L`, `J`, `μ` and rotation
centres it is run with; they depend on `J`. Transcribed from the paper and not derived here: the
matrix `W`, the phases of the deck generator, and the Fock vacuum as the reference state `Ω_s`
of every sector. Taken from the literature: the Onishi formula, used on the orbits with
`0 < x < 1`. Taken from the paper: that the gauged pump acts on the code space by
`|s⟩ ↦ θ(s)|s⟩` (Proposition 4.22). The qubit code is not built here.
"""

import argparse
import itertools
import json
from fractions import Fraction
from math import lcm

# --------------------------------------------------------------------------------------------
# Exact arithmetic: the cyclotomic field Q(zeta_m) and its extension by E with E^2 = e.
# --------------------------------------------------------------------------------------------


def _poly_divmod_monic(num, den):
    """Quotient and remainder of integer polynomials (low degree first), `den` monic."""
    num = list(num)
    quotient = [0] * max(len(num) - len(den) + 1, 0)
    for shift in range(len(num) - len(den), -1, -1):
        coeff = num[shift + len(den) - 1]
        quotient[shift] = coeff
        for i, d in enumerate(den):
            num[shift + i] -= coeff * d
    return quotient, num[: len(den) - 1]


def cyclotomic_polynomial(m):
    """Coefficients of the m-th cyclotomic polynomial, low degree first."""
    poly = [-1] + [0] * (m - 1) + [1]
    for d in range(1, m):
        if m % d == 0:
            poly, remainder = _poly_divmod_monic(poly, cyclotomic_polynomial(d))
            assert not any(remainder)
    return poly


class CyclotomicField:
    """`Q(zeta_m)`; elements are tuples of `Fraction` on the basis `1, zeta, ..., zeta^(phi-1)`."""

    def __init__(self, m):
        self.m = m
        phi_poly = cyclotomic_polynomial(m)
        self.degree = len(phi_poly) - 1
        # zeta^j reduced to the basis, for every exponent a product can produce.
        self._power = []
        for j in range(2 * self.degree):
            vec = [0] * (j + 1)
            vec[j] = 1
            _, rem = _poly_divmod_monic(vec, phi_poly)
            rem = rem + [0] * (self.degree - len(rem))
            self._power.append(tuple(Fraction(c) for c in rem[: self.degree]))
        self.zero = tuple(Fraction(0) for _ in range(self.degree))
        self.one = self.rational(1)

    def rational(self, q):
        return (Fraction(q),) + self.zero[1:]

    def zeta(self, j):
        """`zeta_m^j` for any integer `j`."""
        j %= self.m
        out = self.one
        base = self._power[1] if self.degree > 1 else self._reduce([Fraction(0), Fraction(1)])
        for _ in range(j):
            out = self.mul(out, base)
        return out

    def _reduce(self, coeffs):
        out = [Fraction(0)] * self.degree
        for j, c in enumerate(coeffs):
            if c:
                for i, p in enumerate(self._power[j]):
                    if p:
                        out[i] += c * p
        return tuple(out)

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def neg(self, a):
        return tuple(-x for x in a)

    def scale(self, q, a):
        return tuple(q * x for x in a)

    def mul(self, a, b):
        coeffs = [Fraction(0)] * (2 * self.degree - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        coeffs[i + j] += x * y
        return self._reduce(coeffs)

    def conj(self, a):
        """Complex conjugation, `zeta -> zeta^-1`."""
        out = self.zero
        for j, c in enumerate(a):
            if c:
                out = self.add(out, self.scale(c, self.zeta(-j)))
        return out

    def inverse(self, a):
        """Inverse by solving `a * y = 1` over the rationals."""
        n = self.degree
        columns = []
        for j in range(n):
            columns.append(self.mul(a, self._power[j]))
        rows = [[columns[j][i] for j in range(n)] + [Fraction(1 if i == 0 else 0)]
                for i in range(n)]
        for col in range(n):
            pivot = next(r for r in range(col, n) if rows[r][col] != 0)
            rows[col], rows[pivot] = rows[pivot], rows[col]
            inv = 1 / rows[col][col]
            rows[col] = [v * inv for v in rows[col]]
            for r in range(n):
                if r != col and rows[r][col] != 0:
                    factor = rows[r][col]
                    rows[r] = [v - factor * w for v, w in zip(rows[r], rows[col])]
        return tuple(rows[i][n] for i in range(n))

    def is_rational(self, a):
        return not any(a[1:])

    def root_of_unity_exponent(self, a):
        """`j` with `a = zeta_m^j`, or `None`."""
        for j in range(self.m):
            if a == self.zeta(j):
                return j
        return None


class Extension:
    """`K[E]/(E^2 - e)` over a cyclotomic field `K`, with `E` real; elements are pairs `(a, b)`
    meaning `a + b E`. With `e = None` the extension is trivial and `b` is always zero."""

    def __init__(self, field, e=None):
        self.K = field
        self.e = e
        self.zero = (field.zero, field.zero)
        self.one = (field.one, field.zero)

    def lift(self, a):
        return (a, self.K.zero)

    def add(self, u, v):
        return (self.K.add(u[0], v[0]), self.K.add(u[1], v[1]))

    def neg(self, u):
        return (self.K.neg(u[0]), self.K.neg(u[1]))

    def sub(self, u, v):
        return self.add(u, self.neg(v))

    def mul(self, u, v):
        K = self.K
        a = K.mul(u[0], v[0])
        if self.e is None:
            return (a, K.zero)
        if any(u[1]) or any(v[1]):
            a = K.add(a, K.mul(self.e, K.mul(u[1], v[1])))
            b = K.add(K.mul(u[0], v[1]), K.mul(u[1], v[0]))
            return (a, b)
        return (a, K.zero)

    def conj(self, u):
        return (self.K.conj(u[0]), self.K.conj(u[1]))

    def is_zero(self, u):
        return not any(u[0]) and not any(u[1])


# Sparse matrices over an Extension: dict {(row, col): element}, zero entries absent.


def mat_mul(R, A, B):
    by_row = {}
    for (j, k), v in B.items():
        by_row.setdefault(j, []).append((k, v))
    out = {}
    for (i, j), u in A.items():
        for k, v in by_row.get(j, ()):
            w = R.mul(u, v)
            key = (i, k)
            out[key] = R.add(out[key], w) if key in out else w
    return {key: v for key, v in out.items() if not R.is_zero(v)}


def mat_add(R, A, B, sign=1):
    out = dict(A)
    for key, v in B.items():
        w = v if sign == 1 else R.neg(v)
        out[key] = R.add(out[key], w) if key in out else w
    return {key: v for key, v in out.items() if not R.is_zero(v)}


def mat_dagger(R, A):
    return {(j, i): R.conj(v) for (i, j), v in A.items()}


def mat_identity(R, n, scalar=None):
    return {(i, i): (R.one if scalar is None else scalar) for i in range(n)}


def mat_equal(R, A, B):
    return not mat_add(R, A, B, sign=-1)


# --------------------------------------------------------------------------------------------
# The pump on one C4-orbit of fibre momenta.
# --------------------------------------------------------------------------------------------


def momentum_orbits(L, half):
    """C4-orbits of fibre momenta `k = 2π(n + half/2)/L`, as lists of integer pairs `n`."""
    seen, orbits = set(), []
    for start in itertools.product(range(L), repeat=2):
        if start in seen:
            continue
        orbit, n = [], start
        while n not in orbit:
            orbit.append(n)
            n = rotate(n, L, half)
        seen.update(orbit)
        orbits.append(orbit)
    return orbits


def rotate(n, L, half):
    """The quarter turn `(kx, ky) -> (−ky, kx)` on momentum labels."""
    return ((-n[1] - half) % L, n[0])


def negate(n, L, half):
    return ((-n[0] - half) % L, (-n[1] - half) % L)


class OrbitPump:
    """Exact step unitaries of the pump restricted to one sector and one momentum orbit."""

    def __init__(self, L, J, mu, half, eps, centre, orbit):
        self.L, self.J, self.mu, self.half, self.eps, self.centre = L, J, mu, half, eps, centre
        self.orbit = orbit
        assert L % 2 == 0 and J % 2 == 0, "L and J must be even"
        self.N = 4 * J
        m = lcm(8, 2 * L)
        self.K = K = CyclotomicField(m)
        self.step = m // (2 * L)
        self.i = K.zeta(m // 4)
        self.eta = K.zeta(m // 8)
        self._classify()
        self._build_cover()
        self._build_quotient()

    # -- momenta and the Bloch Hamiltonian ---------------------------------------------------

    def phase(self, n, axis):
        """`e^{i k_axis}` for the momentum labelled `n`."""
        return self.K.zeta((2 * n[axis] + self.half) * self.step)

    def cos_sin(self, n, axis):
        K = self.K
        z = self.phase(n, axis)
        zbar = K.conj(z)
        cos = K.scale(Fraction(1, 2), K.add(z, zbar))
        sin = K.mul(K.scale(Fraction(1, 2), K.add(z, K.neg(zbar))), K.neg(self.i))
        return cos, sin

    def bloch(self, n):
        K = self.K
        cx, sx = self.cos_sin(n, 0)
        cy, sy = self.cos_sin(n, 1)
        xi = K.add(K.scale(-2, K.add(cx, cy)), K.rational(-self.mu))
        delta = K.add(sx, K.mul(self.i, sy))
        return xi, delta

    def _classify(self):
        K = self.K
        xi, delta = self.bloch(self.orbit[0])
        e = K.add(K.mul(xi, xi), K.mul(delta, K.conj(delta)))
        for n in self.orbit[1:]:
            xi_n, delta_n = self.bloch(n)
            assert xi_n == xi, "ξ is not constant on the orbit"
            assert K.add(K.mul(xi_n, xi_n), K.mul(delta_n, K.conj(delta_n))) == e
        if not any(delta):
            assert K.is_rational(xi) and xi[0] != 0, "gapless or irrational ξ at Δ = 0"
            self.kind = "x=1" if xi[0] > 0 else "x=0"
            self.R = Extension(K)
            self.x = self.R.one if xi[0] > 0 else self.R.zero
        else:
            self.kind = "generic"
            self.R = Extension(K, e)
            self.inv_e = K.inverse(e)
            # x = (1 + ξ/E)/2 = 1/2 + (ξ / 2e) E
            self.x = (K.rational(Fraction(1, 2)), K.scale(Fraction(1, 2), K.mul(xi, self.inv_e)))

    def projector(self, n):
        """The occupied projector `P = (1 − h/E)/2` as a 2×2 nested list over the extension."""
        K, R = self.K, self.R
        xi, delta = self.bloch(n)
        if self.kind == "x=1":
            return [[R.zero, R.zero], [R.zero, R.one]]
        if self.kind == "x=0":
            return [[R.one, R.zero], [R.zero, R.zero]]
        half = Fraction(1, 2)

        def over_E(a):  # a / (2E) = (a / 2e) E
            return (K.zero, K.scale(half, K.mul(a, self.inv_e)))

        p11 = R.sub((K.rational(half), K.zero), over_E(xi))
        p22 = R.add((K.rational(half), K.zero), over_E(xi))
        p12 = R.neg(over_E(delta))
        p21 = R.neg(over_E(K.conj(delta)))
        return [[p11, p12], [p21, p22]]

    def nucleation(self, n):
        """`W Q` of Lemma B.15 in the Nambu basis `((1,p), (1,h), (2,p), (2,h))`."""
        R = self.R
        (p11, p12), (p21, p22) = self.projector(n)
        neg = R.neg
        W = [[neg(p22), neg(p12), neg(p12), p11],
             [p21, neg(p22), p11, p21],
             [neg(p21), p11, p22, p21],
             [p11, p12, neg(p12), p22]]
        return [[neg(W[r][c]) if c < 2 else W[r][c] for c in range(4)] for r in range(4)]

    # -- the cover: 4J layers --------------------------------------------------------------

    def cover_index(self, layer, n, a):
        return (layer * len(self.orbit) + self.orbit.index(n)) * 2 + a

    def _build_cover(self):
        R, K, N = self.R, self.K, self.N
        self.cover_dim = N * len(self.orbit) * 2
        U1, U2, G = {}, {}, {}
        for n in self.orbit:
            WQ = self.nucleation(n)
            for j in range(N // 2):
                first = [self.cover_index(2 * j, n, 0), self.cover_index(2 * j, n, 1)]
                for second_layer, target, wrap in (
                        (2 * j + 1, U1, False), ((2 * j - 1) % N, U2, j == 0)):
                    idx = first + [self.cover_index(second_layer, n, 0),
                                   self.cover_index(second_layer, n, 1)]
                    for r in range(4):
                        for c in range(4):
                            v = WQ[r][c]
                            if wrap and (r < 2) != (c < 2):
                                v = R.neg(v)
                            if not R.is_zero(v):
                                target[(idx[r], idx[c])] = v
            rotated = rotate(n, self.L, self.half)
            for layer in range(N):
                for a in range(2):
                    # diag(η, η̄) on the first layer of a pair, the conjugate on the second
                    ph = self.eta if (a == 0) == (layer % 2 == 0) else K.conj(self.eta)
                    if layer + self.J >= N:
                        ph = K.neg(ph)  # antiperiodic along the circle
                    if self.centre == "plaquette":
                        # r -> R r + (1, 0): c_k -> e^{i (Rk)_x} c_{Rk}, same on the hole part
                        ph = K.mul(ph, self.phase(rotated, 0))
                    G[(self.cover_index((layer + self.J) % N, rotated, a),
                       self.cover_index(layer, n, a))] = R.lift(ph)
        self.U1, self.U2, self.G = U1, U2, G
        identity = mat_identity(R, self.cover_dim)
        G2 = mat_mul(R, G, G)
        assert mat_equal(R, mat_mul(R, G2, G2), identity), "deck generator is not of order four"
        for U in (U1, U2):
            assert mat_equal(R, mat_mul(R, mat_dagger(R, U), U), identity), "step is not unitary"
            assert mat_equal(R, mat_mul(R, G, U), mat_mul(R, U, G)), "step does not commute"
        self.G_powers = [identity, G, G2, mat_mul(R, G2, G)]

    # -- the quotient: J layers, in the eigenspace of the deck generator ----------------------

    def _build_quotient(self):
        R = self.R
        self.dim = self.J * len(self.orbit) * 2
        averaged = {}
        for r, Gr in enumerate(self.G_powers):
            averaged = mat_add(R, averaged, Gr, sign=self.eps ** r)
        self.steps = []
        for U in (self.U1, self.U2):
            full = mat_mul(R, U, averaged)
            self.steps.append({key: v for key, v in full.items()
                               if key[0] < self.dim and key[1] < self.dim})

    def particle_hole(self, index):
        """The index of the conjugate Nambu component: `(layer, k, a) -> (layer, −k, 1 − a)`."""
        layer, rest = divmod(index // 2, len(self.orbit))
        partner = self.orbit.index(negate(self.orbit[rest], self.L, self.half))
        return (layer * len(self.orbit) + partner) * 2 + (1 - index % 2)

    def hole_block(self, A):
        return {(i // 2, j // 2): v for (i, j), v in A.items() if i % 2 == 1 and j % 2 == 1}

    # -- the three exact arguments -------------------------------------------------------------

    def contribution(self):
        """The orbit's factor of `θ(s)` as an element of `Q(ζ_m)`, with the argument used."""
        R, K = self.R, self.K
        if self.kind == "x=1":
            identity = mat_identity(R, self.dim)
            assert all(mat_equal(R, A, identity) for A in self.steps), "W Q is not 1 at x = 1"
            return K.one
        if self.kind == "generic":
            n = self.dim // 2
            x_one_minus_x = R.mul(self.x, R.sub(R.one, self.x))
            for A in self.steps:
                # Spectrum of the step unitary is x ± i√(1−x²), so its generator has spectrum
                # ±ϑ with cos ϑ = x, and the generator has the Nambu symmetry the lemma needs.
                shifted = mat_add(R, A, mat_identity(R, self.dim, self.x), sign=-1)
                x_squared_minus_one = R.sub(R.mul(self.x, self.x), R.one)
                assert mat_equal(R, mat_mul(R, shifted, shifted),
                                 mat_identity(R, self.dim, x_squared_minus_one)), \
                    "(A − x)² ≠ x² − 1"
                swapped = {(self.particle_hole(i), self.particle_hole(j)): R.conj(v)
                           for (i, j), v in A.items()}
                assert mat_equal(R, swapped, A), "step unitary lacks the Nambu symmetry"
                B = mat_add(R, self.hole_block(A), mat_identity(R, n, self.x), sign=-1)
                square = mat_mul(R, B, B)
                assert mat_equal(R, square, mat_identity(R, n, R.neg(x_one_minus_x))), \
                    "(B − x)² ≠ −x(1−x)"
                trace = R.zero
                for (i, j), v in B.items():
                    if i == j:
                        trace = R.add(trace, v)
                assert R.is_zero(trace), "tr(B − x) ≠ 0: eigenvalues are not paired"
            whole = mat_mul(R, mat_dagger(R, self.steps[1]), self.steps[0])
            assert all(i % 2 == j % 2 for i, j in whole), \
                "the pump mixes particles and holes: the vacuum is not returned"
            return K.one
        return self._fock_contribution()

    def _fock_contribution(self):
        K, R = self.K, self.R
        modes = [(layer, n) for layer in range(self.J) for n in self.orbit]
        count = len(modes)
        assert count % 2 == 0

        def nambu(index):
            layer, rest = divmod(index // 2, len(self.orbit))
            n, a = self.orbit[rest], index % 2
            if a == 0:
                return modes.index((layer, n)), False      # annihilate mode (layer, k)
            return modes.index((layer, negate(n, self.L, self.half))), True  # create (layer, −k)

        def apply_mode(state, mode, create):
            out = {}
            for bits, v in state.items():
                occupied = (bits >> mode) & 1
                if occupied == create:
                    continue
                sign = -1 if bin(bits & ((1 << mode) - 1)).count("1") % 2 else 1
                out[bits ^ (1 << mode)] = v if sign == 1 else K.neg(v)
            return out

        def apply_quadratic(M, state):
            """`½ Σ Ψ†_a M_ab Ψ_b` on a state."""
            out = {}
            for (a, b), coeff in M.items():
                mode_b, create_b = nambu(b)
                mode_a, create_a = nambu(a)
                part = apply_mode(apply_mode(state, mode_b, create_b), mode_a, not create_a)
                assert not any(coeff[1]), "generator has a component along E"
                c = K.scale(Fraction(1, 2), coeff[0])
                for bits, v in part.items():
                    w = K.mul(c, v)
                    out[bits] = K.add(out[bits], w) if bits in out else w
            return {bits: v for bits, v in out.items() if any(v)}

        def combine(terms):
            out = {}
            for coeff, state in terms:
                for bits, v in state.items():
                    w = K.mul(coeff, v)
                    out[bits] = K.add(out[bits], w) if bits in out else w
            return {bits: v for bits, v in out.items() if any(v)}

        spectrum = list(range(-count // 2, count // 2 + 1))
        # Lagrange polynomial through m -> (−i)^m, as coefficients of powers of H̃.
        coefficients = [K.zero] * len(spectrum)
        for m in spectrum:
            basis = [Fraction(1)]
            denominator = Fraction(1)
            for other in spectrum:
                if other != m:
                    basis = [Fraction(0)] + basis
                    for d in range(len(basis) - 1):
                        basis[d] -= other * basis[d + 1]
                    denominator *= m - other
            value = K.zeta(-m * (K.m // 4))
            for d, c in enumerate(basis):
                coefficients[d] = K.add(coefficients[d], K.scale(c / denominator, value))

        def evolve(M, state):
            """`e^{-i(π/2)H̃}` on a state annihilated by `∏_{m ∈ S}(H̃ − m)`."""
            powers = [state]
            for _ in range(len(spectrum) - 1):
                powers.append(apply_quadratic(M, powers[-1]))
            annihilated = state
            for m in spectrum:
                annihilated = combine([(K.one, apply_quadratic(M, annihilated)),
                                       (K.rational(-m), annihilated)])
            assert not annihilated, "state is not in the span of the integer spectrum"
            return combine(list(zip(coefficients, powers)))

        # H₁ = −½Ψ†K₁Ψ with K₁ = −i(π/2)·A₁ gives H̃₁ = ½Ψ†(iA₁)Ψ;
        # H₂ = ½Ψ†K₂Ψ gives H̃₂ = ½Ψ†(−iA₂)Ψ.
        i_unit = R.lift(self.i)
        M1 = {key: R.mul(i_unit, v) for key, v in self.steps[0].items()}
        M2 = {key: R.neg(R.mul(i_unit, v)) for key, v in self.steps[1].items()}
        for M in (M1, M2):
            assert mat_equal(R, M, mat_dagger(R, M)), "generator is not Hermitian"
        vacuum = {0: K.one}
        final = evolve(M2, evolve(M1, vacuum))
        assert set(final) == {0}, "the pump does not return the vacuum"
        return final[0]


# --------------------------------------------------------------------------------------------
# Sector phases and the gate.
# --------------------------------------------------------------------------------------------


def sector_phase(L, J, mu, half, eps, centre):
    """`θ(s)` as an exponent `j` with `θ = e^{2πi j/8}`, plus the per-orbit record."""
    field = CyclotomicField(lcm(8, 2 * L))
    theta = field.one
    record = []
    for orbit in momentum_orbits(L, half):
        pump = OrbitPump(L, J, mu, half, eps, centre, orbit)
        factor = pump.contribution()
        exponent = field.root_of_unity_exponent(factor)
        assert exponent is not None, "orbit factor is not a root of unity of the field"
        record.append({"orbit": [list(n) for n in orbit], "kind": pump.kind,
                       "exponent_of_zeta_m": exponent})
        theta = field.mul(theta, factor)
    exponent = field.root_of_unity_exponent(theta)
    assert exponent is not None and (8 * exponent) % field.m == 0, "θ is not an eighth root"
    return (8 * exponent // field.m) % 8, record


def gate(L, J, mu, centre):
    """The four sector phases and the diagonal gate they define.

    Logical basis `|a, b⟩`: `a = 1` is the doubly periodic fibre (qubit `τ`), `b = 1` the
    character `−1` of the deck group (qubit `z`); the reference `|0, 0⟩` is the doubly
    antiperiodic fibre with the trivial character. Exponents are in units of `2π/8`.
    """
    phases, orbits = {}, {}
    for a, half in ((0, 1), (1, 0)):
        for b, eps in ((0, 1), (1, -1)):
            phases[(a, b)], orbits[(a, b)] = sector_phase(L, J, mu, half, eps, centre)
    t_tau = (phases[(1, 0)] - phases[(0, 0)]) % 8
    t_z = (phases[(0, 1)] - phases[(0, 0)]) % 8
    cross = (phases[(1, 1)] - phases[(1, 0)] - phases[(0, 1)] + phases[(0, 0)]) % 8
    return {
        "L": L, "J": J, "mu": mu, "centre": centre,
        "theta_exponents": {f"{a}{b}": phases[(a, b)] for (a, b) in sorted(phases)},
        "global_phase_exponent": phases[(0, 0)],
        "T_tau_exponent": t_tau,
        "T_z_exponent": t_z,
        "controlled_T_exponent": cross,
        "orbits": {f"{a}{b}": orbits[(a, b)] for (a, b) in sorted(orbits)},
    }


def closed_form_exponent(J, mu, eps, centre, periodic=True):
    """The closed form of `θ(s)` for the family, as an exponent of `e^{2πi/8}`.

    Valid for even `J` and `μ` outside `{−4, 0, 4}`; independent of the even fibre side `L`.
    """
    assert J % 2 == 0 and mu not in (-4, 0, 4), "J must be even and the band gapped"
    assert eps in (1, -1) and centre in ("site", "plaquette")
    if not periodic:
        return 0
    n_gamma, n_x, n_m = int(mu > -4), int(mu > 0), int(mu > 4)
    c = 1 if centre == "plaquette" else 0
    fixed = 1 + (4 if eps == -1 else 0) + 4 * ((J // 2 - 1) % 2)   # (−1)^{J/2−1} ε ζ₈
    return (fixed * (n_gamma + n_m) + 6 * n_x + 4 * c * (n_x + n_m)) % 8


def describe(result):
    """The gate in the paper's form `T_τ^{±1} · CZ^c · Z_τ^ε`, when it has that form."""
    t, tz, cross = (result[key] for key in ("T_tau_exponent", "T_z_exponent",
                                            "controlled_T_exponent"))
    if tz != 0 or cross % 4 != 0 or t % 2 == 0:
        return None
    sign = 1 if t in (1, 5) else -1
    return {"T_tau_power": sign, "CZ": cross // 4, "Z_tau_epsilon": 0 if t in (1, 7) else 1}


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--L", type=int, default=4, help="fibre side (even)")
    parser.add_argument("--J", type=int, default=2, help="layers of the quotient (even)")
    parser.add_argument("--json", action="store_true", help="print the full record as JSON")
    args = parser.parse_args()
    results = [gate(args.L, args.J, mu, centre)
               for mu in (1, -1) for centre in ("site", "plaquette")]
    if args.json:
        print(json.dumps(results, indent=1))
        return
    for result in results:
        form = describe(result)
        print(f"L={result['L']} J={result['J']} mu={result['mu']:+d} centre={result['centre']}: "
              f"theta exponents (units of 2π/8) {result['theta_exponents']}; "
              f"T_tau^{result['T_tau_exponent']} T_z^{result['T_z_exponent']} "
              f"ctrl-T^{result['controlled_T_exponent']}; paper form {form}")


if __name__ == "__main__":
    main()
