"""Check the exact quarter-turn pump phases against a floating-point Fock-space run.

The floating-point run does not use the three exact arguments of the script. It shares the
transcription of the model (the matrix W, the deck generator, the vacuum reference state).
"""

import itertools

import numpy as np
import pytest
from scipy.linalg import expm

from scripts.research import quarter_turn_pump_certificate as cert

# The paper's check T21 for L = 4, J = 2: V = T_τ^{∓1} · CZ · Z_τ^ε for μ = ±1.
EXPECTED = {
    (1, "site"): {"00": 0, "01": 0, "10": 7, "11": 3},
    (1, "plaquette"): {"00": 0, "01": 0, "10": 3, "11": 7},
    (-1, "site"): {"00": 0, "01": 0, "10": 1, "11": 5},
    (-1, "plaquette"): {"00": 0, "01": 0, "10": 1, "11": 5},
}


@pytest.mark.parametrize("mu,centre", sorted(EXPECTED))
def test_exact_gate(mu, centre):
    result = cert.gate(4, 2, mu, centre)
    assert result["theta_exponents"] == EXPECTED[(mu, centre)]
    assert result["global_phase_exponent"] == 0
    assert result["T_z_exponent"] == 0
    assert result["controlled_T_exponent"] == 4
    form = cert.describe(result)
    assert form["T_tau_power"] == -mu
    assert form["CZ"] == 1
    assert form["Z_tau_epsilon"] == (1 if (mu, centre) == (1, "plaquette") else 0)


def test_orbit_kinds():
    """Antiperiodic sectors have only partly filled orbits; periodic ones add the symmetric
    momenta, inverted or full as the sign of μ dictates."""
    for (mu, centre) in EXPECTED:
        result = cert.gate(4, 2, mu, centre)
        inverted = [[0, 0], [0, 2]] if mu == 1 else [[0, 0]]
        for label, orbits in result["orbits"].items():
            kinds = {orbit["kind"] for orbit in orbits}
            found = sorted(orbit["orbit"][0] for orbit in orbits if orbit["kind"] == "x=0")
            if label[0] == "0":
                assert kinds == {"generic"}
            else:
                assert found == inverted
                x_full = [orbit["orbit"][0] for orbit in orbits if orbit["kind"] == "x=1"]
                assert ([2, 2] in x_full) and (mu == 1 or [0, 2] in x_full)


def test_extra_z_depends_on_layers():
    """At J = 4 the Γ point contributes ζ₈⁵ in place of ζ₈, which flips the extra Z."""
    result = cert.gate(4, 4, -1, "site")
    assert result["theta_exponents"] == {"00": 0, "01": 0, "10": 5, "11": 1}
    assert cert.describe(result)["Z_tau_epsilon"] == 1
    gamma = [orbit for orbit in result["orbits"]["10"] if orbit["kind"] == "x=0"]
    assert [(orbit["orbit"], orbit["exponent_of_zeta_m"]) for orbit in gamma] == [([[0, 0]], 5)]


def test_odd_sizes_are_rejected():
    with pytest.raises(AssertionError, match="must be even"):
        cert.gate(4, 3, 1, "site")
    with pytest.raises(AssertionError, match="must be even"):
        cert.gate(3, 2, 1, "site")


def test_cyclotomic_field():
    field = cert.CyclotomicField(8)
    assert cert.cyclotomic_polynomial(8) == [1, 0, 0, 0, 1]
    assert cert.cyclotomic_polynomial(12) == [1, 0, -1, 0, 1]
    zeta = field.zeta(1)
    assert field.mul(zeta, field.zeta(7)) == field.one
    assert field.conj(zeta) == field.zeta(-1)
    sqrt2 = field.add(zeta, field.zeta(-1))
    assert field.mul(sqrt2, sqrt2) == field.rational(2)
    assert field.mul(sqrt2, field.inverse(sqrt2)) == field.one
    assert field.root_of_unity_exponent(field.neg(zeta)) == 5
    assert field.root_of_unity_exponent(sqrt2) is None


def test_failed_check_is_reported():
    """A corrupted step unitary must not pass the exact checks of a generic orbit."""
    pump = cert.OrbitPump(4, 2, 1, 0, 1, "site", [(0, 1), (3, 0), (0, 3), (1, 0)])
    R = pump.R
    broken = dict(pump.steps[0])
    key = next(iter(broken))
    broken[key] = R.add(broken[key], R.one)
    pump.steps[0] = broken
    with pytest.raises(AssertionError):
        pump.contribution()


def test_pump_that_does_not_return_the_vacuum_is_reported():
    """Conjugating step 2 by a Nambu-symmetric phase keeps every per-step identity and is caught
    only by the check on the whole pump."""
    pump = cert.OrbitPump(4, 2, 1, 0, 1, "site", [(0, 1), (3, 0), (0, 3), (1, 0)])
    R, K = pump.R, pump.K

    def phase(index):
        layer = index // (2 * len(pump.orbit))
        if layer != 0:
            return R.one
        return R.lift(pump.i if index % 2 == 0 else K.neg(pump.i))

    pump.steps[1] = {(i, j): R.mul(R.mul(phase(i), v), R.conj(phase(j)))
                     for (i, j), v in pump.steps[1].items()}
    with pytest.raises(AssertionError, match="mixes particles and holes"):
        pump.contribution()


# --- the closed form for the family ------------------------------------------------------------

FAMILY = [(2, mu, centre) for mu in (5, 3, 1, -1, -3, -5) for centre in ("site", "plaquette")]
FAMILY += [(J, mu, centre) for J in (4, 6) for mu, centre in
           ((5, "plaquette"), (1, "site"), (1, "plaquette"), (-1, "site"))]


@pytest.mark.parametrize("J,mu,centre", FAMILY)
def test_closed_form_matches_exact_computation(J, mu, centre):
    for eps in (1, -1):
        exact, _ = cert.sector_phase(4, J, mu, 0, eps, centre)
        assert exact == cert.closed_form_exponent(J, mu, eps, centre)


def test_closed_form_on_the_published_family():
    for (mu, centre), expected in EXPECTED.items():
        assert cert.closed_form_exponent(2, mu, 1, centre) == expected["10"]
        assert cert.closed_form_exponent(2, mu, -1, centre) == expected["11"]
        assert cert.closed_form_exponent(2, mu, 1, centre, periodic=False) == 0
    # A trivial band gives the identity gate, and the gate has period 4 in J.
    for J in (2, 4, 6, 8):
        for centre in ("site", "plaquette"):
            for eps in (1, -1):
                assert cert.closed_form_exponent(J, 5, eps, centre) == 0
                assert cert.closed_form_exponent(J, -5, eps, centre) == 0
                assert (cert.closed_form_exponent(J, 1, eps, centre)
                        == cert.closed_form_exponent(J + 4, 1, eps, centre))
    with pytest.raises(AssertionError):
        cert.closed_form_exponent(2, 4, 1, "site")


def test_antiperiodic_sector_has_no_symmetric_momentum():
    """For even L no antiperiodic momentum has Δ = 0, so those sectors have θ = 1."""
    for L in (2, 4, 6, 8, 10):
        for orbit in cert.momentum_orbits(L, 1):
            pump_kind = cert.OrbitPump(L, 2, 1, 1, 1, "site", orbit).kind if L <= 4 else None
            assert pump_kind in (None, "generic")
            assert len(orbit) == 4


def test_closed_form_on_other_sizes():
    for L, J, mu, centre in ((2, 2, 1, "plaquette"), (6, 2, 2, "site"), (4, 8, -1, "site"),
                              (8, 2, -1, "plaquette")):
        for eps in (1, -1):
            exact, _ = cert.sector_phase(L, J, mu, 0, eps, centre)
            assert exact == cert.closed_form_exponent(J, mu, eps, centre)


def test_generic_momentum_identities_hold_for_every_size():
    """The identities behind `θ = 1` at Δ ≠ 0, as polynomial identities in ξ, Δ, E and the
    Bloch phase z of the layer pairs."""
    sympy = pytest.importorskip("sympy")
    xi, E, d, db, z, zb = sympy.symbols("xi E d db z zb")
    p11, p22, p12, p21 = (1 - xi / E) / 2, (1 + xi / E) / 2, -d / (2 * E), -db / (2 * E)
    W = sympy.Matrix([[-p22, -p12, -p12, p11], [p21, -p22, p11, p21],
                      [-p21, p11, p22, p21], [p11, p12, -p12, p22]])
    WQ = W * sympy.diag(-1, -1, 1, 1)

    def dagger(M):
        return M.T.subs({d: db, db: d, z: zb, zb: z}, simultaneous=True)

    def reduce(M):  # impose E² = ξ² + ΔΔ̄ and |z| = 1
        return M.applyfunc(lambda e: sympy.simplify(
            sympy.expand(e).subs(db, (E ** 2 - xi ** 2) / d).subs(zb, 1 / z)))

    S = sympy.diag(1, 1, z, z)
    step2 = S * WQ * dagger(S)
    x = p22
    for step in (WQ, step2):
        assert reduce(dagger(step) * step) == sympy.eye(4)
        assert reduce((step - x * sympy.eye(4)) ** 2) == reduce((x * x - 1) * sympy.eye(4))
        block = reduce(step.extract([1, 3], [1, 3]) - x * sympy.eye(2))
        assert block[0, 0] == 0 and block[1, 1] == 0      # off-diagonal between the layers
        assert reduce(block ** 2) == reduce(-x * (1 - x) * sympy.eye(2))
    # Nambu symmetry and covariance under the quarter turn (Δ(−k) = −Δ, Δ(Rk) = iΔ).
    swap = sympy.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
    conjugate = WQ.subs({d: db, db: d}, simultaneous=True)
    negated = WQ.subs({d: -d, db: -db}, simultaneous=True)
    assert (swap * conjugate * swap - negated).applyfunc(sympy.simplify) == sympy.zeros(4)
    eta = sympy.exp(sympy.I * sympy.pi / 4)
    Phi = sympy.diag(eta, 1 / eta, 1 / eta, eta)
    turned = WQ.subs({d: sympy.I * d, db: -sympy.I * db}, simultaneous=True)
    assert (Phi * WQ * Phi.inv() - turned).applyfunc(sympy.simplify) == sympy.zeros(4)
    whole = reduce(dagger(step2) * WQ)
    assert all(whole[i, j] == 0 for i in range(4) for j in range(4) if i % 2 != j % 2)
    assert any(whole[i, j] != 0 for i in range(4) for j in range(4) if i != j)


# --- floating-point computation in the Fock space of each orbit, same model transcription -----


def _float_sector_phase(L, J, mu, half, eps, plaquette):
    """`θ(s)` in double precision: matrix exponentials of the many-body Hamiltonians."""
    N = 4 * J
    eta = np.exp(1j * np.pi / 4)

    def momentum(n):
        return 2 * np.pi * (n[0] + half / 2) / L, 2 * np.pi * (n[1] + half / 2) / L

    def generator(n):
        kx, ky = momentum(n)
        xi = -2 * (np.cos(kx) + np.cos(ky)) - mu
        delta = np.sin(kx) + 1j * np.sin(ky)
        h = np.array([[xi, delta], [np.conj(delta), -xi]])
        P = 0.5 * (np.eye(2) - h / np.sqrt(xi * xi + abs(delta) ** 2))
        p11, p12, p21, p22 = P[0, 0], P[0, 1], P[1, 0], P[1, 1]
        W = np.array([[-p22, -p12, -p12, p11], [p21, -p22, p11, p21],
                      [-p21, p11, p22, p21], [p11, p12, -p12, p22]])
        x = p22.real
        if abs(1 - x) < 1e-14:
            return np.zeros((4, 4), complex)
        WQ = W @ np.diag([-1, -1, 1, 1])
        return -1j * np.arccos(x) / np.sqrt(1 - x * x) * (WQ - x * np.eye(4))

    theta = 1.0 + 0j
    seen = set()
    for start in itertools.product(range(L), repeat=2):
        if start in seen:
            continue
        orbit, n = [], start
        while n not in orbit:
            orbit.append(n)
            n = ((-n[1] - half) % L, n[0])
        seen.update(orbit)
        m = len(orbit)

        def index(layer, n, a):
            return (layer * m + orbit.index(n)) * 2 + a

        dim = N * m * 2
        K1 = np.zeros((dim, dim), complex)
        K2 = np.zeros((dim, dim), complex)
        G = np.zeros((dim, dim), complex)
        for n in orbit:
            K = generator(n)
            for j in range(N // 2):
                rows = [index(2 * j, n, 0), index(2 * j, n, 1),
                        index(2 * j + 1, n, 0), index(2 * j + 1, n, 1)]
                K1[np.ix_(rows, rows)] += K
                back = (2 * j - 1) % N
                rows = [index(2 * j, n, 0), index(2 * j, n, 1),
                        index(back, n, 0), index(back, n, 1)]
                Kp = K.copy()
                if j == 0:
                    Kp[:2, 2:] *= -1
                    Kp[2:, :2] *= -1
                K2[np.ix_(rows, rows)] += Kp
            rotated = ((-n[1] - half) % L, n[0])
            for layer in range(N):
                for a in range(2):
                    phase = eta if (a == 0) == (layer % 2 == 0) else np.conj(eta)
                    if layer + J >= N:
                        phase = -phase
                    if plaquette:
                        phase = phase * np.exp(1j * momentum(rotated)[0])
                    G[index((layer + J) % N, rotated, a), index(layer, n, a)] = phase
        V = np.zeros((dim, J * m * 2), complex)
        for q in range(J * m * 2):
            vector = np.zeros(dim, complex)
            vector[q] = 1
            for power in range(4):
                V[:, q] += (eps ** power) * vector / 2
                vector = G @ vector
        assert np.allclose(V.conj().T @ V, np.eye(J * m * 2), atol=1e-12)
        k1 = -(V.conj().T @ K1 @ V)
        k2 = V.conj().T @ K2 @ V

        modes = [(layer, n) for layer in range(J) for n in orbit]
        lower = np.array([[0, 1], [0, 0]])
        annihilators = []
        for i in range(len(modes)):
            op = np.array([[1.0]])
            for j in range(len(modes)):
                op = np.kron(op, np.diag([1, -1]) if j < i else (lower if j == i else np.eye(2)))
            annihilators.append(op)

        def nambu(q):
            layer, rest = divmod(q // 2, m)
            n = orbit[rest]
            if q % 2 == 0:
                return annihilators[modes.index((layer, n))]
            minus = ((-n[0] - half) % L, (-n[1] - half) % L)
            return annihilators[modes.index((layer, minus))].conj().T

        def many_body(k):
            H = np.zeros((2 ** len(modes),) * 2, complex)
            for a, b in zip(*np.nonzero(np.abs(k) > 1e-15)):
                H += 0.5 * k[a, b] * nambu(a).conj().T @ nambu(b)
            return H

        vacuum = np.zeros(2 ** len(modes), complex)
        vacuum[0] = 1
        amplitude = vacuum @ expm(-1j * many_body(k2)) @ expm(-1j * many_body(k1)) @ vacuum
        assert abs(abs(amplitude) - 1) < 1e-10
        theta *= amplitude
    return theta


@pytest.mark.parametrize("mu,centre", sorted(EXPECTED))
def test_float_fock_space_agrees(mu, centre):
    for label, exponent in EXPECTED[(mu, centre)].items():
        half = 1 - int(label[0])
        eps = 1 - 2 * int(label[1])
        theta = _float_sector_phase(4, 2, mu, half, eps, centre == "plaquette")
        assert abs(theta - np.exp(2j * np.pi * exponent / 8)) < 1e-9
