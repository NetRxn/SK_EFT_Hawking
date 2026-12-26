"""Exact finite-device checks for SK_EFT_Hawking #218. Run with Python and SymPy."""

from sympy import (
    I,
    Matrix,
    MatrixBase,
    Rational,
    diag,
    expand,
    eye,
    simplify,
    sqrt,
    symbols,
    zeros,
)


def equal(actual, expected):
    difference = actual - expected
    if isinstance(difference, MatrixBase):
        assert difference.applyfunc(simplify) == zeros(*difference.shape), difference
    else:
        assert simplify(difference) == 0, difference


def model(energy, hamiltonian, coupling, eta=0):
    dim, ports = coupling.shape
    identity = eye(dim)
    equal(hamiltonian, hamiltonian.H)
    argument = (
        energy * identity
        - hamiltonian
        + I * coupling * coupling.H / 2
        + I * eta * identity
    )
    assert simplify(argument.det()) != 0, "singular energy"
    green = argument.inv()
    scatter = eye(ports) - I * coupling.H * green * coupling
    response = green * coupling
    equal(eye(ports) - scatter.H * scatter, 2 * eta * response.H * response)
    return green, scatter


def power(outgoing, incoming, green):
    block = -I * outgoing.H * green * incoming
    caroli = (outgoing * outgoing.H * green * incoming * incoming.H * green.H).trace()
    equal(caroli, (block.H * block).trace())
    return simplify(caroli)


def verify_polynomial():
    # Upper-case/dagger partners are independent noncommuting letters. H and eta are
    # absorbed into the Hermitian K=EI-H and central eta. The identity therefore
    # holds before imposing invertibility or specialising any dimension.
    w, wd, g, gd, k = symbols("W Wd G Gd K", commutative=False)
    eta = symbols("eta", real=True)
    a = k + I * (w * wd / 2 + eta)
    ad = k - I * (w * wd / 2 + eta)
    s, sd = 1 - I * wd * g * w, 1 + I * wd * gd * w
    r, rd = a * g - 1, gd * ad - 1
    difference = 1 - sd * s - 2 * eta * wd * gd * g * w
    certificate = I * wd * (gd * r - rd * g) * w
    assert expand(difference - certificate) == 0
    print(
        "PASS arbitrary-matrix residual identity by free noncommutative polynomial expansion"
    )


def verify():
    verify_polynomial()
    # A reflected/transmitted scalar channel and its loss-port dilation.
    w = Matrix([[1, 1]])
    green, lossless = model(0, zeros(1), w)
    equal(lossless, Matrix([[0, -1], [-1, 0]]))
    equal(power(w[:, :1], w[:, 1:], green), 1)
    green_loss, observed = model(0, zeros(1), w, eta=1)
    equal(power(w[:, :1], w[:, 1:], green_loss), Rational(1, 4))
    equal(eye(2) - observed.H * observed, Matrix.ones(2) / 2)
    _, enlarged = model(0, zeros(1), w.row_join(Matrix([[sqrt(2)]])))
    equal(enlarged[:2, :2], observed)
    omitted = enlarged[2:, :2]
    equal(omitted.H * omitted, eye(2) - observed.H * observed)
    print(
        "PASS single channel T=1, scalar absorber T=1/4, exactly recovered missing flux via a loss port"
    )

    # Two copies of the scalar perfect transmitter. The block Gram has two unit eigenvalues.
    two = eye(2).row_join(eye(2))
    g2, s2 = model(0, zeros(2), two)
    t = s2[:2, 2:]
    equal(t.H * t, eye(2))
    equal(power(eye(2), eye(2), g2), 2)
    # PSD alone places no upper bound even on a single channel with an arbitrary Green matrix.
    equal(power(eye(1), eye(1), 2 * eye(1)), 4)
    print(
        "PASS two perfect eigenchannels give total T=2; one unconstrained Green matrix gives trace 4"
    )

    # Break directional symmetry with three leads in the 0 -> 1 -> 2 -> 0 orientation.
    shift = Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    three = sqrt(2) * eye(3)
    g3, s3 = model(0, I * (shift - shift**2), three)
    equal(s3, -shift)
    equal(g3, (eye(3) + shift) / (2 * I))
    equal(power(three[:, 1:2], three[:, 0:1], g3), 1)
    equal(power(three[:, 0:1], three[:, 1:2], g3), 0)
    print("PASS cyclic unitary gives T(1 <- 0)=1 and T(0 <- 1)=0")

    # Exact asymmetric version of the floating-point two-orbital control from the issue.
    h = Matrix([[1, 2 * I], [-2 * I, -1]])
    w = Matrix([[1, 2], [I, -1]])
    green, s = model(Rational(3, 10), h, w, eta=Rational(1, 5))
    forward = power(w[:, :1], w[:, 1:], green)
    reverse = power(w[:, 1:], w[:, :1], green)
    equal(forward, abs(s[0, 1]) ** 2)
    equal(reverse, abs(s[1, 0]) ** 2)
    equal(forward, Rational(78500, 480589))
    equal(reverse, Rational(110500, 480589))
    print(f"PASS asymmetric absorber T(0 <- 1)={forward}, T(1 <- 0)={reverse}")

    # With a decoupled second orbital, a real energy can be singular despite nonzero coupling.
    w = Matrix([1, 0])
    h = diag(1, 0)
    dark = Matrix([0, 1])
    a = -h + I * w * w.H / 2
    equal(a * dark, zeros(2, 1))
    equal(w.H * dark, zeros(1, 1))
    assert a.det() == 0
    print(
        "PASS singular energy with a nonzero lead coupling and a decoupled eigenvector"
    )


    # Both leads see both coordinate vectors, but miss their difference at a degenerate energy.
    coupling = Matrix([[1, 1], [1, 1]])
    hidden = Matrix([1, -1])
    width = coupling * coupling.H / 2
    equal(coupling.H * hidden, zeros(2, 1))
    equal((I * width) * hidden, zeros(2, 1))
    eta = symbols("eta", positive=True)
    argument = I * (width + eta * eye(2))  # H=0 and E=0
    equal(argument.det(), -eta * (eta + 2))
    _, scatter = model(0, zeros(2), coupling, eta)
    probability = simplify(abs(scatter[0, 1]) ** 2)
    equal(probability, 4 / (2 + eta) ** 2)
    equal(1 - probability, eta * (4 + eta) / (2 + eta) ** 2)
    print("PASS degenerate dark state, positive-loss inverse and bounded observed transmission")

    # Passive channels still add: each of the two equal transmission eigenvalues is 16/25.
    green, scatter = model(0, zeros(2), two, eta=Rational(1, 4))
    transmitted = scatter[:2, 2:]
    equal(transmitted.H * transmitted, Rational(16, 25) * eye(2))
    equal(power(eye(2), eye(2), green), Rational(32, 25))
    print("PASS absorber with two eigenvalues 16/25 has total transmission 32/25")


if __name__ == "__main__":
    verify()
