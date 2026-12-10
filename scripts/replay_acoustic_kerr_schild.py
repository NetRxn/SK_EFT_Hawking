"""Exact coordinate replay of the rotating acoustic Kerr–Schild example."""

from itertools import product

import sympy as s


def main():
    v, phi, z = s.symbols("v phi z", real=True)
    r = s.symbols("r", positive=True)
    a, b, q = s.symbols("a b Q", real=True)
    coords = (v, r, phi, z)
    indices = range(4)

    def normalize(expr):
        return s.factor(s.cancel(expr))

    def entrywise(matrix):
        return matrix.applyfunc(normalize)

    def d(expr, i):
        return s.diff(expr, coords[i])

    def metric(f):
        return s.Matrix(
            [
                [b**2 / r**2 - f, 1, -b, 0],
                [1, 0, 0, 0],
                [-b, 0, r**2, 0],
                [0, 0, 0, 1],
            ]
        )

    def curvature(g):
        inv = g.inv()
        assert entrywise(inv * g) == s.eye(4) == entrywise(g * inv)
        gamma = {
            (i, j, k): normalize(
                sum(
                    inv[i, m] * (d(g[m, k], j) + d(g[m, j], k) - d(g[j, k], m))
                    for m in indices
                )
                / 2
            )
            for i, j, k in product(indices, repeat=3)
        }
        riemann = {
            (i, j, k, ell): normalize(
                d(gamma[i, ell, j], k)
                - d(gamma[i, k, j], ell)
                + sum(
                    gamma[i, k, m] * gamma[m, ell, j] - gamma[i, ell, m] * gamma[m, k, j]
                    for m in indices
                )
            )
            for i, j, k, ell in product(indices, repeat=4)
        }
        ricci = s.Matrix(4, 4, lambda j, ell: sum(riemann[i, j, i, ell] for i in indices))
        return inv, gamma, riemann, entrywise(ricci)

    eta = metric(1 + b**2 / r**2)
    g = metric(1 + (b**2 - q) / r**2)
    h = q / r**2
    kv = s.Matrix([1, 0, 0, 0])
    assert entrywise(g - eta - h * kv * kv.T) == s.zeros(4)

    lab_coframe = s.Matrix(
        [[1, 0, 0, 0], [-a / r, 1, 0, 0], [-b / r, 0, r, 0], [0, 0, 0, 1]]
    )
    lab_metric = lab_coframe.T * s.diag(-1, 1, 1, 1) * lab_coframe
    shift = 1 / (1 - a / r)
    ingoing_jac = s.eye(4)
    ingoing_jac[0, 1], ingoing_jac[2, 1] = shift, b / r**2 * shift
    assert entrywise(
        ingoing_jac.T * g.subs(q, a**2 + b**2) * ingoing_jac - lab_metric
    ) == s.zeros(4)
    lab_update = lab_metric - s.diag(-1, 1, r**2, 1)
    for i, minor in [(1, -(a**2) / r**2), (2, -(b**2))]:
        assert normalize(lab_update.extract([0, i], [0, i]).det() - minor) == 0

    radial_R = s.sqrt(r**2 + b**2)
    t0 = s.Matrix([[1, -(r**2) / (r**2 + b**2), 0, 0]])
    phi0 = s.Matrix([[0, -b / (r**2 + b**2), 1, 0]])
    flat_jac = (t0 + b * phi0).col_join(s.Matrix([[0, s.diff(radial_R, r), 0, 0]]))
    flat_jac = flat_jac.col_join(phi0).col_join(s.Matrix([[0, 0, 0, 1]]))
    assert entrywise(
        flat_jac.T * s.diag(-1, 1, radial_R**2, 1) * flat_jac - eta
    ) == s.zeros(4)
    assert normalize(flat_jac.det() - r / radial_R) == 0

    eta_inv, eta_gamma, eta_riemann, eta_ricci = curvature(eta)
    g_inv, g_gamma, g_riemann, ricci = curvature(g)
    assert all(c == 0 for c in eta_riemann.values())
    for inv, gamma in [(eta_inv, eta_gamma), (g_inv, g_gamma)]:
        assert inv * kv == s.Matrix([0, 1, 0, 0])
        assert all(gamma[i, 1, 1] == 0 for i in indices)

    potential = h * kv
    field = s.Matrix(4, 4, lambda i, j: d(potential[j], i) - d(potential[i], j))
    raised = entrywise(eta_inv * field * eta_inv.T)
    current = s.Matrix(
        [
            normalize(
                sum(
                    d(raised[j, i], j)
                    + sum(
                        eta_gamma[j, j, m] * raised[m, i]
                        + eta_gamma[i, j, m] * raised[j, m]
                        for m in indices
                    )
                    for j in indices
                )
            )
            for i in indices
        ]
    )
    expected_current = s.Matrix([-4 * q / r**4, 0, -8 * b * q / r**6, 0])
    assert current == expected_current
    mixed = entrywise(g_inv * ricci)
    expected_ricci = s.diag(2 * q / r**4, 2 * q / r**4, -2 * q / r**4, 0)
    expected_ricci[2, 0] = 4 * b * q / r**6
    assert mixed == expected_ricci
    assert current == -2 * mixed[:, 0]
    scalar_gradient = eta_inv * s.Matrix([d(h, i) for i in indices])
    box_h = normalize(sum(d(r * scalar_gradient[i], i) / r for i in indices))
    assert normalize(box_h - 4 * q / r**4 - 8 * b**2 * q / r**6) == 0
    assert normalize(box_h + (flat_jac * current)[0]) == 0
    assert s.trace(mixed) == 2 * q / r**4
    assert normalize(s.diff(h, r) ** 2 - 6 * (2 * q / (3 * r**4)) * h) == 0

    # Full 4D Weyl tensor from the actual coordinate metric and Riemann tensor.
    def weyl4(metric4, inverse4, riemann4, ricci4):
        scalar4 = normalize(s.trace(inverse4 * ricci4))
        return {(a, k, i, j): normalize(
            sum(metric4[a, m] * riemann4[m, k, i, j] for m in indices)
            - (metric4[a, i]*ricci4[k, j] - metric4[a, j]*ricci4[k, i]
               - metric4[k, i]*ricci4[a, j] + metric4[k, j]*ricci4[a, i])/2
            + scalar4*(metric4[a, i]*metric4[k, j]
                       - metric4[a, j]*metric4[k, i])/6)
            for a, k, i, j in product(indices, repeat=4)}

    assert all(value == 0 for slots, value in g_riemann.items() if 3 in slots)
    acoustic_weyl = weyl4(g, g_inv, g_riemann, ricci)
    flat_weyl = weyl4(eta, eta_inv, eta_riemann, eta_ricci)
    assert acoustic_weyl[3, 1, 3, 0] == -2*q/(3*r**4)
    assert all(value == 0 for value in flat_weyl.values())
    assert all(value.subs(q, 0) == 0 for value in acoustic_weyl.values())
    for k, j in product(indices, repeat=2):
        assert normalize(sum(g_inv[a, i]*acoustic_weyl[a, k, i, j]
                             for a, i in product(indices, repeat=2))) == 0
    assert acoustic_weyl[3, 1, 3, 0].subs({q: 2, b: 1, r: 2}) == -s.Rational(1, 12)
    for bb in [0, 1, -1]:
        assert acoustic_weyl[3, 1, 3, 0].subs({q: 1, b: bb, r: 2}) == -s.Rational(1, 24)
    print("4D Weyl: W_zrzv=-2Q/(3r^4); flat/zero-Q tensors and all traces vanish")

    # Independent coefficient solve for the pointwise Lorentz-null-cone lemma.
    pairs = list((i, j) for i in indices for j in indices if i <= j)
    coefficients = s.symbols("B0:10")
    symmetric_form = s.zeros(4)
    for (i, j), coefficient in zip(pairs, coefficients):
        symmetric_form[i, j] = symmetric_form[j, i] = coefficient
    eta_frame = s.diag(-1, 1, 1, 1)
    null_witnesses = []
    for i in [1, 2, 3]:
        for sign in [-1, 1]:
            vector = s.Matrix([1, 0, 0, 0])
            vector[i] = sign
            null_witnesses.append(vector)
    null_witnesses += [s.Matrix(v) for v in [(5, 3, 4, 0), (5, 3, 0, 4), (5, 0, 3, 4)]]
    assert all((v.T*eta_frame*v)[0] == 0 for v in null_witnesses)
    equations = [(v.T*symmetric_form*v)[0] for v in null_witnesses]
    coefficient_matrix, rhs = s.linear_eq_to_matrix(equations, coefficients)
    assert rhs == s.zeros(9, 1) and coefficient_matrix.rank() == 9
    assert coefficient_matrix.nullspace() == [s.Matrix([-1, 0, 0, 0, 1, 0, 0, 1, 0, 1])]
    print("Pointwise cone algebra: nine exact null witnesses give rank9 and Lorentz-only kernel")

    # Independent intrinsic 2+1 replay, with no input from the Lean component table.
    def quotient_cotton(metric3):
        ids = range(3)
        inv3 = metric3.inv()
        connection = {
            (a, i, j): normalize(sum(
                inv3[a, m] * (d(metric3[m, j], i) + d(metric3[m, i], j)
                              - d(metric3[i, j], m)) for m in ids) / 2)
            for a, i, j in product(ids, repeat=3)
        }
        ric3 = s.Matrix(3, 3, lambda k, j: normalize(sum(
            d(connection[a, j, k], a) - d(connection[a, a, k], j)
            + sum(connection[a, a, m] * connection[m, j, k]
                  - connection[a, j, m] * connection[m, a, k] for m in ids)
            for a in ids)))
        scal3 = normalize(s.trace(inv3 * ric3))
        schouten = entrywise(ric3 - scal3 * metric3 / 4)

        def covariant(k, i, j):
            return d(schouten[i, j], k) - sum(
                connection[m, k, i] * schouten[m, j]
                + connection[m, k, j] * schouten[i, m] for m in ids)

        cotton = {(i, j, k): normalize(covariant(k, i, j) - covariant(j, i, k))
                  for i, j, k in product(ids, repeat=3)}
        return scal3, cotton

    scal3, cotton = quotient_cotton(g[:3, :3])
    flat_scal3, flat_cotton = quotient_cotton(eta[:3, :3])
    assert scal3 == 2 * q / r**4
    assert cotton[1, 0, 1] == -6 * q / r**5
    assert normalize(cotton[0, 0, 1] - 6*q*(r**2 - q + 4*b**2)/r**7) == 0
    assert flat_scal3 == 0 and all(c == 0 for c in flat_cotton.values())
    assert cotton[1, 0, 1].subs({q: 2, b: 1, r: 2}) == -s.Rational(3, 8)
    assert cotton[0, 0, 1].subs({q: 2, b: 1, r: 2}) == s.Rational(9, 16)
    assert cotton[0, 0, 1].subs({q: 1, b: 0, r: 2}) == s.Rational(9, 64)
    assert all(c.subs(q, 0) == 0 for c in cotton.values())
    print("Quotient Cotton: C_rvr=-6Q/r^5; flat comparator all zero; controls passed")

    # Independent scope and normalization controls.
    generic_f = s.Function("f")(r)
    _, _, _, bg_ricci = curvature(metric(generic_f))
    assert normalize(bg_ricci[2, 2] + r * s.diff(generic_f, r) + 2 * b**2 / r**2) == 0
    assert normalize(s.diff(1 + b**2 / r**2, r) + 2 * b**2 / r**3) == 0
    assert normalize((t0 * eta_inv * t0.T)[0] + r**2 / (r**2 + b**2)) == 0
    nu, m = s.symbols("nu m", real=True)
    time = s.symbols("T", real=True)
    phase = -nu * (time - b * phi) + m * phi
    assert s.diff(phase, phi) == b * nu + m
    assert (
        normalize(
            phase.subs({time: time + 2 * s.pi * b, phi: phi + 2 * s.pi})
            - phase
            - 2 * s.pi * m
        )
        == 0
    )

    assert current.subs(b, -b) == s.diag(1, 1, -1, 1) * current
    assert current.subs(q, 0) == s.zeros(4, 1) and mixed.subs(q, 0) == s.zeros(4)
    assert current.subs(b, 0)[2] == 0 and field.subs(b, 0)[1, 0] == -2 * q / r**3
    sample = {q: 2, b: 1, r: 2}
    assert current.subs(sample) == s.Matrix(
        [-s.Rational(1, 2), 0, -s.Rational(1, 4), 0]
    )
    assert box_h.subs(sample) == s.Rational(3, 4)
    assert s.trace(mixed).subs(sample) == s.Rational(1, 4)
    print(
        "Pullbacks, 256 flat curvature components, all four sourced identities, and controls passed."
    )


if __name__ == "__main__":
    main()
