"""Bounded symbolic pressure test of the conditional smooth core in issue #258.

This checks constraints, not a fixed material law, existence in Einstein theory,
or stability. Convention: j^a = divergence_nu F^(a nu) = -J^a of #254.
"""

from itertools import product

import sympy as s


def main():
    R, b, Q = s.symbols("R b Q", real=True, nonzero=True)
    x, M = s.symbols("x M", positive=True)
    w = s.Function("w")(R)
    ut, om = s.symbols("ut om", real=True)
    g = s.Matrix([[-1, 0, -w, 0], [0, 1, 0, 0],
                  [-w, 0, R**2-w**2, 0], [0, 0, 0, 1]])
    inv = s.simplify(g.inv())
    assert s.factor(g.det()) == -R**2
    assert s.simplify(inv[0, 0] - (-1+w**2/R**2)) == 0

    def d(f, i):
        return s.diff(f, R) if i == 1 else 0

    gamma = {(a, i, j): s.simplify(sum(
        inv[a, m] * (d(g[m, j], i) + d(g[m, i], j) - d(g[i, j], m))
        for m in range(4))/2) for a, i, j in product(range(4), repeat=3)}
    u = s.Matrix([ut, 0, om, 0])
    acc = s.simplify(sum(gamma[1, i, j]*u[i]*u[j]
                        for i, j in product(range(4), repeat=2)))
    assert s.simplify(acc-(w.diff(R)*om*(ut+w*om)-R*om**2)) == 0
    W, p = s.Function("W")(R), s.Function("p")(R)
    stress = W*u*u.T + p*inv
    div = s.Matrix([s.simplify(sum(d(stress[a, i], i) + sum(
        gamma[a, i, m]*stress[m, i] + gamma[i, i, m]*stress[a, m]
        for m in range(4)) for i in range(4))) for a in range(4)])
    assert s.simplify(div-s.Matrix([0, p.diff(R)+W*acc, 0, 0])) == s.zeros(4, 1)

    # The two fluxes determine A' and Maxwell on the entire cap, including w' != 0.
    G = s.Matrix([s.Function("Gt")(R), 0, s.Function("Gphi")(R), 0])
    Aprime = -g*G/R
    field = s.zeros(4)
    for i in [0, 2]:
        field[1, i], field[i, 1] = Aprime[i], -Aprime[i]
    raised = s.simplify(inv*field*inv)
    assert s.simplify(R*raised[:, 1]-G) == s.zeros(4, 1)
    assert s.simplify((R*raised[:, 1]).diff(R)/R-G.diff(R)/R) == s.zeros(4, 1)

    flat = g.subs(w, b)
    H = Q/(R**2-b**2)
    F = s.zeros(4)
    F[1, 0], F[0, 1] = H.diff(R), -H.diff(R)
    flux = s.simplify(R*(flat.inv()*F*flat.inv())[:, 1])
    assert s.simplify(flux[0]+2*Q/(R**2-b**2)) == 0
    assert s.simplify(flux[2]+2*b*Q/(R**2-b**2)**2) == 0
    exterior_u = s.Matrix([1, 0, 2*b/(R**2-b**2), 0])
    n = 4*Q/(R**2-b**2)**2
    rho = 2*Q**2/(b**2*(R**2-b**2)**2)
    assert s.simplify(flux.diff(R)/R-n*exterior_u) == s.zeros(4, 1)
    assert s.simplify((exterior_u.T*flat*exterior_u)[0]+1) == 0
    force = (flat.inv()*F*exterior_u)[1]
    assert s.simplify(force+2*Q*R/(R**2-b**2)**2) == 0
    assert s.simplify(rho*(-R*exterior_u[2]**2)-n*force) == 0
    assert s.simplify(s.diff(rho, R)+8*Q**2*R/(b**2*(R**2-b**2)**3)) == 0

    # Scale a point's three moments by s^2-b^2, then put x=s^2.
    third = (x+b**2)*s.log(M/s.sqrt(x))-M**2+x
    assert s.simplify(s.diff(third, x, 2)+(x-b**2)/(2*x**2)) == 0
    print("Cap metric, general acceleration, stress divergence, Maxwell flux: PASS")
    print("Exterior convention, normalization, force balance and density slope: PASS")
    print("Three-moment strict concavity: f''=-(x-b^2)/(2*x^2): PASS")
    print("No simulation, fixed-EOS existence or stability certificate is asserted.")


if __name__ == "__main__":
    main()
