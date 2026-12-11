"""Exact continuum identity and boundary controls for the axis-regular Maxwell block."""
from sympy import Function, Matrix, Rational, diff, expand, integrate, simplify, symbols

r, z = symbols("r z", real=True)


def terms(k, a, v):
    """Return the physical density, the regular bulk density and the outward radial flux."""
    potential, test = r**2 * a, r**2 * v
    original = k / r * (diff(potential, r) * diff(test, r) + diff(potential, z) * diff(test, z))
    bulk = k * r**3 * (diff(a, r) * diff(v, r) + diff(a, z) * diff(v, z))
    bulk -= 2 * r**2 * diff(k, r) * a * v
    return original, bulk, 2 * k * r**2 * a * v


def rectangle(expr):
    return integrate(expand(expr), (r, 0, 1), (z, -1, 1))


def check():
    k, a, v = (Function(name)(r, z) for name in ("k", "a", "v"))
    physical, bulk, flux = terms(k, a, v)
    assert simplify(physical - bulk - diff(flux, r)) == 0

    # Both radial and axial derivatives contribute, and the coefficient is not constant.
    k, a, v = 2 + r + z**2, 1 + r * z, (1 - r**2) * (1 - z**2)
    physical, bulk, flux = terms(k, a, v)
    assert flux.subs(r, 0) == flux.subs(r, 1) == 0
    assert rectangle(physical) == rectangle(bulk) != 0
    assert rectangle(2 * r**2 * diff(k, r) * a * v) != 0
    print("PASS variable coefficient, both partial derivatives, zero boundary flux")

    # Axis regularity alone leaves a nonzero outer flux for a=v=k=1.
    physical, bulk, flux = terms(1, 1, 1)
    assert rectangle(physical) == 4 and rectangle(bulk) == 0
    assert integrate(flux.subs(r, 1) - flux.subs(r, 0), (z, -1, 1)) == 4
    print("PASS boundary control: original energy 4, regular bulk 0, outward flux 4")

    # The off-axis constant-potential gauge has zero energy but singular amplitude.
    singular = r ** -2
    assert terms(1, singular, singular)[0] == 0
    assert (r**2 * singular).limit(r, 0, dir="+") == 1
    assert terms(1, r + z, r + z)[0].subs({r: 1, z: 0}) == 10
    print("PASS off-axis gauge is excluded by the zero trace of the regular potential")

    # A diagonal-only weighted-core check misses skew terms in the weak response.
    x, y = symbols("x y", real=True)
    u = Matrix([x, y])
    perturbed = Matrix([[1, 1], [-1, 1]])
    assert expand((u.T * perturbed * u)[0]) == x**2 + y**2
    load = Matrix([1, 0])
    assert perturbed.T.inv() * load == Matrix([Rational(1, 2), Rational(-1, 2)])
    assert (u.T * perturbed * load)[0] != (u.T * load)[0]
    print("PASS skew control: equal diagonal energies, different polarized weak problems")

    # Extend both amplitudes by zero beyond |r|, |z| ≤ 1. The squared factors make
    # the extensions C¹ across all four seams. The amplitude can be nonzero on the axis.
    a = (1 - r**2)**2 * (1 - z**2)**2
    v = (1 + z) * a
    assert a.subs({r: 0, z: 0}) == 1
    assert rectangle(terms(1, a, a)[0]) == Rational(1216, 4725)

    # Use k = 2 + z on the support, and 2 elsewhere. This is a bounded measurable
    # coefficient with positive lower bound 1 on the full half-plane.
    def normalized_gradient(f):
        return r**Rational(1, 2) * Matrix([2*f + r*diff(f, r), r*diff(f, z)])

    pairing = (2 + z) * normalized_gradient(a).dot(normalized_gradient(v))
    physical = terms(2 + z, a, v)[0]
    assert simplify(pairing - physical) == 0
    assert rectangle(physical) == Rational(9376, 17325)
    print("PASS exterior energy space: nonzero axis amplitude and exact polarized L² pairing")


if __name__ == "__main__":
    check()
