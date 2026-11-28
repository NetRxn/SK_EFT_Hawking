"""Exact Gaussian-rational checks for two circuit-scale endpoint fixtures."""

from math import isqrt, prod, sqrt

from sympy import I, Rational, eye, im, re
from sympy.polys.domains import QQ_I


REFERENCE_IMPEDANCE = 50
SHUNT = Rational(1, 20_000)
INDUCTANCE = Rational(47, 10**6)
C0, C1, C2, C3, C4 = (
    Rational(value, 10**12) for value in (470, 470, 1000, 680, 680)
)
RAW_FLOOR = Rational(1, 10**8)
PORT_RELATIVE_LIMIT = Rational(1, 20)


def source_admittance(nodes, omega):
    """Positive sector of the ideal balanced circuit, oriented from first to last."""
    diagonal = SHUNT - I * omega * (C0 + C1 + C2 + C3 + C4 - 1 / (omega**2 * INDUCTANCE))
    matrix = diagonal * eye(nodes)
    expected_ratio = Rational(1)
    for node in range(nodes - 1):
        weak, active_increment = (C1, C3) if node % 2 == 0 else (C2, C4)
        strong = weak + active_increment
        matrix[node + 1, node] = I * omega * strong
        matrix[node, node + 1] = I * omega * weak
        expected_ratio *= strong / weak
    return matrix, expected_ratio


def amplitude_squared(value):
    return re(value)**2 + im(value)**2


def modulus_interval(value):
    """Bound a modulus by adjacent dyadics using integer square root."""
    scale = 1 << 150
    scaled_square = amplitude_squared(value) * scale**2
    lower = isqrt(int(scaled_square))
    return Rational(lower, scale), Rational(lower + 1, scale)


def inversion_allowance(transform, impedance):
    rows = [sum(modulus_interval(x)[1] for x in row) for row in transform.tolist()]
    columns = [sum(modulus_interval(x)[1] for x in column) for column in transform.T.tolist()]
    total = sum(rows)
    assert total == sum(columns)
    last = transform.rows - 1
    caps = []
    for i, j in ((last, 0), (0, last)):
        target = PORT_RELATIVE_LIMIT * modulus_interval(impedance[i, j])[0]
        assert target > 0
        caps.append(
            target / (2 * REFERENCE_IMPEDANCE * rows[i] * columns[j] + target * total)
        )
    return min(caps)


def scattering_matrix(admittance):
    unit = eye(admittance.rows)
    return 2 * (unit + REFERENCE_IMPEDANCE * admittance).inv(method="DM") - unit


def pair_cross_ratio_squared(first, second, left, right):
    numerator = amplitude_squared(first[right, left]) * amplitude_squared(second[left, right])
    denominator = amplitude_squared(first[left, right]) * amplitude_squared(second[right, left])
    assert denominator > 0
    return numerator / denominator


def adjacent_product_squared(first, second):
    return prod(pair_cross_ratio_squared(first, second, i, i + 1)
                for i in range(first.rows - 1))


def correlated_error_witness(transform, impedance, epsilon):
    """Construct an allowed rank-one additive scattering error."""
    nodes = transform.rows
    p = [[QQ_I.from_sympy(value) for value in row] for row in transform.tolist()]
    original = QQ_I.from_sympy(impedance[0, nodes - 1])

    def aligned(value):
        upper = QQ_I.from_sympy(modulus_interval(QQ_I.to_sympy(value))[1]).x
        return QQ_I(value.x / upper, -value.y / upper)

    # Entrywise rounding makes every coefficient of the rank-one error
    # have modulus at most one, including the global phase.
    a = tuple(aligned(value) for value in p[0])
    b = tuple(aligned(row[-1]) for row in p)
    phase = aligned(QQ_I(original.x, -original.y))
    error_scalar = QQ_I.from_sympy(epsilon) * phase

    def dot(xs, ys):
        return sum((x * y for x, y in zip(xs, ys)), QQ_I.zero)

    pa = tuple(dot(row, a) for row in p)
    bp = dot(b, tuple(row[-1] for row in p))
    denominator = QQ_I.one - error_scalar * dot(b, pa)
    assert denominator != QQ_I.zero
    delta = 2 * REFERENCE_IMPEDANCE * error_scalar * pa[0] * bp / denominator
    changed = original + delta
    return amplitude_squared(QQ_I.to_sympy(changed)) / amplitude_squared(QQ_I.to_sympy(original))


def evaluate(nodes, omega):
    y, direction = source_admittance(nodes, omega)
    unit = eye(nodes)
    z = y.inv(method="DM")
    scattering = scattering_matrix(y)
    transform = (unit + z / REFERENCE_IMPEDANCE) / 2
    assert z == 2 * REFERENCE_IMPEDANCE * transform - REFERENCE_IMPEDANCE * unit

    last = nodes - 1
    q = direction**2
    for observation in (scattering, z):
        assert pair_cross_ratio_squared(observation, observation.T, 0, last) == q**2
        assert pair_cross_ratio_squared(observation, observation, 0, last) == 1
    weak_raw_clears_floor = amplitude_squared(scattering[0, last]) > RAW_FLOOR**2
    strong_raw_clears_floor = amplitude_squared(scattering[last, 0]) > RAW_FLOOR**2
    cap = inversion_allowance(transform, z)
    partner_cap = inversion_allowance(transform.T, z.T)
    assert partner_cap == cap

    print(f"nodes {nodes} angular frequency {omega} rad/s")
    print(f"dimensionless ideal mirrored cross ratio {float(q):.9g}")
    print("raw weakest/strongest |S|", *(f"{float(abs(scattering[i, j])):.10g}"
           for i, j in ((0, last), (last, 0))))
    print("reconstructed weakest/strongest |Z| in ohms", *(f"{float(abs(z[i, j])):.10g}"
           for i, j in ((0, last), (last, 0))))
    print(f"weak/strong raw endpoints clear frozen floor: {weak_raw_clears_floor}, {strong_raw_clears_floor}")
    print(f"full S per-entry sufficient error cap for 5% endpoint accuracy: {float(cap):.10g}")
    budgets = tuple(bool(Rational(1, 10**power) <= cap) for power in (7, 6, 5))
    print("10^-7, 10^-6, 10^-5 admitted:", budgets)
    low = q * (1 - PORT_RELATIVE_LIMIT)**2 / (1 + PORT_RELATIVE_LIMIT)**2
    high = q * (1 + PORT_RELATIVE_LIMIT)**2 / (1 - PORT_RELATIVE_LIMIT)**2
    print(f"mirrored cross-ratio enclosure at the cap [{float(low):.9g}, {float(high):.9g}]")
    print("same-orientation control enclosure [", Rational(19, 21)**2, ",", Rational(21, 19)**2, "]")

    if nodes == 8:
        assert weak_raw_clears_floor and strong_raw_clears_floor
        assert budgets == (True, True, True)
    else:
        assert not weak_raw_clears_floor and not strong_raw_clears_floor
        assert budgets == (True, False, False)
        for epsilon in (Rational(1, 10**6), Rational(1, 10**5)):
            altered = correlated_error_witness(transform, z, epsilon)
            assert altered > (1 + PORT_RELATIVE_LIMIT)**2
            print(f"rank-one scattering error {float(epsilon):.0e} changes weakest "
                  f"impedance amplitude by {sqrt(float(altered)) - 1:.8%}")
        adjacent_comparison(y, scattering, q**2)


def adjacent_comparison(admittance, scattering, ideal_ratio_squared):
    nodes = scattering.rows
    last = nodes - 1
    assert adjacent_product_squared(scattering, scattering.T) == ideal_ratio_squared
    assert adjacent_product_squared(scattering, scattering) == 1
    min_local = min(
        modulus_interval(scattering[i, j])[0]
        for edge in range(last)
        for i, j in ((edge + 1, edge), (edge, edge + 1))
    )
    port_limit = Rational(1, 2000)
    product_factor = ((1 + port_limit) / (1 - port_limit))**(2 * last)
    assert 1 / product_factor > Rational(19, 20)
    assert product_factor < Rational(21, 20)
    assert min_local * port_limit > Rational(5, 10**5)
    print(f"adjacent raw minimum {float(min_local):.10g}; "
          f"sufficient complex-entry error cap {float(min_local * port_limit):.10g}")
    print(f"adjacent directed entries {4 * last}; complete matrix entries {2 * nodes**2}")

    # Start with the frozen real link perturbations. The two reactive
    # perturbations are a secondary topology stress with the same magnitude.
    changes = [(f"real 1e-{p}", Rational(1, 10**p)) for p in (10, 9, 8)]
    changes.extend((f"imag {sign:+d}e-8", sign * I * Rational(1, 10**8)) for sign in (-1, 1))
    tolerance = Rational(1, 10**12)
    for label, bypass in changes:
        modified = admittance.copy()
        modified[0, last] += bypass
        received = scattering_matrix(modified)
        actual = modified.inv(method="DM")
        local_sq = adjacent_product_squared(received, received.T) / ideal_ratio_squared
        actual_sq = pair_cross_ratio_squared(actual, actual.T, 0, last) / ideal_ratio_squared
        assert (1 - tolerance)**2 < local_sq < (1 + tolerance)**2
        seam_monitor = amplitude_squared(received[0, last])
        if im(bypass) != 0:
            assert actual_sq < Rational(19, 20)**2 or actual_sq > Rational(21, 20)**2
            adjacent_change = max(
                amplitude_squared(received[i, j] - scattering[i, j])
                for edge in range(last)
                for i, j in ((edge + 1, edge), (edge, edge + 1))
            )
            assert adjacent_change < Rational(7, 10**19)**2
            assert seam_monitor > RAW_FLOOR**2
        if bypass == Rational(1, 10**10):
            assert seam_monitor < RAW_FLOOR**2
        print(f"unmodeled {label} S: local/ideal {sqrt(float(local_sq)):.12g}; "
              f"true endpoint/ideal {sqrt(float(actual_sq)):.12g}; "
              f"raw seam amplitude {sqrt(float(seam_monitor)):.9g}")


def verify_winding():
    # In article orientation the upper factor has negative angular direction
    # and the lower one has positive angular direction. The wiring is
    # transposed for the positive endpoint-readout sector used here.
    assert C1 + C3 != C2 and C1 != C2 + C4
    article = int(bool(C2 + C4 > C1)) - int(bool(C2 > C1 + C3))
    assert article == 1
    print("clean periodic winding pair at the centered point gap:", -article, article)


if __name__ == "__main__":
    verify_winding()
    evaluate(8, 2_450_000)
    evaluate(18, 2_550_000)
