"""Exact one-defect certificate for the two-load D11 receiver."""

from math import sqrt

from sympy import I, Rational, eye

from replay import (
    REFERENCE_IMPEDANCE,
    adjacent_product_squared,
    amplitude_squared,
    modulus_interval,
    pair_cross_ratio_squared,
    source_admittance,
)


NODES = 18
OMEGA = 2_550_000
MONITOR_IMPEDANCE = 2500
DEFECT_LIMIT = Rational(1, 10**8)  # Siemens
ENDPOINT_RELATIVE_LIMIT = Rational(3, 1000)
ADJACENT_RELATIVE_LIMIT = Rational(1, 2000)
ADJACENT_MEASUREMENT_ERROR = Rational(5, 10**5)
ADJACENT_DEFECT_LIMIT = Rational(21, 10**8)
FIFTY_OHM_RESIDUAL_LIMIT = Rational(1, 10**8)
REFLECTION_RESIDUAL_LIMIT = Rational(2, 10**6)

ENDPOINTS = ((0, NODES - 1), (NODES - 1, 0))
ADJACENT = tuple(
    pair for edge in range(NODES - 1) for pair in ((edge, edge + 1), (edge + 1, edge))
)
FIFTY_OHM_MONITORS = ((0, 17), (0, 12), (2, 14), (4, 16), (0, 15), (2, 17), (5, 16))


def loaded_inverse(admittance, load):
    return (eye(admittance.rows) + load * admittance).inv(method="DM")


def transfer_bounds(matrix, i, j, bridge):
    """Bound the entries of M u and v^T M, and the return term v^T M u."""
    if bridge:
        column = matrix.col(i) - matrix.col(j)
        row = matrix.row(i) - matrix.row(j)
        return_term = column[i] - column[j]
    else:
        column = matrix.col(i)
        row = matrix.row(j)
        return_term = column[j]
    return (
        tuple(modulus_interval(entry) for entry in column),
        tuple(modulus_interval(entry) for entry in row),
        modulus_interval(return_term)[1],
    )


def endpoint_strength(impedance, transfer):
    """Sufficient strength cap for the relative error at both open endpoints."""
    column, row, return_upper = transfer
    allowances = []
    for a, b in ENDPOINTS:
        target = ENDPOINT_RELATIVE_LIMIT * modulus_interval(impedance[a, b])[0]
        assert target > 0
        allowances.append(target / (column[a][1] * row[b][1] + target * return_upper))
    return min(allowances)


def residual_allowance(transfer, load, safe_strength, a, b):
    """A true residual at most this value certifies the open strength cap."""
    column, row, return_upper = transfer
    return (
        2 * load * safe_strength * column[a][0] * row[b][0]
        / (1 + load * safe_strength * return_upper)
    )


def certify_family(impedance, low, high, bridge):
    pairs = [
        (i, j)
        for i in range(NODES)
        for j in range(NODES)
        if abs(i - j) > 1 and (not bridge or i < j)
    ]
    tight_limits = []
    max_adjacent_shift = 0
    for i, j in pairs:
        open_transfer = transfer_bounds(impedance, i, j, bridge)
        low_transfer = transfer_bounds(low, i, j, bridge)
        high_transfer = transfer_bounds(high, i, j, bridge)
        assert DEFECT_LIMIT * open_transfer[2] < 1
        assert REFERENCE_IMPEDANCE * DEFECT_LIMIT * low_transfer[2] < 1
        assert MONITOR_IMPEDANCE * DEFECT_LIMIT * high_transfer[2] < 1

        column, row, return_upper = low_transfer
        scale = 2 * REFERENCE_IMPEDANCE * DEFECT_LIMIT / (
            1 - REFERENCE_IMPEDANCE * DEFECT_LIMIT * return_upper
        )
        max_adjacent_shift = max(
            max_adjacent_shift, *(scale * column[a][1] * row[b][1] for a, b in ADJACENT)
        )

        strength = endpoint_strength(impedance, open_transfer)
        if strength < DEFECT_LIMIT:
            low_allowance = max(
                residual_allowance(low_transfer, REFERENCE_IMPEDANCE, strength, a, b)
                for a, b in FIFTY_OHM_MONITORS
            )
            assert low_allowance > FIFTY_OHM_RESIDUAL_LIMIT
            high_allowance = residual_allowance(high_transfer, MONITOR_IMPEDANCE, strength, 0, 0)
            assert high_allowance > REFLECTION_RESIDUAL_LIMIT
            tight_limits.append(high_allowance)

    assert (len(pairs), len(tight_limits)) == ((136, 12) if bridge else (272, 12))
    assert max_adjacent_shift < ADJACENT_DEFECT_LIMIT
    assert min(tight_limits) > Rational(249, 10**8)
    return len(pairs), len(tight_limits), min(tight_limits), max_adjacent_shift


def verify_controls(admittance, low, high, nominal_ratio_squared):
    """Reinvert the two matched perturbations and check their measured residuals."""
    basis = eye(NODES)
    for name, bridge in (("directed", False), ("bridge", True)):
        left, right = basis.col(0), basis.row(15)
        strength = I * DEFECT_LIMIT
        if bridge:
            left -= basis.col(15)
            right = left.T
            strength = -strength
        changed = admittance + strength * left * right
        low_changed = loaded_inverse(changed, REFERENCE_IMPEDANCE)
        high_changed = loaded_inverse(changed, MONITOR_IMPEDANCE)
        open_changed = changed.inv(method="DM")

        def max_low_residual_squared(entries):
            return max(amplitude_squared(2 * (low_changed[a, b] - low[a, b])) for a, b in entries)

        adjacent_shift = max_low_residual_squared(ADJACENT)
        endpoint_shift = max_low_residual_squared(ENDPOINTS)
        low_guard = max_low_residual_squared(FIFTY_OHM_MONITORS)
        high_guard = amplitude_squared(2 * (high_changed[0, 0] - high[0, 0]))
        actual = pair_cross_ratio_squared(open_changed, open_changed.T, 0, NODES - 1)
        ratio = actual / nominal_ratio_squared

        assert adjacent_shift < ADJACENT_MEASUREMENT_ERROR**2
        if bridge:
            assert endpoint_shift > FIFTY_OHM_RESIDUAL_LIMIT**2
        else:
            assert max(adjacent_shift, endpoint_shift) < FIFTY_OHM_RESIDUAL_LIMIT**2
        assert low_guard > FIFTY_OHM_RESIDUAL_LIMIT**2
        assert high_guard > REFLECTION_RESIDUAL_LIMIT**2
        assert Rational(113, 100)**2 < ratio < Rational(114, 100)**2

        print(
            f"{name} control: adjacent {sqrt(float(adjacent_shift)):.10g}, "
            f"endpoint {sqrt(float(endpoint_shift)):.10g}, "
            f"50-ohm guard {sqrt(float(low_guard)):.10g}, "
            f"true/nominal {sqrt(float(ratio)):.10g}, high-load residual {sqrt(float(high_guard)):.10g}"
        )


def verify():
    admittance, direction = source_admittance(NODES, OMEGA)
    impedance = admittance.inv(method="DM")
    low = loaded_inverse(admittance, REFERENCE_IMPEDANCE)
    high = loaded_inverse(admittance, MONITOR_IMPEDANCE)
    identity = eye(NODES)
    scattering = 2 * low - identity
    nominal_ratio_squared = direction**4
    assert pair_cross_ratio_squared(impedance, impedance.T, 0, NODES - 1) == nominal_ratio_squared
    assert adjacent_product_squared(scattering, scattering.T) == nominal_ratio_squared

    min_adjacent = min(modulus_interval(scattering[a, b])[0] for a, b in ADJACENT)
    assert ADJACENT_DEFECT_LIMIT + ADJACENT_MEASUREMENT_ERROR < ADJACENT_RELATIVE_LIMIT * min_adjacent
    factor = ((1 + ADJACENT_RELATIVE_LIMIT) / (1 - ADJACENT_RELATIVE_LIMIT)) ** len(ADJACENT)
    factor *= ((1 + ENDPOINT_RELATIVE_LIMIT) / (1 - ENDPOINT_RELATIVE_LIMIT)) ** len(ENDPOINTS)
    assert 1 / factor > Rational(19, 20) and factor < Rational(21, 20)

    for label, bridge in (("directed", False), ("bridge", True)):
        count, tight, residual, adjacent = certify_family(impedance, low, high, bridge)
        print(
            f"{label} {count} ({tight} tight): "
            f"reflection allowance lower bound ~{float(residual):.10g}, "
            f"adjacent shift upper bound ~{float(adjacent):.10g}"
        )

    print(f"nominal 2500-ohm |S_00| ~{float(modulus_interval(2 * high[0, 0] - 1)[0]):.10g}")
    print(f"measured adjacent product / true open ratio [{float(1 / factor):.10g}, {float(factor):.10g}]")
    print(f"{2 * len(ADJACENT)} adjacent + 2 reflections = {2 * len(ADJACENT) + 2}")
    verify_controls(admittance, low, high, nominal_ratio_squared)


if __name__ == "__main__":
    verify()
