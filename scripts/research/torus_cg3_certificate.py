"""Bound stored DOLFIN CG3 torus fields and their static Maxwell load on an affine mesh.

Usage: uv run --extra hdf5 python scripts/research/torus_cg3_certificate.py FILE.h5
       --charge 1/10 [--sha256 HEX]
Requires the optional hdf5 extra and numpy. Input coordinates and FE coefficients
are treated as their exact binary64 values. The source is mirrored across z=0 and extended by zero off
the resulting mesh. The metric enclosure applies on the mesh alone.
Pass --r75-kinetic-law to also enclose the archived two-stream constitutive
integral evaluated on the frozen metric, per unit of normalization |C|.
"""

import argparse
import hashlib
import json
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from math import exp, factorial, lcm, prod

import h5py
import numpy as np


# Barycentric coordinates multiplied by 3, in serial DOLFIN's local P3 order.
NODES = ((3, 0, 0), (0, 3, 0), (0, 0, 3),
         (0, 2, 1), (0, 1, 2), (2, 0, 1), (1, 0, 2),
         (2, 1, 0), (1, 2, 0), (1, 1, 1))
PRECISION = 40
LOWER = Context(prec=PRECISION, rounding=ROUND_FLOOR)
UPPER = Context(prec=PRECISION, rounding=ROUND_CEILING)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bernstein_transform():
    """Invert nodal evaluation in exact arithmetic and check every basis vector."""
    evaluate = []
    for node in NODES:
        row = []
        for powers in NODES:
            multinomial = factorial(3) // prod(factorial(n) for n in powers)
            row.append(Fraction(multinomial * prod(x**n for x, n in zip(node, powers)), 27))
        evaluate.append(row)
    size = len(NODES)
    identity = [[Fraction(i == j) for j in range(size)] for i in range(size)]
    augmented = [a + b for a, b in zip(evaluate, identity)]
    for i in range(size):
        pivot = next(j for j in range(i, size) if augmented[j][i])
        augmented[i], augmented[pivot] = augmented[pivot], augmented[i]
        augmented[i] = [x / augmented[i][i] for x in augmented[i]]
        for j in range(size):
            if j != i:
                factor = augmented[j][i]
                augmented[j] = [x - factor*y for x, y in zip(augmented[j], augmented[i])]
    inverse = np.array([row[size:] for row in augmented], dtype=object)
    require(np.array_equal(np.array(evaluate, dtype=object) @ inverse, identity),
            "invalid Bernstein transform")
    denominator = lcm(*(x.denominator for x in inverse.flat))
    return np.array([[int(x * denominator) for x in row] for row in inverse], dtype=object), denominator


def exact_binary64(array):
    """Return Python integers over one common power-of-two denominator."""
    require(array.dtype.kind == "f" and array.dtype.itemsize == 8, "expected binary64 data")
    require(np.isfinite(array).all(), "non-finite input")
    ratios = [float(x).as_integer_ratio() for x in array.flat]
    denominator = max(d for _, d in ratios)
    values = [n * (denominator // d) for n, d in ratios]
    return np.array(values, dtype=object).reshape(array.shape), denominator


def decimal_bound(x, context):
    return context.divide(Decimal(x.numerator), Decimal(x.denominator))


def exp_bound(x, upper):
    """Use monotonicity and the adjacent decimal outside the correctly rounded exp."""
    context = UPPER if upper else LOWER
    arg = decimal_bound(x, context)
    value = context.exp(arg)  # decimal.exp is correctly rounded, nearest even.
    adjacent = context.next_plus(value) if upper else context.next_minus(value)
    return Fraction(adjacent)


def report_bound(x, upper):
    return str(decimal_bound(x, Context(prec=13, rounding=ROUND_CEILING if upper else ROUND_FLOOR)))


def check_dofs(topology, dofs, n):
    """Check the bijection between global DOFs and combinatorial barycentric nodes."""
    coordinate_keys = {}
    for vertices, row in zip(topology.tolist(), dofs.tolist()):
        for dof, weights in zip(row, NODES):
            key = tuple(sorted(v for v, count in zip(vertices, weights) for _ in range(count)))
            require(coordinate_keys.setdefault(dof, key) == key, "inconsistent shared DOF")
    require(len(coordinate_keys) == len(set(coordinate_keys.values())) == n, "incomplete DOF bijection")


def field_data(h5, name, mesh_ids, topology, known_dofs, transform, transform_den):
    group = h5[name]
    require(group.attrs["signature"] == b"FiniteElement('Lagrange', triangle, 3)", "expected scalar CG3")
    cells = group["cells"][:]
    require(np.array_equal(np.sort(cells), np.sort(mesh_ids)), "field/mesh cell IDs differ")
    offsets = group["x_cell_dofs"][:]
    require(np.array_equal(offsets, np.arange(len(cells) + 1) * 10), "expected ten local DOFs")
    raw = group["cell_dofs"][:]
    require(raw.shape == (10 * len(cells),) and raw.dtype.kind in "iu", "invalid DOF map")
    dofs = raw.reshape(-1, 10)[np.argsort(cells)[np.searchsorted(np.sort(cells), mesh_ids)]]
    nodal = group["vector_0"][:]
    require(nodal.ndim == 1 and dofs.min() >= 0 and dofs.max() < len(nodal), "invalid field indices")
    if known_dofs is None or not np.array_equal(known_dofs, dofs):
        check_dofs(topology, dofs, len(nodal))
    else:
        require(len(nodal) == dofs.max() + 1, "extra unreferenced DOF")
    integers, denominator = exact_binary64(nodal)
    controls = integers[dofs] @ transform.T
    return controls, denominator * transform_den, dofs, nodal


def sqrt_upper(x):
    if not x:
        return Fraction(0)
    return Fraction(UPPER.next_plus(UPPER.sqrt(decimal_bound(x, UPPER))))


def cell_hull(triangles, denominator):
    if not len(triangles):
        return None
    return [[report_bound(Fraction(triangles[:, :, j].min(), denominator), False),
             report_bound(Fraction(triangles[:, :, j].max(), denominator), True)] for j in range(2)]


def kinetic_certificate(ranges, triangle, geo_den, twice_area, charge):
    """Enclose the two continuous momentum integrals defined by the R75 source law.

    The energy cut gives |t| <= P=sqrt((E0/N_min)^2-1). In each stream
    S*t ± q*r²*A must exceed L0=1. For the norm bound use ∫_{-P}^P |t|dt=P²,
    d <= E0/N_min-1, and |1+η|+|1−η|=2 for the archived η=0.9.
    """
    energy = Fraction.from_float(0.925)
    xp, xq, xd = ranges["X"]
    _, bq, bd = ranges["B"]
    ap, aq, ad = ranges["A"]
    _, xm_max, xmd = ranges["X+2M"]
    energy_excluded = angular_excluded = 0
    possible = []
    reflected_sq = Fraction(0)
    min_collar_lapse = None
    collar_cells = 0
    # On each convex triangle the maximum squared distance is attained at a vertex.
    sphere_sq = (triangle[:, :, 0]**2 + triangle[:, :, 1]**2).max(axis=1)
    for i in range(len(triangle)):
        n = exp_bound(Fraction(xp[i], xd), False)
        if sphere_sq[i] >= (20 * geo_den)**2:
            min_collar_lapse = n if min_collar_lapse is None else min(min_collar_lapse, n)
            collar_cells += 1
        if n >= energy:
            energy_excluded += 1
            continue
        r = Fraction(max(triangle[i, :, 0]), geo_den)
        b = Fraction(bq[i], bd)
        a = Fraction(max(abs(ap[i]), abs(aq[i])), ad)
        shift = abs(charge) * r**2 * a
        s_max = r*b/n
        p_sq = (energy/n)**2 - 1
        gap = 1 - shift
        if gap >= 0 and s_max**2 * p_sq <= gap**2:
            angular_excluded += 1
            continue
        possible.append(i)
        if charge:
            gate = max(Fraction(0), s_max * sqrt_upper(p_sq) - gap)
            d = energy/n - 1
            n_hi = exp_bound(Fraction(xq[i], xd), True)
            j = 2 * Fraction(22, 7) * n_hi * p_sq * d**2 * gate
            e2 = exp_bound(Fraction(2 * xm_max[i], xmd), True)
            term = Fraction(twice_area[i], geo_den**2) * r**3 * e2 * j**2
            # Round each nonnegative upper estimate up before summing exactly.
            # This keeps denominators bounded across independent cell divisions.
            reflected_sq += Fraction(decimal_bound(term, UPPER))
    reflected_sq *= (4 * Fraction(22, 7) * charge)**2
    hull = cell_hull(triangle[possible], geo_den)
    return {
        "E0_binary64": str(energy), "L0": "1", "eta_binary64": str(Fraction.from_float(.9)),
        "energy_excluded_cells": energy_excluded, "additional_angular_excluded_cells": angular_excluded,
        "possibly_active_cells": len(possible), "possible_cell_hull_r_z": hull,
        "possible_cell_spherical_radius_upper": (
            report_bound(sqrt_upper(Fraction(max(sphere_sq[possible]), geo_den**2)), True) if possible else None),
        "rho_ge_20_collar_cover_cells": collar_cells, "rho_ge_20_collar_lapse_lower": (
            report_bound(min_collar_lapse, False) if collar_cells else None),
        "reflected_zero_extended_dual_norm_upper_per_abs_C": report_bound(sqrt_upper(reflected_sq), True),
    }


def center_field_bounds(center):
    exact = {name: Fraction(value) for name, value in center.items()}
    amplitude = 2 * exact["A"] / exact["B"]
    exponent = exact["X"] - exact["M"]
    endpoints = [amplitude * exp_bound(exponent, upper) for upper in (False, True)]
    return [report_bound(min(endpoints), False), report_bound(max(endpoints), True)]


def certify(h5, charge, r75_kinetic_law=False):
    topology = h5["mesh/topology"][:]
    mesh_ids = h5["mesh/cell_indices"][:]
    vertices, geo_den = exact_binary64(h5["mesh/coordinates"][:])
    require(topology.ndim == 2 and topology.shape[1] == 3 and topology.dtype.kind in "iu"
            and vertices.shape[1:] == (2,), "expected affine triangular plane mesh")
    require(topology.min() >= 0 and topology.max() < len(vertices), "invalid mesh vertex ID")
    require(mesh_ids.dtype.kind in "iu" and mesh_ids.shape == (len(topology),)
            and len(np.unique(mesh_ids)) == len(topology), "invalid mesh cell IDs")
    require(np.min(vertices) >= 0, "expected positive r and z on the stored quarter mesh")
    transform, transform_den = bernstein_transform()
    fields = {}
    known_dofs = None
    center = {}
    origin = np.flatnonzero(np.all(vertices == 0, axis=1))
    require(len(origin) == 1, "expected one origin vertex")
    origin_cells, origin_corners = np.where(topology == origin[0])
    require(len(origin_cells) > 0, "unreferenced origin")
    for name in ("X", "B", "M", "j", "A"):
        controls, den, dofs, nodal = field_data(h5, name, mesh_ids, topology, known_dofs,
                                               transform, transform_den)
        fields[name] = controls, den
        known_dofs = dofs
        center[name] = float(nodal[dofs[origin_cells[0], origin_corners[0]]])
    # Preserve correlation between X and M before bounding the cubic X+2M.
    x, xd = fields["X"]
    m, md = fields["M"]
    common = lcm(xd, md)
    fields["X+2M"] = (common // xd) * x + (2 * (common // md)) * m, common
    ranges = {name: (values.min(axis=1), values.max(axis=1), den)
              for name, (values, den) in fields.items()}
    global_bounds = {name: [report_bound(Fraction(min(lo), den), False),
                            report_bound(Fraction(max(hi), den), True)]
                     for name, (lo, hi, den) in ranges.items()}

    xp, xq, xd = ranges["X"]
    bp, bq, bd = ranges["B"]
    jp, jq, jd = ranges["j"]
    _, xm_max, xmd = ranges["X+2M"]
    require(min(bp) > 0, "Bernstein controls do not certify strictly positive B")
    triangle = vertices[topology]
    delta1 = triangle[:, 1] - triangle[:, 0]
    delta2 = triangle[:, 2] - triangle[:, 0]
    twice_area = abs(delta1[:, 0] * delta2[:, 1] - delta1[:, 1] * delta2[:, 0])
    require(min(twice_area) > 0, "degenerate affine cell")
    radial_max = triangle[:, :, 0].max(axis=1)
    lower, upper = None, None
    reflected_norm_sq = Fraction(0)
    current_cells = (jp != 0) | (jq != 0)
    for i in range(len(mesh_ids)):
        k_lo = exp_bound(Fraction(2 * xp[i], xd), False) / Fraction(bq[i], bd)
        k_hi = exp_bound(Fraction(2 * xq[i], xd), True) / Fraction(bp[i], bd)
        lower = k_lo if lower is None else min(lower, k_lo)
        upper = k_hi if upper is None else max(upper, k_hi)
        if current_cells[i] and charge:
            # The reflection factor 2 cancels the triangle-area factor 1/2.
            area_pair = Fraction(twice_area[i], geo_den**2)
            r = Fraction(radial_max[i], geo_den)
            j = Fraction(max(abs(jp[i]), abs(jq[i])), jd)
            squared_exp = exp_bound(Fraction(2 * xm_max[i], xmd), True)
            reflected_norm_sq += area_pair * r**3 * j**2 * squared_exp
    reflected_norm_sq *= (4 * Fraction(22, 7) * charge)**2  # π < 22/7
    norm_upper = report_bound(sqrt_upper(reflected_norm_sq), True)
    result = {
        "charge": str(charge), "cells": len(topology), "dofs": len(nodal),
        "cellwise_bernstein_enclosures": global_bounds, "k_bounds_on_mesh": [
            report_bound(lower, False), report_bound(upper, True)],
        "nonzero_stored_j_polynomial_cells": int(sum(current_cells)),
        "stored_j_cell_hull_r_z": cell_hull(triangle[current_cells], geo_den),
        "reflected_zero_extended_weighted_source_l2_upper": norm_upper,
        "reflected_zero_extended_weighted_source_l2_squared_upper": report_bound(reflected_norm_sq, True),
        "center_field_enclosure": center_field_bounds(center),
        "center_field_float_diagnostic": 2 * center["A"] * exp(center["X"] - center["M"]) / center["B"],
    }
    if r75_kinetic_law:
        result["frozen_R75_two_stream_law"] = kinetic_certificate(ranges, triangle, geo_den, twice_area, charge)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint")
    parser.add_argument("--charge", type=Fraction, required=True, help="exact rational, e.g. 1/10")
    parser.add_argument("--sha256", help="expected SHA-256 of the input file")
    parser.add_argument("--r75-kinetic-law", action="store_true",
                        help="apply the R75 two-stream cutoff law to the input fields")
    args = parser.parse_args()
    with open(args.checkpoint, "rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
        require(args.sha256 is None or digest == args.sha256, "checkpoint SHA-256 mismatch")
        stream.seek(0)
        with h5py.File(stream, "r") as h5:
            result = certify(h5, args.charge, args.r75_kinetic_law)
    print(json.dumps({"sha256": digest, **result}, indent=2))


if __name__ == "__main__":
    main()
