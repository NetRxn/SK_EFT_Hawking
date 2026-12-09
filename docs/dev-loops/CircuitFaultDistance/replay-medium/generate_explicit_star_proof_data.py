"""Rebuild typed X/Z star-certificate data from the exact signature-pool receipts."""
from collections import defaultdict
from pathlib import Path
import sys

ROOT = Path(sys.argv[1])
OUT = Path(sys.argv[2])


def read_pool(path):
    pool = {(0, 0)}
    for line in path.read_text().splitlines():
        observable, _, *limbs = map(int, line.split())
        assert len(limbs) == 12
        pool.add((sum(limb << (64 * i) for i, limb in enumerate(limbs)), observable))
    assert len(pool) == 14731
    return sorted(pool)


def support(mask):
    while mask:
        flag = mask & -mask
        yield flag.bit_length() - 1
        mask ^= flag


def projection(mask, coeffs):
    value = 0
    for bit, coefficient in coeffs:
        if (mask >> bit) & 1:
            value ^= coefficient
    return value


def solve(leaves):
    pivots = {}
    for mask, value in leaves:
        while mask:
            largest = mask.bit_length() - 1
            if largest not in pivots:
                pivots[largest] = mask, value
                break
            lower_mask, lower_value = pivots[largest]
            mask ^= lower_mask
            value ^= lower_value
        assert mask or value == 0
    coefficients = []
    for bit, (mask, value) in sorted(pivots.items()):
        coefficient = value ^ projection(mask, coefficients)
        if coefficient:
            coefficients.append((bit, coefficient))
    return coefficients


def expression(offset=0, step=1):
    if step == 1024:
        return f"(.leaf bucket{offset})" if offset < 750 else "(.leaf [])"
    even = expression(offset, 2 * step)
    odd = expression(offset + step, 2 * step)
    return f"(.branch {even} {odd})"


def generate(basis):
    pool = read_pool(ROOT / f"{basis}.txt")
    by_anchor = defaultdict(list)
    for d, o in pool:
        if d:
            by_anchor[next(support(d))].append((d, o))
    buckets = [[] for _ in range(750)]
    for hub, observable in pool:
        bits = list(support(hub))
        leaves = [(d, o) for bit in bits for d, o in by_anchor[bit] if d & hub == d]
        coefficients = solve(leaves)
        assert projection(hub, coefficients) == observable
        assert all(projection(d, coefficients) == o for d, o in leaves)
        buckets[bits[0] if bits else 0].append((hub, observable, coefficients, bits))

    namespace = f"Medium{basis.upper()}StaticLinearStar"
    target = OUT / f"Medium{basis.upper()}ExplicitStarData.lean"
    with target.open("w") as f:
        f.write("import CircuitFaultExplicitLinearStarReplay\n")
        f.write("open SKEFTHawking.FaultTolerance.CircuitFaultDistance\n")
        f.write(f"namespace {namespace}\n")
        for index, rows in enumerate(buckets):
            f.write(f"private def bucket{index}: List HubRow := [\n")
            for d, o, coefficients, bits in rows:
                coeffs = ", ".join(f"({i}, {v})" for i, v in coefficients)
                addresses = ", ".join(map(str, bits))
                f.write(f"  (⟨{d}, {o}⟩, [{coeffs}], [{addresses}]),\n")
            f.write("]\n")
        f.write(f"def buckets : StaticStarIndex := {expression()}\n")
        f.write(f"end {namespace}\n")


for basis in ("x", "z"):
    generate(basis)
