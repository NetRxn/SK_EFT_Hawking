"""Replay the signed spatial change of coordinates for public #249.

Use the two frozen sparse input files from spatial_matching.py. Run

    uv run python -m scripts.research.spatial_gauge "$tmp"

Add --emit x or --emit z to print a Lean list of seeds for the
CircuitFaultDistance namespace. Detectors use the spatial layout of #812.
Observable labels are unsheared.

CircuitFaultSpatialGauge.lean proves transport for any seeds. Here we check
which concrete pools the two tables regenerate. The comparison with the
source-derived text is executable evidence only. This does not check the
pair lookup, source admission or circuit distance.

Construction of the witness
---------------------------
Eliminating the signed rows as in transport_rank and setting free columns
to zero gives F(d,o) = (R d, Q d XOR L o). Only its restriction to the
generator span must have period dividing 15. Simply using this extension
as an order-15 map everywhere would be incorrect.

On 750+10 bits, write F^15(d,0) = (d,H d). Here L^15 = I. Since F and
F^15 commute, H R = L H. Replacing Q with Q' = Q XOR L H leaves the
generator action unchanged (H vanishes there). Each of the 15 correction
terms in the new fifteenth power contributes H, cancelling the old H.
In each detector lane set G(e_0) = 0 and propagate
G(e_{t+1}) = Q'(e_t) XOR L G(e_t). The vanishing residual ensures that
the recurrence wraps. Only six lanes per basis need nonzero columns.

Verification needs none of the elimination choices. Apply the shear
(d,o) -> (d,o XOR G d), rotate by (R,L), and undo the shear. Compare
all signed outputs against the pinned pools, including the wrap step.
"""

import argparse
import hashlib
from pathlib import Path

from scripts.research.spatial_matching import MASK, orbits, read_pool, rotate


# Columns are in increasing bit order. Each active lane has the same table.
LOGICAL = {
    "x": (23, 25, 10, 31, 16, 864, 448, 576, 704, 832),
    "z": (15, 5, 6, 11, 17, 32, 576, 896, 704, 864),
}
LANES = {
    "x": (8, 17, 27, 37, 47, 49),
    "z": (8, 18, 28, 38, 48, 49),
}
GAUGE = {
    "x": (0, 9, 0, 31, 0, 17, 11, 20, 17, 10, 31, 30, 10, 2, 6),
    "z": (0, 870, 0, 106, 0, 264, 80, 78, 549, 632, 582, 100, 768, 286, 315),
}


def project(columns, bits):
    result = 0
    for i, column in enumerate(columns):
        if bits & (1 << i):
            result ^= column
    return result


def gauge(basis, d):
    combined = 0
    for lane in LANES[basis]:
        combined ^= (d >> (15 * lane)) & 32767
    return project(GAUGE[basis], combined)


def step(basis, d, o):
    shifted = rotate(d)
    label = project(LOGICAL[basis], o ^ gauge(basis, d))
    return shifted, label ^ gauge(basis, shifted)


def recover_seeds(basis, pool):
    """Generate all signed orbits from minima, rejecting even one label error."""
    if pool.get(0) != 0 or any(not (0 <= d <= MASK and 0 <= o < 1024)
                               for d, o in pool.items()):
        raise ValueError("invalid signed pool")
    seeds = [(orbit[0], pool[orbit[0]]) for orbit in orbits(pool)]
    generated = {0: 0}
    for seed in seeds:
        d, o = seed
        for _ in range(15):
            if d in generated:
                raise ValueError("duplicate orbit output")
            generated[d] = o
            d, o = step(basis, d, o)
        if (d, o) != seed:
            raise ValueError("signed orbit did not close")
    if generated != pool:
        raise ValueError("signed orbit reconstruction differs from input")
    return seeds


def lean_seeds(seeds):
    """Emit short chunks to avoid a deeply nested list literal."""
    chunks = []
    for start in range(0, len(seeds), 32):
        rows = [f"⟨{d:#x}, {o}⟩" for d, o in seeds[start:start + 32]]
        chunks.append("[\n    " + ",\n    ".join(rows) + "]")
    return "([\n  " + ",\n  ".join(chunks) + "] : List (List Signature)).flatten"


def main():
    parser = argparse.ArgumentParser(description="Replay signed spatial transport")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--emit", choices=("x", "z"), help="print the selected Lean seed list")
    args = parser.parse_args()
    for basis in ([args.emit] if args.emit else ["x", "z"]):
        pool = read_pool(args.directory / f"{basis}.txt", basis)
        seeds = recover_seeds(basis, pool)
        rendered = lean_seeds(seeds) + "\n"
        if args.emit:
            print(rendered, end="")
        else:
            digest = hashlib.sha256(rendered.encode()).hexdigest()
            changed = sum(pool[rotate(d)] != o for d, o in pool.items())
            print(basis, f"seeds={len(seeds)} rows={len(pool)} changed={changed} sha256={digest}")


if __name__ == "__main__":
    main()
