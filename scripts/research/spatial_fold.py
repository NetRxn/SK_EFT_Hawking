"""Check the projected all-pairs alternative for #249 on the pinned #833 inputs.

    uv run python -m scripts.research.spatial_fold INPUTS [--emit x|z]

Use the two raw files from spatial_source.py. With --emit, redirect stdout
to a scratch Lean file. Its blocks check one common answer for every pair
of the listed signed rows. The generator and the packed lookup need no
injectivity or trust assumption. Original forward replay and inclusion
in these lists are separate from pair agreement.

The 180 projected measurement columns repeat exactly. The final data
response is fixed under backwards propagation through the 68-instruction
body. Compare its ordered reconstruction with the complete #833 replay.

Keep four flag lanes XORed across rounds and the total syndrome. In X,
also keep the polynomial remainder of the syndrome in alternating rounds.
The latter separates 90 otherwise conflicting pair keys. Full detector
cancellation implies cancellation of all these linear projections. Pad
a pattern of size at most four with neutral rows, split it into two pairs
and compare their unchanged observable sums.
"""

import argparse
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path

from scripts.research.spatial_gauge import LANES
from scripts.research.spatial_source import (
    action, check_ordered, expand, record_columns, representatives, schedule,
)


# Ordered SHA-256 on sorted unique signed rows, issue #249 comment 8206880820.
PINS = {
    "x": (451, 94501, 40000, "879817050cce490890e75e110f616ecfdc9d58790bb5408b808647c5c3c514e4"),
    "z": (316, 47851, 20480, "b57e0e2f9db17500ae1d8badb384b30891a7bd4291eb30c62a87ab931bd1c0d1"),
}


def fold(detectors, starts, width):
    value = 0
    for lane in starts:
        value ^= detectors >> (15 * lane)
    return value & ((1 << width) - 1)


def projection(basis, detectors):
    starts = [4, 13, 23, 33, 43] if basis == "x" else [0, 9, 19, 29, 39]
    flags = fold(detectors, starts, 60)
    syndrome = fold(detectors, LANES[basis], 15)
    tag = fold(detectors, [17, 37, 49], 15) if basis == "x" else 0
    for k in range(14, 4, -1):
        if tag >> k & 1:
            tag ^= 0b110101 << (k - 5)
    return flags | syndrome << 60 | tag << 75


def template(basis, ops, columns):
    """Check the 68-instruction body and split the projected record responses."""
    data = tuple(range(30))
    reset, error, measure = ("RX", "Z_ERROR", "MX") if basis == "x" else ("R", "X_ERROR", "M")
    if (ops[:2] != [(reset, "", data), (error, "0.001", data)] or
            ops[2:342] != ops[2:70] * 5 or
            ops[342:344] != [("TICK", "", ()), (measure, "0.001", data)] or
            any(g not in ("DETECTOR", "OBSERVABLE_INCLUDE") for g, _, _ in ops[344:])):
        raise ValueError("wrong circuit template")
    if len(columns) != 930 or columns[:900] != columns[:180] * 5:
        raise ValueError("nonperiodic record columns")
    return ops[2:70], columns[:180], columns[900:]


def one_round(basis, body, records, data):
    """Pull the final measurement responses back through one complete round.

    Store one signed projected response per X/Z frame component on each
    physical qubit. A fixed point of this backwards update makes the same
    responses valid at all five copies. No spatial orbit action is used.
    """
    x, z = [0] * 210, [0] * 210
    (z if basis == "x" else x)[:30] = data
    cut = x + z
    cursor = len(records)
    rows = {}

    def pauli(q, digit):
        return (x[q] if digit & 1 else 0) ^ (z[q] if digit & 2 else 0)

    for i in reversed(range(len(body))):
        gate, arg, targets = body[i]
        if gate == "TICK":
            continue
        if gate in ("R", "RX"):
            for q in targets:
                x[q] = z[q] = 0
        elif gate == "CX":
            for j in reversed(range(0, len(targets), 2)):
                u, v = targets[j:j + 2]
                x[u] ^= x[v]
                z[v] ^= z[u]
        elif gate in ("MX", "M"):
            cursor -= len(targets)
            if cursor < 0:
                raise ValueError("too few record columns")
            for j, q in enumerate(targets):
                column = records[cursor + j]
                if arg:
                    rows[i, j, 0] = column
                (z if gate == "MX" else x)[q] ^= column
        elif gate == "DEPOLARIZE2":
            for j in range(0, len(targets), 2):
                u, v = targets[j:j + 2]
                for a in range(1, 16):
                    rows[i, j // 2, a] = pauli(u, a // 4) ^ pauli(v, a % 4)
        elif gate in ("X_ERROR", "Z_ERROR", "DEPOLARIZE1"):
            labels = {"X_ERROR": (1,), "Z_ERROR": (2,), "DEPOLARIZE1": (1, 2, 3)}
            for j, q in enumerate(targets):
                for a in labels[gate]:
                    rows[i, j, a] = pauli(q, a)
        else:
            raise ValueError("unexpected body instruction")
    if cursor or x + z != cut:
        raise ValueError("round cut is not fixed")
    return rows


def fixed_point_inventory(basis, ops):
    def signed(value):
        return (projection(basis, value >> 10) << 10) | (value & 1023)

    body, records, data = template(basis, ops, list(map(signed, record_columns(ops))))
    table = one_round(basis, body, records, data)
    if len(table) != 9180 or not set(data) <= set(table.values()):
        raise ValueError("wrong body coverage")
    # The initial error and final measurement use the same data columns.
    first = 2 if basis == "x" else 1
    result = [((1, q, first), v) for q, v in enumerate(data)]
    block = sorted(table.items())
    for r in range(5):
        result.extend(((2 + 68 * r + i, j, a), v) for (i, j, a), v in block)
    result.extend(((343, q, 0), v) for q, v in enumerate(data))
    return result


def inventory(raw, basis):
    shift = action(basis)
    ops = schedule(raw, basis)
    ordered = expand(representatives(ops, shift), shift)
    check_ordered(ordered, basis)
    fixed = fixed_point_inventory(basis, ops)
    if fixed != [(p, projection(basis, v >> 10) << 10 | (v & 1023)) for p, v in ordered]:
        raise ValueError("fixed point and ordered replay disagree")
    rows = sorted({(v >> 10, v & 1023) for _, v in fixed})
    data = "".join(f"{d:x} {o}\n" for d, o in rows).encode("ascii")
    count, _, _, digest = PINS[basis]
    if len(rows) != count or sha256(data).hexdigest() != digest:
        raise ValueError("wrong projected inventory")
    return rows


def pair_labels(rows):
    if (0, 0) not in rows or any(not 0 <= o < 1024 or d < 0 for d, o in rows):
        raise ValueError("invalid inventory or missing neutral")
    pairs = {}
    for (x, a), (y, b) in combinations_with_replacement(rows, 2):
        if pairs.setdefault(x ^ y, a ^ b) != a ^ b:
            raise ValueError("conflicting pair labels")
    return pairs


def addresses(key, n):
    """Three disjoint pages, using the same arithmetic as Fold.packedLabel."""
    z = (key * 0x679B1989D51DEAF1158AD03EFE93B65A27A1DB7D) >> 80 & ((1 << 64) - 1)
    return z % n, n + (z >> 21) % n, 2 * n + (z >> 42) % n


def pages(pairs, n):
    """Solve one XOR equation per key by eliminating degree-one cells."""
    edges = [addresses(key, n) for key in pairs]
    labels = list(pairs.values())
    degree, incident = [0] * (3 * n), [0] * (3 * n)
    for i, edge in enumerate(edges):
        for cell in edge:
            degree[cell] += 1
            incident[cell] ^= i
    todo = [j for j, d in enumerate(degree) if d == 1]
    stack = []
    while todo:
        cell = todo.pop()
        if degree[cell] != 1:
            continue
        i = incident[cell]
        stack.append((i, cell))
        for j in edges[i]:
            degree[j] -= 1
            incident[j] ^= i
            if degree[j] == 1:
                todo.append(j)
    if len(stack) != len(edges):
        raise ValueError("remaining equations without degree-one cells")
    table = [0] * (3 * n)
    for i, cell in reversed(stack):
        x, y, z = edges[i]
        table[cell] = labels[i] ^ table[x] ^ table[y] ^ table[z]

    # Bounded chunks avoid repeated shifts through a growing page.
    def pack(start):
        parts = []
        for j in range(start, start + n, 512):
            chunk = table[j:min(j + 512, start + n)]
            parts.append(sum(v << (10 * k) for k, v in enumerate(chunk)))
        return sum(part << (5120 * i) for i, part in enumerate(parts))

    return tuple(pack(j * n) for j in range(3))


def read(packed, n, key):
    x, y, z = addresses(key, n)
    a, b, c = packed
    return ((a >> (10 * x)) ^ (b >> (10 * (y - n))) ^ (c >> (10 * (z - 2 * n)))) & 1023


def lean(basis, rows, packed, n, size):
    """Emit the triangular block proof with the complete suffix at each step."""
    ns = "SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial.Fold.Replay" + basis.upper()
    yield "import SKEFTHawking.FaultTolerance.CircuitFaultSpatialFold"
    yield "namespace " + ns
    for name, page in zip("abc", packed, strict=True):
        yield f"def page{name} : Nat := {page:#x}"
    yield f"def lookup := packedLabel {n} pagea pageb pagec"
    blocks = [rows[i:i + size] for i in range(0, len(rows), size)]
    end = len(blocks)
    yield f"def pool{end} : List Signature := []"
    yield f"theorem ok{end} : Agrees lookup pool{end} := empty lookup"
    for i in reversed(range(end)):
        data = ", ".join(f"⟨{d:#x}, {o}⟩" for d, o in blocks[i])
        yield f"def block{i} : List Signature := [{data}]"
        yield f"def pool{i} : List Signature := block{i} ++ pool{i + 1}"
        yield f"theorem ok{i} : Agrees lookup pool{i} := by"
        yield f"  exact prepend (block := block{i}) (by decide +kernel) ok{i + 1}"
    yield "theorem neutral : (⟨0, 0⟩ : Signature) ∈ pool0 := by decide +kernel"
    yield "end " + ns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--emit", choices=("x", "z"))
    parser.add_argument("--block-size", type=int, default=8)
    args = parser.parse_args()
    if not 1 <= args.block_size <= 32:
        parser.error("choose a block size from 1 to 32")
    for basis in (args.emit,) if args.emit else ("x", "z"):
        raw = (args.directory / f"qec_30_10_5_{basis}.stim").read_bytes()
        rows = inventory(raw, basis)
        pairs = pair_labels(rows)
        _, expected, n, digest = PINS[basis]
        if len(pairs) != expected:
            raise ValueError("wrong projected key count")
        packed = pages(pairs, n)
        if any(read(packed, n, k) != v for k, v in pairs.items()):
            raise ValueError("packed lookup mismatch")
        if args.emit:
            for line in lean(basis, rows, packed, n, args.block_size):
                print(line)
        else:
            print(basis, "rows", len(rows), "keys", len(pairs), "sha256", digest)


if __name__ == "__main__":
    main()
