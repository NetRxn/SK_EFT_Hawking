"""Reconstruct the ordered #824 source witness from the two frozen Stim files.

Run uv run python -m scripts.research.spatial_source INPUTS [--emit x|z]
with qec_30_10_5_{x,z}.stim from
https://github.com/unitaryfoundation/qldpc-challenge/tree/main/circuits/30-10-5.
The default --emit payload uses 90 chunks of at most 512 positional indices.
Add --elementary for two chunks of impulse indices instead. Both use the same
neutral-first, seed-major pool order as spatial_gauge.lean_seeds.
Only those two blobs are accepted. This is an executable reduction, not a
proof that Lean's source interpreter accepts either circuit.

Store one X and one Z sensitivity per qubit lane. If a frame bit at position
zero contributes v, position t contributes F^t(v) for the signed step F of
#816. Verify this condition for all measurement records directly. Resets and
measurements respect it. For a control at u and target at v the backwards
CNOT adds F^(v-u)(X_target) to X_control, and F^(u-v)(Z_control) to Z_target.
Check disjointness before commuting gates. Pauli alternatives XOR the selected
columns at the target positions. A readout flip uses its record column alone.
"""

import argparse
from functools import cache
from hashlib import sha1, sha256
from pathlib import Path

from scripts.research.spatial_gauge import recover_seeds, step
from scripts.research.spatial_matching import layout


# Git blobs, ordered decimal rows (#221), signed generated pool and positional
# witness (#824 comment 8199686477), all in source order where applicable.
PINS = {
    "x": (
        "e779021b54bd3d464bfcc191ca8b2ac6407fd4a8",
        "1e6d43c68745625e0559bc934593e52fb021ca0aa40088cc1c1755982359d32e",
        "046a54c5bc32ace86516a4b4822e0fe8809938f947d354b686b9303838da4d9f",
        "af2218a358bc07f02d37aebed4bf682538a113f73e491b26274f5b317005cbba",
    ),
    "z": (
        "52ade463b4d6b1bcd3d3c66033da28f971961759",
        "674e16ea42ae8b9d7aed7713b7717df9aa779a63ed307b9f7ae409c78d0ac28f",
        "509e2fa7bd5843b5141d32993b37d0ff1680801e08d2f38dcdff47e9c8d7730e",
        "5a5a7b42bd0865b133a07f250e85596c8f4ca63c80715360a81cc5775edd3196",
    ),
}


def schedule(raw, basis):
    if sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != PINS[basis][0]:
        raise ValueError("wrong source blob")
    result = []
    for line in raw.decode("ascii").splitlines():
        fields = line.split()
        if not fields:
            continue
        if fields == ["REPEAT", "5", "{"]:
            start = len(result)
        elif fields == ["}"]:
            result.extend(result[start:] * 4)
        else:
            gate, _, arg = fields[0].partition("(")
            refs = gate in ("DETECTOR", "OBSERVABLE_INCLUDE")
            targets = tuple(int(x[5:-1] if refs else x) for x in fields[1:])
            result.append((gate, arg.rstrip(")"), targets))
    if len(result) != 1104:
        raise ValueError("wrong expansion")
    return result


def phase(p):
    return (6 * (p // 3) + 10 * (p % 3)) % 15


def coordinate(q):
    if not 0 <= q < 210:
        raise ValueError("qubit out of range")
    if q < 30:
        return q // 15, phase(q % 15)
    block, offset = divmod(q - 30, 90)
    return 2 + 6 * block + offset % 6, phase(offset // 6)


def bundles(targets, arity):
    """Yield first group, stride and the target coordinates at phase zero."""
    stride = 2 if arity == 2 and len(targets) == 120 else 1
    width = arity * stride
    if len(targets) % (15 * width) or len(set(targets)) != len(targets):
        raise ValueError("incomplete or overlapping layer")
    for start in range(0, len(targets), 15 * width):
        for channel in range(stride):
            offset = start + arity * channel
            coords = [coordinate(q) for q in targets[offset:offset + arity]]
            for p in range(15):
                for j, (lane, t) in enumerate(coords):
                    if coordinate(targets[offset + p * width + j]) != (lane, (t + phase(p)) % 15):
                        raise ValueError("non-equivariant target order")
            yield offset // arity, stride, coords


def record_columns(ops):
    slots = layout()
    columns = []
    detector = 0
    for gate, arg, targets in ops:
        if gate in ("M", "MX"):
            columns.extend([0] * len(targets))
        elif gate in ("DETECTOR", "OBSERVABLE_INCLUDE"):
            if gate == "DETECTOR":
                bit = slots[detector] + 10
                detector += 1
            else:
                bit = int(arg)
            for k in targets:
                if not 0 < k <= len(columns):
                    raise ValueError("invalid record")
                columns[-k] ^= 1 << bit
    if detector != 750 or len(columns) != 930:
        raise ValueError("wrong record inventory")
    return columns


def action(basis):
    @cache
    def shift(value, delta):
        if delta % 15 == 0:
            return value
        d, o = step(basis, value >> 10, value & 1023)
        return shift((d << 10) | o, (delta - 1) % 15)

    return shift


def representatives(ops, shift):
    records = record_columns(ops)
    x, z = [0] * 14, [0] * 14
    for i in reversed(range(len(ops))):
        gate, arg, targets = ops[i]
        if gate in ("TICK", "DETECTOR", "OBSERVABLE_INCLUDE"):
            continue
        if gate in ("M", "MX"):
            start = len(records) - len(targets)
        arity = 2 if gate in ("CX", "DEPOLARIZE2") else 1
        for first, stride, coords in bundles(targets, arity):
            lane, u = coords[0]
            if gate in ("M", "MX"):
                column = records[start + first]
                if any(records[start + first + stride * p] != shift(column, phase(p))
                       for p in range(15)):
                    raise ValueError("record action failed")
                frame = x if gate == "M" else z
                frame[lane] ^= shift(column, -u)
                if arg:
                    yield i, first, stride, (0,), (column,)
            elif gate in ("R", "RX"):
                x[lane] = z[lane] = 0
            elif gate == "CX":
                other, v = coords[1]
                x[lane] ^= shift(x[other], v - u)
                z[other] ^= shift(z[lane], u - v)
            elif gate in ("X_ERROR", "Z_ERROR"):
                bit, frame = (1, x) if gate == "X_ERROR" else (2, z)
                yield i, first, stride, (bit,), (shift(frame[lane], u),)
            elif gate in ("DEPOLARIZE1", "DEPOLARIZE2"):
                # Low two Pauli bits belong to the second target.
                columns = tuple(shift(frame[k], v) for k, v in reversed(coords) for frame in (x, z))
                yield i, first, stride, range(1, 1 << len(columns)), columns
            else:
                raise ValueError("unknown gate")
        if gate in ("M", "MX"):
            del records[start:]
    if records:
        raise ValueError("unconsumed records")


def select(columns, a):
    if len(columns) == 1:  # readout label 0, X_ERROR 1 or Z_ERROR 2
        return columns[0]
    result = 0
    for j, column in enumerate(columns):
        if a & (1 << j):
            result ^= column
    return result


def expand(reps, shift):
    rows = {}
    for i, first, stride, alternatives, columns in reps:
        for a in alternatives:
            base = select(columns, a)
            for p in range(15):
                addr = (i, first + stride * p, a)
                if addr in rows:
                    raise ValueError("duplicate source address")
                rows[addr] = shift(base, phase(p))
    return sorted(rows.items())


def digest(lines):
    return sha256("".join(f"{s}\n" for s in lines).encode("ascii")).hexdigest()


def check_ordered(rows, basis):
    inverse = {j: 1 << i for i, j in layout().items()}

    def line(item):
        (i, g, a), value = item
        mask = value >> 10
        source = 0
        while mask:
            low = mask & -mask
            source |= inverse[low.bit_length() - 1]
            mask ^= low
        return f"{i} {g} {a} {source} {value & 1023}"

    if len(rows) != 45960 or digest(map(line, rows)) != PINS[basis][1]:
        raise ValueError("wrong ordered source inventory")


def make_pool(rows, basis):
    signed = {value for _, value in rows}
    pool = {v >> 10: v & 1023 for v in signed}
    if len(signed) != 14731 or len(pool) != len(signed):
        raise ValueError("inconsistent signed detector pool")
    generated = [0]
    for d, o in recover_seeds(basis, pool):
        for _ in range(15):
            generated.append((d << 10) | o)
            d, o = step(basis, d, o)
    if digest(f"{v >> 10:x} {v & 1023}" for v in generated) != PINS[basis][2]:
        raise ValueError("wrong signed pool order")
    return generated


def positions(rows, generated, basis):
    index = {v: j for j, v in enumerate(generated)}
    witness = [index[v] for _, v in rows]
    if set(witness) != set(range(14731)) or digest(witness) != PINS[basis][3]:
        raise ValueError("wrong positional witness")
    return witness


def pack(indices):
    """Little-endian 14-bit fields. Keep the length even for zero tails."""
    if any(not 0 <= j < 14731 for j in indices):
        raise ValueError("invalid index")
    return len(indices), sum(j << (14 * k) for k, j in enumerate(indices))


def unpack(count, data):
    if count < 0 or data >> (14 * count):
        raise ValueError("wrong width")
    indices = [(data >> (14 * k)) & 16383 for k in range(count)]
    if any(j >= 14731 for j in indices):
        raise ValueError("invalid index")
    return indices


def from_compact(ops, generated, indices):
    """Decode in instruction, bundle, low-to-high Pauli bit order without replay."""
    cursor = 0
    for i, (gate, arg, targets) in enumerate(ops):
        if gate in ("M", "MX") and arg:
            alternatives, count = (0,), 1
        elif gate in ("X_ERROR", "Z_ERROR"):
            alternatives, count = ((1,) if gate == "X_ERROR" else (2,)), 1
        elif gate == "DEPOLARIZE1":
            alternatives, count = range(1, 4), 2
        elif gate == "DEPOLARIZE2":
            alternatives, count = range(1, 16), 4
        else:
            continue
        for first, stride, _ in bundles(targets, 2 if count == 4 else 1):
            block = indices[cursor:cursor + count]
            if len(block) != count or any(not 0 <= k < len(generated) for k in block):
                raise ValueError("invalid elementary column")
            yield i, first, stride, alternatives, tuple(generated[k] for k in block)
            cursor += count
    if cursor != len(indices):
        raise ValueError("unused columns")


def replay(raw, basis):
    shift = action(basis)
    ops = schedule(raw, basis)
    reps = sorted(representatives(ops, shift))
    rows = expand(reps, shift)
    check_ordered(rows, basis)
    generated = make_pool(rows, basis)
    witness = positions(rows, generated, basis)
    index = {v: j for j, v in enumerate(generated)}
    compact = [index[v] for *_, columns in reps for v in columns]
    if len(compact) != 944 or len(reps) != 344:
        raise ValueError("wrong source shape")
    decoded = unpack(*pack(compact))
    if expand(from_compact(ops, generated, decoded), shift) != rows:
        raise ValueError("round trip failed")
    return compact, witness


def chunks(indices):
    return [pack(indices[i:i + 512]) for i in range(0, len(indices), 512)]


def main():
    parser = argparse.ArgumentParser(description="Check the two frozen source witnesses")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--elementary", action="store_true", help="emit elementary columns instead")
    parser.add_argument("--emit", choices=("x", "z"), help="print positional Lean list of (count, bits)")
    args = parser.parse_args()
    if args.elementary and not args.emit:
        parser.error("--elementary requires --emit")
    for basis in (args.emit,) if args.emit else ("x", "z"):
        raw = (args.directory / f"qec_30_10_5_{basis}.stim").read_bytes()
        compact, witness = replay(raw, basis)
        values = compact if args.elementary else witness
        pieces = chunks(values)
        if [j for piece in pieces for j in unpack(*piece)] != values:
            raise ValueError("chunk round trip failed")
        if args.emit:
            print("([\n  " + ",\n  ".join(f"({n}, {bits:#x})" for n, bits in pieces)
                  + "\n] : List (Nat × Nat))")
        else:
            print(basis, "elementary", len(compact), digest(compact))
            print(basis, "positional", len(witness), digest(witness),
                  "neutral", witness.count(0), "chunks", len(pieces))


if __name__ == "__main__":
    main()
