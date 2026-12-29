"""Spatial reduction of the frozen [[30,10,5]] matching branch (public #249).

Each circuit has 14,730 nonneutral signatures in 982 free spatial orbits.
The checker visits 2,088,176 X and 2,087,240 Z overlapping unordered pair
representatives, exactly one fifteenth of the original pair counts. This is
a calculation on the pinned signature sets. Neither source inclusion nor
a kernel distance proof follows. The reduction factor counts pairs only.

Reproduce with the two qec_30_10_5_{x,z}.stim files pinned in #249 from
https://github.com/unitaryfoundation/qldpc-challenge/tree/main/circuits/30-10-5.
Set inputs to their directory. Reuse the public #249 checkpoint's generator
(the codex/checkpoint-issue-249-medium-proof-20261208 branch).

    rev=2e83671ad9a2f11a6c6373efd318f1ba5bb96449
    src=docs/dev-loops/CircuitFaultDistance/replay-medium
    tmp=$(mktemp -d)
    for name in circuit_event_inventory circuit_sparse_four_inputs; do
        git show "$rev:$src/$name.py" > "$tmp/$name.py"
    done
    uv run python "$tmp/circuit_sparse_four_inputs.py" "$inputs" "$tmp"
    uv run python scripts/research/spatial_matching.py "$tmp"

Why this checks agreement
-------------------------
Write a row as (d,o) for its detector and observable masks. Spatial shift R
permutes detector coordinates, preserving overlap and XOR. A closed pool
with unique labels gives a map (d,o) -> (Rd,pool[Rd]). The observable can
change even for a single shift. Eliminate the augmented binary rows to
check that every linear relation between inputs also holds after the shift.
The map therefore extends linearly to the span. Its fifteenth power fixes
the generators, so the extension is invertible on that span. In particular
two sums with equal detectors and different observables remain in conflict
under any common shift. No assumption of a detector-independent logical
action or a full-rank input matrix is required.

Enumerate one representative per simultaneous orbit of overlapping pairs.
An odd cyclic group cannot swap the endpoints of a stabilized unordered
pair. Freeness on nonzero pool elements therefore gives orbit size 15.
Different endpoint orbits use all 15 relative offsets. In the same orbit
use 1 through 7 since reversing the pair negates the offset.

For each singleton or pair sum take the lowest occupied detector lane, and
insert every translate maximizing that lane into one shared lookup keyed
by the full translated detector mask. The lane index is shift-invariant.
The maximizing translations of any translate give exactly the same set of
translated rows, including ties. Thus a conflict anywhere would transport
to a conflict in this lookup. Labels are read at the shifted endpoints
before taking their XOR. Neutral is included, and distinct pool elements
cannot XOR to zero detectors. This covers the matching rows of
CircuitFaultIndexedMatching.lean by a nonlinear argument, independently
of its linear projection implementation.
"""

import hashlib
import sys
from pathlib import Path


# SHA-256 of the complete sparse replay text, then original overlap count
# from https://github.com/NetRxn/SK_EFT_Hawking/issues/249#issuecomment-8007291973
PINS = {
    "x": ("ed694e4c513c899534e7a7c374ac4bfc787ceccb125f274e8ebc6c401c23dd5e", 31322640),
    "z": ("e4846dc4334592579a6af16e93b6c081d5be40238a0273f169668ae70c7a4e75", 31308600),
}
MASK = (1 << 750) - 1
FIRST = MASK // ((1 << 15) - 1)


def rotate(d):
    """Advance all fifty cyclic lanes by one site."""
    return ((d << 1) & (MASK ^ FIRST)) | ((d >> 14) & FIRST)


def layout():
    """Relabel the pinned detector order by spatial orbit and translation."""
    slots = {}
    for start in (0, 135, 285, 435, 585):
        # Each measurement round has two interleaved sets of four flag
        # families, then one or two ordinary families. The last round
        # also contains the final readout family.
        ordinary = {0: 1, 585: 3}.get(start, 2)
        for width in [4, 4] + [1] * ordinary:
            for channel in range(width):
                lane = len(slots) // 15
                for t in range(15):
                    pos = 3 * (t % 5) + t % 3
                    slots[start + width * pos + channel] = lane * 15 + t
            start += width * 15
    if set(slots) != set(range(750)) or set(slots.values()) != set(slots):
        raise ValueError("invalid detector layout")
    return slots


def read_pool(path, basis):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PINS[basis][0]:
        raise ValueError("wrong sparse replay input")
    slots = layout()
    pool = {0: 0}
    for line in raw.splitlines():
        logical, _legacy_projection, *words = map(int, line.split())
        d = sum(word << (64 * k) for k, word in enumerate(words))
        key = 0
        while d:
            low = d & -d
            key |= 1 << slots[low.bit_length() - 1]
            d ^= low
        if key in pool:
            raise ValueError("duplicate detector mask")
        pool[key] = logical
    if len(pool) != 14731:
        raise ValueError("incomplete inventory")
    return pool


def transport_rank(pool):
    """Verify the label part of the linear extension by GF(2) elimination."""
    pivots = {}
    for d, o in pool.items():
        row, rhs = (d << 10) | o, pool[rotate(d)]
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row, rhs
                break
            u, v = pivots[i]
            row ^= u
            rhs ^= v
        else:
            if rhs:
                raise ValueError("inconsistent transport")
    return len(pivots)


def orbits(pool):
    seen, reps = {0}, []
    for d in sorted(pool):
        if d in seen:
            continue
        orbit = []
        for _ in range(15):
            if d in seen or d not in pool:
                raise ValueError("shift action must be closed and free off zero")
            seen.add(d)
            orbit.append(d)
            d = rotate(d)
        reps.append(orbit)
    return reps


def anchors(x):
    """All shifts maximizing a nonempty 15-bit lane."""
    r = [((x << t) | (x >> (15 - t))) & 32767 for t in range(15)]
    m = max(r)
    return tuple(t for t in range(15) if r[t] == m)


def verify(pool):
    """Check all matching outputs within one basis, keeping exact keys."""
    if pool.get(0) != 0 or any(not 0 <= d <= MASK or not 0 <= o < 1024
                               for d, o in pool.items()):
        raise ValueError("invalid signature pool")
    reps = orbits(pool)
    rank = transport_rank(pool)
    receipt = {0: 0}
    used = {}
    ties = 0

    def insert(a, b, s):
        nonlocal ties
        d = a[0] ^ b[s]
        if not d:
            raise ValueError("unexpected neutral output")
        k = 15 * (((d & -d).bit_length() - 1) // 15)
        lane = (d >> k) & 32767
        if lane not in used:
            used[lane] = anchors(lane)
        ts = used[lane]
        ties += len(ts) > 1
        for t in ts:
            x, y = a[t], b[(s + t) % 15]
            key, value = x ^ y, pool[x] ^ pool[y]
            if receipt.setdefault(key, value) != value:
                raise ValueError("conflicting logical masks")

    pairs = 0
    for i, a in enumerate(reps):
        insert(a, [0] * 15, 0)
        for j in range(i, len(reps)):
            b = reps[j]
            for s in (range(1, 8) if i == j else range(15)):
                if a[0] & b[s]:
                    pairs += 1
                    insert(a, b, s)
    return dict(rank=rank, orbits=len(reps), pairs=pairs, ties=ties, keys=len(receipt),
                changed=sum(pool[rotate(d)] != o for d, o in pool.items()))


def main(directory):
    for basis, (_, expected) in PINS.items():
        stats = verify(read_pool(directory / f"{basis}.txt", basis))
        if stats["pairs"] * 15 != expected:
            raise ValueError("overlap count mismatch")
        print(basis, stats)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
