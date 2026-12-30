"""Small controls for the signed source reduction. The full input lives upstream."""

import pytest

from scripts.research.spatial_source import (
    action, bundles, chunks, coordinate, expand, from_compact, pack, phase,
    schedule, select, unpack,
)


def test_qubit_lanes_and_record_order():
    assert {coordinate(q) for q in range(210)} == {
        (k, t) for k in range(14) for t in range(15)
    }
    assert [phase(3 * (t % 5) + t % 3) for t in range(15)] == list(range(15))
    with pytest.raises(ValueError, match="blob"):
        schedule(b"RX 0\n", "x")


def test_interleaved_pairs_and_target_mutations():
    # Two 30-pair blocks. The four endpoints in a block occupy distinct lanes.
    targets = [15 * (4 * block + lane) + p
               for block in range(2) for p in range(15) for lane in range(4)]
    # Use the inverse physical layout for the six ancillary lanes.
    inverse = {coordinate(q): q for q in range(210)}
    targets = [inverse[k // 15, phase(k % 15)] for k in targets]
    assert [(g, s) for g, s, _ in bundles(targets, 2)] == [(0, 2), (1, 2), (30, 2), (31, 2)]
    targets[4], targets[8] = targets[8], targets[4]
    with pytest.raises(ValueError, match="order"):
        list(bundles(targets, 2))
    targets[4] = targets[8]
    with pytest.raises(ValueError, match="overlapping"):
        list(bundles(targets, 2))


def test_joint_digits_and_readout():
    columns = (1, 2, 4, 8)
    assert [select(columns, a) for a in range(1, 16)] == list(range(1, 16))
    assert select((7,), 0) == select((7,), 2) == 7
    pairs = tuple(q for p in range(15) for q in (p, p + 15))
    ops = [("DEPOLARIZE2", "0.001", pairs), ("MX", "0.001", tuple(range(15)))]
    indices = [1, 2, 3, 4, 0]
    pool = [0, *columns]
    rows = expand(from_compact(ops, pool, indices), action("x"))
    assert len(rows) == 240
    assert rows[:15] == [((0, 0, a), a) for a in range(1, 16)]
    assert rows[-15:] == [((1, g, 0), 0) for g in range(15)]
    for bad in (indices[:-1], [*indices, 0], [-1, *indices[1:]], [5, *indices[1:]]):
        with pytest.raises(ValueError):
            list(from_compact(ops, pool, bad))


def test_duplicate_event_and_signed_rotation():
    shift = action("x")
    row = 1 << (120 + 10)
    assert shift(row, 1) & 1023
    assert shift(shift(row, -1), 1) == row
    rep = (12, 0, 1, (1,), (row,))
    with pytest.raises(ValueError, match="duplicate"):
        expand([rep, rep], shift)


def test_chunk_boundary_and_trailing_neutral():
    values = [0, 14730] * 256 + [3, 0]
    pieces = chunks(values)
    assert [n for n, _ in pieces] == [512, 2]
    assert [j for piece in pieces for j in unpack(*piece)] == values
    for bad in (-1, 14731, 16384):
        with pytest.raises(ValueError):
            pack([bad])
        with pytest.raises(ValueError):
            unpack(1, bad)
