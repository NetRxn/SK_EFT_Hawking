"""Falsifiers and coordinate checks for the #249 projected all-pairs proof."""

from itertools import combinations_with_replacement

import pytest

from scripts.research.spatial_fold import lean, one_round, pages, pair_labels, projection, read, template


@pytest.mark.parametrize("basis", ["x", "z"])
def test_all_columns(basis):
    # Independently enumerate source lanes with each of the 15 written columns.
    flags = [4, 13, 23, 33, 43] if basis == "x" else [0, 9, 19, 29, 39]
    syndrome = [8, 17, 27, 37, 47, 49] if basis == "x" else [8, 18, 28, 38, 48, 49]
    tags = [1, 2, 4, 8, 16, 21, 31, 11, 22, 25, 7, 14, 28, 13, 26]
    for i in range(750):
        lane, site = divmod(i, 15)
        expected = sum(1 << (i - 15 * j) for j in flags if j <= lane < j + 4)
        if lane in syndrome:
            expected ^= 1 << (60 + site)
        if basis == "x" and lane in [17, 37, 49]:
            expected ^= tags[site] << 75
        assert projection(basis, 1 << i) == expected


def test_alternating_x_tag():
    detectors = (1 << (15 * 17 + 5)) | (1 << (15 * 27 + 5))
    assert projection("x", detectors) == 21 << 75
    assert projection("x", detectors ^ (detectors << 150)) == 0


def test_unrestricted_pair_check():
    for rows in ([], [(1, 0)], [(0, 0), (3, 1024)]):
        with pytest.raises(ValueError, match="invalid"):
            pair_labels(rows)
    # The two disjoint pairs 1,6 and 2,5 have key seven and opposite labels.
    with pytest.raises(ValueError, match="conflicting"):
        pair_labels([(0, 0), (1, 1), (2, 0), (5, 0), (6, 0)])


def test_packed_round_trip_and_failure():
    rows = [(0, 0), (1, 1023), (2, 1), (3, 1022), (1 << 79, 50)]
    pairs = pair_labels(rows)
    with pytest.raises(ValueError, match="remaining"):
        pages(pairs, 1)
    packed = pages(pairs, 517)
    for (a, x), (b, y) in combinations_with_replacement(rows, 2):
        assert read(packed, 517, a ^ b) == x ^ y
    u, v, w = packed
    assert read((u ^ 1, v, w), 517, 0) == 1
    proof = list(lean("x", rows, packed, 517, 2))
    assert "def pool0 : List Signature := block0 ++ pool1" in proof
    assert "  exact prepend (block := block2) (by decide +kernel) ok3" in proof


def test_reverse_cx_order_and_joint_digits():
    # Z frame response at data 0 propagates to 30 then 31 going backwards.
    # Forward execution of the pullback would miss the second transfer.
    data = [7] + [0] * 29
    body = [
        ("R", "", (30, 31)),
        ("DEPOLARIZE2", "0.001", (31, 30)),
        ("CX", "", (30, 31, 0, 30)),
        ("Z_ERROR", "0.001", (30,)),
    ]
    table = one_round("x", body, [], data)
    assert table[1, 0, 8] == table[1, 0, 2] == 7
    assert table[1, 0, 10] == table[3, 0, 2] == 0
    with pytest.raises(ValueError, match="not fixed"):
        one_round("x", body[1:], [], data)


def test_fixed_cut_alone_does_not_identify_measured_labels():
    body = [("RX", "", (30,)), ("MX", "0.001", (30,))]
    for label in (0, 1):
        assert one_round("x", body, [label], [0] * 30) == {(1, 0, 0): label}
    with pytest.raises(ValueError, match="not fixed"):
        one_round("x", body, [1, 0], [0] * 30)
    with pytest.raises(ValueError, match="too few"):
        one_round("x", body, [], [0] * 30)


def test_repetition_requires_identical_bodies_and_columns():
    data = tuple(range(30))
    tick = ("TICK", "", ())
    ops = [("R", "", data), ("X_ERROR", "0.001", data)] + [tick] * 341 + [
        ("M", "0.001", data)]
    columns = [0] * 930
    assert template("z", ops, columns) == ([tick] * 68, [0] * 180, [0] * 30)
    columns[180] = 1
    with pytest.raises(ValueError, match="nonperiodic"):
        template("z", ops, columns)
    ops[70] = ("R", "", data)
    with pytest.raises(ValueError, match="wrong circuit template"):
        template("z", ops, [0] * 930)
