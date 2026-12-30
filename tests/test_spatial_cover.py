"""Exercise the concrete coverage printer without embedding external circuits."""

import re

import pytest

from scripts.research import spatial_cover as cover


def test_unpinned_source_is_rejected():
    with pytest.raises(ValueError, match="wrong source blob"):
        cover.certificate(b"R 0\n", "z")


def fake_ops(basis):
    qs = tuple(range(30))
    r, m, fault = ("RX", "MX", "Z_ERROR") if basis == "x" else ("R", "M", "X_ERROR")
    tick = ("TICK", "", ())
    body = [(r, "", (0,)), ("CX", "", (0, 1)), ("DEPOLARIZE2", "0.001", (0, 1))]
    body += [tick] * 63 + [(m, "0.001", tuple(range(k, k + 90))) for k in (30, 120)]
    # Duplicate lookbacks cancel on the body. Only the final data contributes.
    outputs = [("DETECTOR", "", (930, 930))] * 749 + [("DETECTOR", "", (30,))]
    outputs += [("OBSERVABLE_INCLUDE", str(j), (1,)) for j in range(10)]
    return (
        [(r, "", qs), (fault, "0.001", qs)]
        + body * 5
        + [tick, (m, "0.001", qs)]
        + outputs
    )


@pytest.mark.parametrize("basis", ["x", "z"])
def test_order_columns_and_linkage(monkeypatch, basis):
    ops = fake_ops(basis)
    monkeypatch.setattr(cover, "schedule", lambda raw, b: ops)
    result = cover.path(b"", basis)
    assert "def ds0 : List Nat := [930, 930]" in result
    assert "(29,⟨0x0, 1023⟩)" in result
    assert "def pairs3 : List QubitPair := [pair0_1]" in result
    assert "def hist69 : List Signature" in result
    assert [int(i) for i in re.findall(r"\.cons \(t(\d+) old\)", result)] == list(
        range(2, 70)
    )
    assert [int(i) for i in re.findall(r"\.cons st(\d+) ", result)] == list(range(760))
    assert re.findall(r"\bsuffix(\d+)\b", result.split("theorem suffix :")[1]) == [
        str(i) for i in range(0, 760, 10)
    ]
    assert "theorem actual_records : rs0 = expected" in result
    assert "theorem constructed_eq : constructed = program" in result
    assert "parseStimSubset sourceText = .ok program ∧ ExactDistance actual 5" in result
    # One uncancelled early output breaks periodicity.
    ops[-1] = ("OBSERVABLE_INCLUDE", "9", (930,))
    with pytest.raises(ValueError, match="nonperiodic"):
        cover.path(b"", basis)


def test_independent_scatter_comparison(monkeypatch):
    ops = fake_ops("z")
    monkeypatch.setattr(cover, "schedule", lambda raw, b: ops)
    columns = cover.record_columns(ops)
    columns[-1] ^= 1
    monkeypatch.setattr(cover, "record_columns", lambda xs: columns)
    with pytest.raises(ValueError, match="record reconstruction"):
        cover.path(b"", "z")
