"""Test the replay printer independently of the externally pinned circuits."""

import json
import re

import pytest

from scripts.research import spatial_replay as replay


def test_refuse_unpinned_input():
    with pytest.raises(ValueError, match="wrong source blob"):
        replay.emit(b"MX(0.001) 0\n", "x")


def test_translate_order_and_lookbacks():
    assert replay.translate(("CX", "", (9, 4, 2, 1))) == ".cx [pair9_4, pair2_1]"
    assert (
        replay.translate(("DEPOLARIZE2", "0.001", (4, 9))) == ".depolarizeTwo [pair4_9]"
    )
    assert replay.translate(("DETECTOR", "", (930, 2, 2))) == ".detector [930, 2, 2]"
    assert replay.translate(("MX", "", (3, 0))) == ".measure .x false [3, 0]"
    assert replay.translate(("M", "0.001", (3, 0))) == ".measure .z true [3, 0]"
    with pytest.raises(ValueError):
        replay.translate(("CX", "", (9, 4, 1)))
    with pytest.raises(ValueError):
        replay.translate(("OTHER", "", ()))


def test_segment_boundaries(monkeypatch):
    # Use the same layout with a different body and suffix. Only the raw
    # loader is replaced. The printer must retain the line positions.
    names = ["TICK", "TICK", "REPEAT 5 {"] + ["TICK"] * 68 + ["}"]
    raw = ("\n".join(names + ["TICK"] * 762) + "\n").encode()
    monkeypatch.setattr(
        replay, "schedule", lambda data, basis: [("TICK", "", ())] * 1104
    )
    text = replay.raw_proof(raw, "x")
    groups = re.findall(r"private def raw\d+ := \((.*) : List String\)", text)
    chunks = [json.loads(group) for group in groups]
    assert "\n".join(line for chunk in chunks for line in chunk).encode() == raw
    assert chunks[1] == ["REPEAT 5 {"] and ["}"] in chunks
    assert chunks[-1][-1] == ""
    sizes = [len(chunk) for chunk in chunks]
    starts = [int(n) for n in re.findall(r"theorem pass\d+ : Valid (\d+)", text)]
    assert starts == [1 + sum(sizes[:i]) for i in range(len(chunks))]
    assert "List.replicate 5" in text
    assert "(73, .tick)" in text and "(834, .tick)" in text
    assert "(72, .tick)" not in text
    with pytest.raises(ValueError, match="repeat layout"):
        replay.raw_proof(raw[:-1], "x")


@pytest.mark.parametrize("basis", ["x", "z"])
def test_upper_target_order_and_xor(monkeypatch, basis):
    qs, mask = replay.TARGETS[basis]
    data = tuple(range(30))
    ops = [("TICK", "", ())] * 343 + [("MX" if basis == "x" else "M", "0.001", data)]
    a, b = (30 - q for q in qs[:2])
    # The first terminal detector sees both selected targets. A duplicate
    # reference on the second detector must cancel.
    ops += [("DETECTOR", "", (30 - qs[2],) * 2)] * 750
    ops[344 + 735] = ("DETECTOR", "", (a, b))
    ops.extend(
        ("OBSERVABLE_INCLUDE", str(k), (a,) if mask >> k & 1 else ()) for k in range(10)
    )
    monkeypatch.setattr(replay, "schedule", lambda data, basis: ops)
    proof = replay.upper_proof(b"", basis)
    assert f"fault .{basis} {qs[0]}, ⟨0x1 <<< 735, {mask}⟩" in proof
    assert f"fault .{basis} {qs[1]}, ⟨0x1 <<< 735, 0⟩" in proof
    assert proof.count("forwardSignature program p") >= 5
    ops[344 + 735] = ("DETECTOR", "", (a,))
    with pytest.raises(ValueError, match="incorrect readout parity"):
        replay.upper_proof(b"", basis)
