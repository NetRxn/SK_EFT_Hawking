"""Replay the pinned source alarms by backward linear sensitivity."""
from hashlib import sha1, sha256
from pathlib import Path
import sys
from time import monotonic

from independent_forward_ordered import read_ops, source_blobs


def reverse_rows(expanded):
    """Transfer each output parity back to the places that can flip it."""
    detector_count = sum(gate == "DETECTOR" for gate, _, _ in expanded)
    record_count = sum(len(targets) for gate, _, targets in expanded if gate in {"M", "MX"})
    quantum_targets = (q for gate, _, targets in expanded
                       if gate not in {"DETECTOR", "OBSERVABLE_INCLUDE"} for q in targets)
    width = 1 + max(quantum_targets, default=-1)
    x_sensitivity, z_sensitivity = [0] * width, [0] * width
    record_sensitivity = [0] * record_count
    rows = []

    def pauli_sensitivity(q, symbol):
        return (x_sensitivity[q] if symbol & 1 else 0) ^ (
            z_sensitivity[q] if symbol & 2 else 0)

    m, detector = record_count, detector_count
    for location in range(len(expanded) - 1, -1, -1):
        gate, parameter, targets = expanded[location]
        if gate == "DETECTOR":
            detector -= 1
            output = 1 << detector
            for distance in targets:
                assert 0 < distance <= m
                record_sensitivity[m - distance] ^= output
        elif gate == "OBSERVABLE_INCLUDE":
            output = 1 << (detector_count + int(parameter))
            for distance in targets:
                assert 0 < distance <= m
                record_sensitivity[m - distance] ^= output
        elif gate in {"M", "MX"}:
            m -= len(targets)
            channel = x_sensitivity if gate == "M" else z_sensitivity
            for group, q in enumerate(targets):
                value = record_sensitivity[m + group]
                channel[q] ^= value
                if parameter is not None:
                    assert parameter == "0.001"
                    rows.append((location, group, 0, value))
        elif gate in {"R", "RX"}:
            for q in targets:
                x_sensitivity[q] = z_sensitivity[q] = 0
        elif gate == "CX":
            pairs = list(zip(targets[0::2], targets[1::2], strict=True))
            for control, target in reversed(pairs):
                assert control != target
                x_sensitivity[control] ^= x_sensitivity[target]
                z_sensitivity[target] ^= z_sensitivity[control]
        elif gate == "DEPOLARIZE2":
            assert parameter == "0.001"
            for group, (control, target) in enumerate(zip(targets[0::2], targets[1::2], strict=True)):
                assert control != target
                for alternative in range(1, 16):
                    value = pauli_sensitivity(control, alternative // 4) ^ pauli_sensitivity(target, alternative % 4)
                    rows.append((location, group, alternative, value))
        elif gate != "TICK":
            assert parameter == "0.001"
            alternatives = {"X_ERROR": (1,), "Z_ERROR": (2,), "DEPOLARIZE1": (1, 2, 3)}[gate]
            for group, q in enumerate(targets):
                for alternative in alternatives:
                    rows.append((location, group, alternative, pauli_sensitivity(q, alternative)))

    assert m == 0 and detector == 0
    assert len({row[:3] for row in rows}) == len(rows)
    mask = (1 << detector_count) - 1
    return [(i, g, a, v & mask, v >> detector_count) for i, g, a, v in sorted(rows)]


def check_controls():
    before = ("R 0 1 2\nDEPOLARIZE2(0.001) 0 2\n")
    after = ("\nM(0.001) 0 1 2\nDETECTOR rec[-1]\nOBSERVABLE_INCLUDE(0) rec[-2]\n")
    x = {row[:3]: row[3:] for row in reverse_rows(read_ops(before + "CX 0 1 1 2" + after))}
    y = {row[:3]: row[3:] for row in reverse_rows(read_ops(before + "CX 1 2 0 1" + after))}
    assert x[1, 0, 4] == (1, 1) and y[1, 0, 4] == (0, 1)
    assert x[1, 0, 5] == (0, 1)
    assert x[3, 2, 0] == (1, 0)
    duplicate = before + "CX 0 1 1 2" + after + "OBSERVABLE_INCLUDE(0) rec[-2]\n"
    z = {row[:3]: row[3:] for row in reverse_rows(read_ops(duplicate))}
    assert z[1, 0, 4] == (1, 0)
    try:
        reverse_rows(read_ops("M 0\nDETECTOR rec[-2]\n"))
    except AssertionError:
        return
    raise AssertionError("out-of-range reference accepted")


def main(directory):
    check_controls()
    for basis, source_blob in source_blobs.items():
        raw = (directory.parent / f"qec_30_10_5_{basis}.stim").read_bytes()
        assert sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == source_blob
        start = monotonic()
        rows = reverse_rows(read_ops(raw.decode()))
        output = "".join(" ".join(map(str, row)) + "\n" for row in rows).encode()
        assert len(rows) == 45960 and output == (directory / f"{basis}.ordered").read_bytes()
        print(basis, len(rows), sha256(output).hexdigest(), f"{monotonic() - start:.4f}s")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
