"""Frozen signed-orbit samples and falsifiers for the medium spatial replay."""

import pytest

from scripts.research.spatial_gauge import lean_seeds, recover_seeds, step
from scripts.research.spatial_matching import layout


# One orbit per basis from #812's pinned sparse files, starting in lane 8.
# Labels were read at the rotated detector masks, without using the gauge.
@pytest.mark.parametrize(("basis", "lane", "labels"), [
    ("x", 0x19D, [58, 892, 815, 752, 954, 182, 299, 441, 1011, 373, 110, 677, 628, 497, 559]),
    ("z", 0x173, [9, 28, 0, 0, 0, 7, 23, 0, 0, 2, 0, 26, 0, 0, 1]),
])
def test_signed_orbit_reconstruction(basis, lane, labels):
    seed = lane << 120
    pool = {0: 0}
    for i, o in enumerate(labels):
        pool[(((lane << i) | (lane >> (15 - i))) & 32767) << 120] = o
    seeds = recover_seeds(basis, pool)
    assert seeds == [(seed, labels[0])]
    assert f"⟨{seed:#x}, {labels[0]}⟩" in lean_seeds(seeds)
    pool[seed << 1] ^= 1
    with pytest.raises(ValueError, match="reconstruction"):
        recover_seeds(basis, pool)
    del pool[seed << 1]
    with pytest.raises(ValueError, match="closed"):
        recover_seeds(basis, pool)


@pytest.mark.parametrize("basis", ["x", "z"])
def test_full_space_period_including_off_span_bits(basis):
    for i in range(760):
        signed = ((1 << i) >> 10, (1 << i) & 1023)
        shifted = signed
        for _ in range(15):
            shifted = step(basis, *shifted)
        assert shifted == signed


@pytest.mark.parametrize("pool", [{}, {0: 1}, {0: 0, 1: 1024}, {0: 0, 1 << 750: 0}])
def test_reject_invalid_masks_before_clipping(pool):
    with pytest.raises(ValueError, match="invalid"):
        recover_seeds("x", pool)


def test_layout_inverse_including_final_readout():
    # Reverse the bit permutation as in CircuitFaultSpatialLayout. The final
    # round includes lane 49. Treating that lane as a new round is incorrect.
    positions = layout()
    for j in range(750):
        lane, t = divmod(j, 15)
        start = 0 if lane < 9 else min(39, 9 + 10 * ((lane - 9) // 10))
        offset = lane - start
        pos = 3 * (t % 5) + t % 3
        if offset < 8:
            source = 15 * start + 60 * (offset // 4) + 4 * pos + offset % 4
        else:
            source = 15 * lane + pos
        assert positions[source] == j
