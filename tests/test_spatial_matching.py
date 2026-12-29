"""Small exact oracles and falsifiers for the spatial matching reduction."""

from itertools import combinations

import pytest

from scripts.research.spatial_matching import anchors, layout, read_pool, rotate, verify


def orbit(seed):
    for _ in range(15):
        yield seed
        seed = rotate(seed)


def example():
    # A periodic low lane can coexist with a free full detector mask.
    pool = {0: 0}
    for seed in [1, 3, 5, 7, 1 + (1 << 15), 1057 + (1 << 15)]:
        for mask in orbit(seed):
            pool[mask] = mask & 7
    return pool


def test_orbit_reduction_against_all_unordered_pairs():
    pool = example()
    rows = dict(pool)
    count = 0
    for x, y in combinations(pool, 2):
        if x & y:
            count += 1
            value = pool[x] ^ pool[y]
            assert rows.setdefault(x ^ y, value) == value
    canonical = set()
    for d in rows:
        if d:
            low = 15 * (((d & -d).bit_length() - 1) // 15)
            shifts = list(orbit(d))
            best = max((r >> low) & 32767 for r in shifts)
            canonical.update(r for r in shifts if (r >> low) & 32767 == best)
    stats = verify(pool)
    assert stats["pairs"] * 15 == count
    assert stats["keys"] == 1 + len(canonical)
    assert stats["changed"] and stats["ties"]
    assert len(anchors(1057)) == 3


def test_covariance_alone_does_not_prove_matching():
    # Constant labels on orbits transport by identity, yet 1 xor 3 = 2
    # collides with a translated singleton with opposite logical label.
    pool = dict.fromkeys(orbit(1), 0) | dict.fromkeys(orbit(3), 1) | {0: 0}
    with pytest.raises(ValueError, match="conflicting"):
        verify(pool)


def test_reject_inconsistent_transport_missing_partner_and_nonfree_orbit():
    pool = example()
    pool[1] ^= 1
    with pytest.raises(ValueError, match="transport"):
        verify(pool)
    del pool[1]
    with pytest.raises(ValueError, match="closed"):
        verify(pool)
    with pytest.raises(ValueError, match="free"):
        verify({0: 0, 32767: 1})
    with pytest.raises(ValueError, match="invalid"):
        verify({0: 1})


def test_frozen_coordinates_and_rejected_input(tmp_path):
    slots = layout()
    assert [slots[i] for i in (0, 16, 32, 36, 120, 135, 735)] == [0, 1, 2, 3, 120, 135, 735]
    path = tmp_path / "x.txt"
    path.write_text("0 0 0\n")
    with pytest.raises(ValueError, match="wrong sparse"):
        read_pool(path, "x")
