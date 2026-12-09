"""Emit exact sparse-replay inputs from the two frozen source texts."""
import hashlib
import sys
from pathlib import Path
from circuit_event_inventory import inventory

PINNED = {
    'x': ('e779021b54bd3d464bfcc191ca8b2ac6407fd4a8',
          'ed694e4c513c899534e7a7c374ac4bfc787ceccb125f274e8ebc6c401c23dd5e'),
    'z': ('52ade463b4d6b1bcd3d3c66033da28f971961759',
          'e4846dc4334592579a6af16e93b6c081d5be40238a0273f169668ae70c7a4e75'),
}

def projected_key(mask, weights):
    key = 0
    while mask:
        least = mask & -mask
        key ^= weights[least.bit_length() - 1]
        mask ^= least
    return key

def emit(basis, source_dir, output_dir):
    source_hash, expected_digest = PINNED[basis]
    raw = (source_dir / f'qec_30_10_5_{basis}.stim').read_bytes()
    assert hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() == source_hash
    _, bits, logical_bits, signatures, _ = inventory(raw.decode())
    assert (bits, logical_bits) == (750, 10)
    weights = [int.from_bytes(hashlib.sha256(f'SKEFT#221 detector {i}'.encode()).digest()[:8], 'little')
               for i in range(bits)]
    mask = (1 << bits) - 1
    word = (1 << 64) - 1
    rows = sorted((s & mask, s >> bits) for s in signatures if s)
    assert all(d for d, _ in rows) and len(rows) == len({d for d, _ in rows}) == 14730
    out = output_dir / f'{basis}.txt'
    with out.open('w', newline='\n') as stream:
        for d, o in rows:
            print(o, projected_key(d, weights), *((d >> j) & word for j in range(0, bits, 64)), file=stream)
    assert hashlib.sha256(out.read_bytes()).hexdigest() == expected_digest

if __name__ == '__main__':
    source_dir, output_dir = map(Path, sys.argv[1:3])
    for basis in PINNED:
        emit(basis, source_dir, output_dir)
