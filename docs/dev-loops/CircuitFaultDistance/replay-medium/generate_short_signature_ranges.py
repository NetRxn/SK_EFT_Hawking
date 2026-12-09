"""Emit independently kernel-checked disjoint sorted ranges and their composition."""
from hashlib import sha256
from pathlib import Path
import sys

root = Path(sys.argv[1])
out = root / "short-kernel-chunks"
preamble = "open SKEFTHawking.FaultTolerance.CircuitFaultDistance\n"

for basis in ("X", "Z"):
    packed = root / f"{basis.lower()}.txt"
    pool = {(0, 0)}
    for line in packed.read_text().splitlines():
        obs, _, *limbs = map(int, line.split())
        assert len(limbs) == 12
        pool.add((sum(limb << (64 * j) for j, limb in enumerate(limbs)), obs))
    rows = sorted(pool)
    assert len(rows) == 14731
    print(basis, len(rows), sha256(packed.read_bytes()).hexdigest())
    starts = [0]
    for index in range(1, len(rows)):
        if index - starts[-1] >= 256 and rows[index - 1][0] < rows[index][0]:
            starts.append(index)
    starts.append(len(rows))
    ends = [rows[i][0] for i in starts[:-1]] + [rows[-1][0] + 1]
    modules = []
    nodes = []

    for shard, (start, stop, lo, hi) in enumerate(zip(starts, starts[1:], ends, ends[1:])):
        name = f"Medium{basis}ShortRange{shard:02}"
        modules.append(name)
        nodes.append((f"{name}.rows", f"{name}.verified", lo, hi))
        source = f"import ShortSignatureRanges\n{preamble}namespace {name}\n\n"
        source += "def rows : List Signature := [\n"
        source += ",\n".join(f"  ⟨{a}, {b}⟩" for a, b in rows[start:stop]) + "\n]\n"
        source += f"theorem verified : RangedSignatureAgreement {lo} {hi} rows :=\n"
        source += "  rangedAgreement_of_checkSignatureRange (by decide +kernel)\n"
        source += f"\nend {name}\n#print axioms {name}.verified\n"
        (out / f"{name}.lean").write_text(source)

    assembly = "\n".join(f"import {name}" for name in modules) + "\n"
    assembly += preamble + f"namespace Medium{basis}CertifiedShortPool\n"
    level = 0
    while len(nodes) > 1:
        next_nodes = []
        for start in range(0, len(nodes), 2):
            lrow, lp, lo, mid = nodes[start]
            if start + 1 == len(nodes):
                next_nodes.append(nodes[start])
                continue
            rrow, rp, rlo, hi = nodes[start + 1]
            assert mid == rlo
            name = f"joined_{level}_{start // 2}"
            proof = f"{name}_verified"
            assembly += f"def {name} : List Signature := {lrow} ++ {rrow}\n"
            assembly += f"theorem {proof} : RangedSignatureAgreement {lo} {hi} {name} :=\n"
            assembly += f"  rangedAgreement_append (by decide +kernel) (by decide +kernel) {lp} {rp}\n"
            next_nodes.append((name, proof, lo, hi))
        level += 1
        nodes = next_nodes
    poolname, poolproof, _, _ = nodes[0]
    assembly += f"def pool : List Signature := {poolname}\n"
    assembly += f"theorem verified : SignatureAgreement pool := {poolproof}.1\n"
    assembly += f"end Medium{basis}CertifiedShortPool\n#print axioms Medium{basis}CertifiedShortPool.verified\n"
    (out / f"VerifiedMedium{basis}Short.lean").write_text(assembly)
