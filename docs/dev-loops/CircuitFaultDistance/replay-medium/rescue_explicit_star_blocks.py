"""Split an expensive proved-data shard, then assemble its original proof."""
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

BASIS = sys.argv[1].upper()
ROOT = Path(sys.argv[2])
OUTPUT = ROOT / os.environ.get("SKEFT_STAR_CHUNK_OUTPUT", "explicit-star-kernel-chunks")
OUTPUT.mkdir(exist_ok=True)
BLOCKS = [int(block) for block in sys.argv[3:]]
assert BASIS in {"X", "Z"} and all(0 <= n < 35 for n in BLOCKS)

POOL = {int(line.split()[3]) for line in (ROOT / f"{BASIS.lower()}.ordered").open()}
COUNTS = Counter(((mask & -mask).bit_length() - 1) // 30 if mask else 0 for mask in POOL)
PREFIX = (
    f"import Medium{BASIS}ExplicitStarData\n"
    "import ExplicitStarShardAppend\n"
    "open SKEFTHawking.FaultTolerance.CircuitFaultDistance\n"
    f"open Medium{BASIS}StaticLinearStar\n"
)

def compile_proof(name, expr, tactic, imports=()):
    lean_file = OUTPUT / f"{name}.lean"
    artifact = lean_file.with_suffix(".olean")
    text = PREFIX
    if imports:
        lines = PREFIX.splitlines(keepends=True)
        text = "".join(lines[:2]) + "".join(f"import {i}\n" for i in imports) + "".join(lines[2:])
    text += f"theorem {name}.checked : checkStaticLinearStarShard buckets ({expr}) = true := by\n{tactic}\n"
    text += f"#print axioms {name}.checked\n"
    lean_file.write_text(text)
    start = monotonic()
    with lean_file.with_suffix(".log").open("w") as log:
        try:
            result = subprocess.run(
                ["lean", f"--root={OUTPUT}", "-o", str(artifact), str(lean_file)],
                stdout=log, stderr=subprocess.STDOUT, timeout=125,
            )
            checked = result.returncode == 0 and artifact.is_file()
        except subprocess.TimeoutExpired:
            print("kernel replay timeout in split", file=log)
            checked = False
    print(name, "PASS" if checked else "FAIL", round(monotonic()-start, 2), flush=True)
    return checked

def prove(name, expr, n, try_direct=True):
    if try_direct and compile_proof(name, expr, "  decide +kernel"):
        return True
    if n <= 1:
        return False
    size = n // 2
    first, second = name + "First", name + "Second"
    if not prove(first, f"({expr}).take {size}", size):
        return False
    if not prove(second, f"({expr}).drop {size}", n-size):
        return False
    return compile_proof(
        name, expr,
        f"  exact checkStaticLinearStarShard_of_split (size := {size}) {first}.checked {second}.checked",
        imports=(first, second),
    )

success = True
for block in BLOCKS:
    name = f"Medium{BASIS}StarBlock{block:02}"
    if (OUTPUT / f"{name}.olean").exists():
        print("kept", name, flush=True)
        continue
    success &= prove(name, f"explicitStarHubChunk buckets 30 {block}", COUNTS[block], try_direct=False)
sys.exit(0 if success else 1)
