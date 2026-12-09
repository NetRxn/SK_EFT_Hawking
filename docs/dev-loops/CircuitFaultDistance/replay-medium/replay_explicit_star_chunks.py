"""Compile the anchor check and each explicit medium star chunk independently."""
from pathlib import Path
import subprocess
import sys
from time import monotonic

basis = sys.argv[1].upper()
assert basis in {"X", "Z"}
output = Path(sys.argv[2])
output.mkdir(exist_ok=True)
data = f"Medium{basis}ExplicitStarData"
namespace = f"Medium{basis}StaticLinearStar"
prefix = (
    f"import {data}\n"
    "open SKEFTHawking.FaultTolerance.CircuitFaultDistance\n"
    f"open {namespace}\n"
)

def check(name, formula):
    module = output / f"{name}.lean"
    olean = module.with_suffix(".olean")
    log = module.with_suffix(".log")
    claim = prefix + f"\ntheorem {name}.checked : {formula} := by\n  decide +kernel\n"
    claim += f"#print axioms {name}.checked\n"
    if olean.exists() and module.exists() and module.read_text() == claim:
        print("kept", name, flush=True)
        return True
    module.write_text(claim)
    start = monotonic()
    with log.open("w") as report:
        try:
            run = subprocess.run(
                ["lean", f"--root={output}", "-o", str(olean), str(module)],
                stdout=report, stderr=subprocess.STDOUT, timeout=210,
            )
            passed = run.returncode == 0 and olean.is_file()
        except subprocess.TimeoutExpired:
            print("kernel replay timeout", file=report)
            passed = False
    print(name, "PASS" if passed else "FAIL", round(monotonic() - start, 2), "s", flush=True)
    return passed

requested = [int(text) for text in sys.argv[3:]]
assert all(0 <= block < 35 for block in requested)
results = [] if requested else [check(f"Medium{basis}StarAnchors", "checkStaticStarAnchors buckets = true")]
for block in requested or range(35):
    results.append(check(
        f"Medium{basis}StarBlock{block:02}",
        f"checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 {block}) = true",
    ))
print(basis, sum(results), "of", len(results), "checks passed", flush=True)
sys.exit(0 if all(results) else 1)
