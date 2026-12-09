"""Build signature ranges individually and audit their final composition."""
from pathlib import Path
import subprocess
import sys
from time import monotonic

directory = Path(sys.argv[1])
basis = sys.argv[2]
start = monotonic()
parts = sorted(directory.glob(f"Medium{basis}ShortRange*.lean"))
for part in parts:
    artifact = part.with_suffix(".olean")
    if artifact.is_file() and artifact.stat().st_mtime > part.stat().st_mtime:
        continue
    with part.with_suffix(".log").open("w") as log:
        subprocess.run(
            ["lean", f"--root={directory}", "-o", str(artifact), str(part)],
            stdout=log, stderr=subprocess.STDOUT, check=True, timeout=120,
        )
    if not artifact.is_file():
        raise RuntimeError(f"missing verified artifact {artifact}")
    print(part.stem, "PASS", round(monotonic() - start, 2), "s cumulative", flush=True)
subprocess.run(
    ["lean", str(directory / f"VerifiedMedium{basis}Short.lean")], check=True, timeout=150,
)
print(basis, len(parts), "certified ranges", round(monotonic() - start, 2), "s total", flush=True)
