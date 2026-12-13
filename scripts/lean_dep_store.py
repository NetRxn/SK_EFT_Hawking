"""Read and publish the canonical Lean dependency graph as verified text shards."""

from contextlib import contextmanager
import fcntl
from hashlib import sha256
from heapq import merge
import json
import os
from pathlib import Path
from tempfile import NamedTemporaryFile

BUCKETS = "0123456789abcdef"
SHARD_DIR = "lean_deps_shards"
MANIFEST = "manifest.json"
_CANONICAL = Path(__file__).resolve().parents[1] / "lean" / "lean_deps.json"


class IntegrityError(RuntimeError):
    """A sharded snapshot is corrupt or incomplete; do not fall back."""


def _sha(raw):
    return sha256(raw).hexdigest()


def _route(module):
    return _sha(module.encode())[0]


def _line(row):
    return json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")


def _array(lines):
    body = b",\n".join(lines)
    return b"[\n" + body + b"\n]\n" if body else b"[]\n"


def serialize_deps(rows):
    return _array(_line(row) for row in rows).decode("ascii")


def storage_path(legacy):
    directory = legacy.parent / SHARD_DIR
    if legacy.name == "lean_deps.json" and (
        directory.exists() or directory.is_symlink() or legacy.resolve() == _CANONICAL
    ):
        return directory / MANIFEST
    return legacy


def present(legacy):
    path = storage_path(legacy)
    return path.is_file() or path != legacy


def coordination_lock_path(directory):
    """Return the worktree's synchronization path, not a graph data input."""
    key = _sha(os.fsencode(directory.resolve()))
    return Path("/tmp") / f"skeft-deps-{os.getuid()}-{key}.lock"


@contextmanager
def _locked(directory, *, writing=False):
    # Same physical worktree, same lock; readers need no checkout writes.
    fd = os.open(coordination_lock_path(directory), os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX if writing else fcntl.LOCK_SH)
        yield
    finally:
        os.close(fd)


def _unique(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise IntegrityError(f"Duplicate JSON key in Lean snapshot: {key}")
        obj[key] = value
    return obj


def _bad_constant(value):
    raise IntegrityError(f"Invalid JSON value in Lean snapshot: {value}")


def _parse(raw):
    return json.loads(raw, object_pairs_hook=_unique, parse_constant=_bad_constant)


def _name(row):
    if not isinstance(row, dict) or not all(
        isinstance(row.get(k), str) and row[k] for k in ("name", "module", "kind")
    ):
        raise IntegrityError("Unnamed or incomplete Lean declaration.")
    return row["name"]


def _read_shards(directory, fingerprint):
    try:
        with _locked(directory):
            manifest = _parse((directory / MANIFEST).read_bytes())
            if fingerprint != _CANONICAL.with_suffix(".json.hash") and not fingerprint.exists():
                source = None
            else:
                source = fingerprint.read_text(encoding="ascii").strip()
            if not isinstance(manifest, dict) or manifest.get("source_fingerprint") != source:
                raise IntegrityError("Lean dependency manifest and source fingerprint disagree.")
            entries = manifest.get("shards") if isinstance(manifest, dict) else None
            if not isinstance(entries, dict) or set(entries) != set(BUCKETS) or manifest.get("schema") != 1:
                raise IntegrityError("Invalid Lean dependency manifest.")
            expected = {f"{b}.jsonl" for b in BUCKETS}
            if {p.name for p in directory.glob("*.jsonl")} != expected:
                raise IntegrityError("Missing or unexpected Lean dependency shards.")
            streams = []
            for bucket in BUCKETS:
                path = directory / f"{bucket}.jsonl"
                meta = entries[bucket]
                raw = path.read_bytes()
                if not isinstance(meta, dict) or meta.get("sha256") != _sha(raw):
                    raise IntegrityError(f"Lean dependency checksum mismatch: {path.name}")
                lines = raw.split(b"\n")
                if lines.pop() != b"" or meta.get("rows") != len(lines):
                    raise IntegrityError(f"Lean dependency framing/count mismatch: {path.name}")
                records = []
                previous = ""
                for line in lines:
                    row = _parse(line)
                    name = _name(row)
                    if name <= previous or _route(row["module"]) != bucket:
                        raise IntegrityError(f"Duplicate, disordered or misrouted Lean declaration: {name}")
                    records.append((name, row, line))
                    previous = name
                streams.append(records)
            previous = ""
            rows, lines = [], []
            for name, row, line in merge(*streams, key=lambda entry: entry[0]):
                if name <= previous:
                    raise IntegrityError(f"Duplicate Lean declaration across shards: {name}")
                previous = name
                rows.append(row)
                lines.append(line)
            raw = _array(lines)
            if manifest.get("rows") != len(rows) or manifest.get("canonical_sha256") != _sha(raw):
                raise IntegrityError("Reconstructed Lean dependency snapshot differs from manifest.")
            return rows, raw
    except (OSError, ValueError) as exc:
        raise IntegrityError(f"Unreadable Lean dependency snapshot: {exc}") from exc


def read(legacy):
    """Read a verified snapshot without invoking Lean (legacy fixtures supported)."""
    path = storage_path(legacy)
    return json.loads(path.read_bytes()) if path == legacy else _read_shards(path.parent, legacy.with_suffix(".json.hash").resolve())[0]


def canonical_bytes(legacy):
    """Reassemble the exact, line-oriented legacy JSON bytes."""
    path = storage_path(legacy)
    return path.read_bytes() if path == legacy else _read_shards(path.parent, legacy.with_suffix(".json.hash").resolve())[1]


def _replace(path, raw):
    if path.is_file() and path.read_bytes() == raw:
        return
    temporary = None
    try:
        with NamedTemporaryFile(dir=path.parent, delete=False) as f:
            temporary = Path(f.name)
            f.write(raw)
        temporary.chmod(0o644)
        temporary.replace(path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def write(legacy, rows, *, source_fingerprint=None):
    """Publish a validated graph under the shared worktree publication lock."""
    directory = legacy.parent / SHARD_DIR
    parts = {b: [] for b in BUCKETS}
    canonical = []
    previous = ""
    for row in rows:
        name = _name(row)
        if name <= previous:
            raise IntegrityError(f"Duplicate or disordered Lean declaration: {name}")
        previous = name
        line = _line(row)
        canonical.append(line)
        parts[_route(row["module"])].append(line)
    packed = {b: b"".join(line + b"\n" for line in part) for b, part in parts.items()}
    if max(map(len, packed.values())) > 50 * 1024 * 1024:
        raise IntegrityError("Lean dependency shard exceeded 50 MiB; revise routing before publication.")
    manifest = {
        "schema": 1, "rows": len(rows), "canonical_sha256": _sha(_array(canonical)),
        "source_fingerprint": source_fingerprint,
        "shards": {b: {"rows": len(parts[b]), "sha256": _sha(raw)} for b, raw in packed.items()},
    }
    with _locked(directory, writing=True):
        directory.mkdir(exist_ok=True)
        for b, raw in packed.items():
            _replace(directory / f"{b}.jsonl", raw)
        _replace(directory / MANIFEST,
                 (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("ascii"))
        if source_fingerprint is not None:
            _replace(legacy.with_suffix(".json.hash"), source_fingerprint.encode("ascii"))
