"""Small mandatory failure/concurrency controls for sharded graph storage."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
import subprocess
from unittest.mock import patch
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import lean_dep_store as store


def row(name, module):
    return {"name": name, "module": module, "kind": "theorem", "type": "∀ n, n = n"}


class TestShardedGraph(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.legacy = Path(self.temp.name) / "lean_deps.json"
        self.rows = [row("p", "SKEFTHawking.A"), row("q", "SKEFTHawking.B"), row("r", "SKEFTHawking.A")]
        self.directory = self.legacy.parent / store.SHARD_DIR

    def test_roundtrip_and_unchanged_shard_not_written(self):
        store.write(self.legacy, self.rows)
        self.assertEqual(store.read(self.legacy), self.rows)
        self.assertEqual(store.canonical_bytes(self.legacy), store.serialize_deps(self.rows).encode())
        filename = self.directory / (store._route(self.rows[0]["module"]) + ".jsonl")
        changed = [self.rows[0], self.rows[1], row("renamed", "SKEFTHawking.C")]
        store.write(self.legacy, changed)
        self.assertEqual(store.read(self.legacy), changed)
        stamp = {p: p.stat().st_mtime_ns for p in self.directory.iterdir()}
        store.write(self.legacy, changed)
        self.assertEqual({p: p.stat().st_mtime_ns for p in self.directory.iterdir()}, stamp)
        self.assertTrue(filename.exists())

    def test_missing_damage_and_cache_fallback_never_pass(self):
        self.legacy.write_text("[]\n")
        store.write(self.legacy, self.rows)
        path = self.directory / (store._route(self.rows[0]["module"]) + ".jsonl")
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(store.IntegrityError, "checksum mismatch"):
            store.read(self.legacy)
        path.unlink()
        with self.assertRaisesRegex(store.IntegrityError, "Missing"):
            store.read(self.legacy)
        (self.directory / store.MANIFEST).unlink()
        with self.assertRaises(store.IntegrityError):
            store.read(self.legacy)

    def _rewrite_shard(self, bucket, rows):
        raw = b"".join(store._line(r) + b"\n" for r in rows)
        (self.directory / f"{bucket}.jsonl").write_bytes(raw)
        path = self.directory / store.MANIFEST
        m = json.loads(path.read_bytes())
        m["shards"][bucket] = {"sha256": store._sha(raw), "rows": len(rows)}
        path.write_text(json.dumps(m))

    def test_hash_valid_wrong_routing_duplicate_and_reorder(self):
        one = self.rows[0]
        mod2 = next(f"M{k}" for k in range(100) if store._route(f"M{k}") != store._route(one["module"]))
        other = row("r", mod2)
        store.write(self.legacy, [one, other])
        b = store._route(mod2)
        self._rewrite_shard(b, [one])
        with self.assertRaisesRegex(store.IntegrityError, "misrouted"):
            store.read(self.legacy)
        self._rewrite_shard(b, [row("p", mod2)])
        with self.assertRaisesRegex(store.IntegrityError, "across shards"):
            store.read(self.legacy)
        self._rewrite_shard(b, [other, row("q", mod2)])
        with self.assertRaisesRegex(store.IntegrityError, "disordered"):
            store.read(self.legacy)

    def test_published_manifest_is_the_mtime_and_memo_input(self):
        from validation import _memo
        from validation.checks import freshness as fr
        import validate_helpers as h

        store.write(self.legacy, self.rows)
        output = self.legacy.parent / "output"
        output.write_text("published")
        os.utime(output, (1, 1))
        actual = self.directory / store.MANIFEST
        self.assertEqual(fr._effective_input(self.legacy), actual)
        with patch.object(fr, "_COUNTS_SOURCES", [self.legacy]), patch.object(h, "COUNTS_JSON_PATH", output), patch.object(h, "COUNTS_TEX_PATH", output):
            self.assertEqual(fr._counts_is_stale(), (True, "manifest.json newer than counts.json"))
        with patch.object(fr, "_TABLES_SOURCES", [self.legacy]), patch.object(fr, "_tables_specs", return_value=[output]), patch.object(fr, "_tables_outputs", return_value=[output]):
            self.assertEqual(fr._tables_is_stale(), (True, "manifest.json newer than oldest output"))
        graph = self.legacy.parent / "lean"
        graph.mkdir()
        self.directory.rename(graph / store.SHARD_DIR)
        with patch.object(h, "PROJECT_ROOT", self.legacy.parent):
            first = _memo.lean_snapshot_fingerprint()
            shard = graph / store.SHARD_DIR / "0.jsonl"
            shard.write_bytes(shard.read_bytes() + b" ")
            self.assertNotEqual(first, _memo.lean_snapshot_fingerprint())

    def test_clean_subprocess_package_import_and_script_mode(self):
        root = Path(__file__).resolve().parents[2]
        env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
        for args in (
            ["-c", "from scripts.extract_lean_deps import load_lean_deps; import scripts.build_graph"],
            ["scripts/extract_lean_deps.py", "--help"],
        ):
            subprocess.run([sys.executable, *args], check=True, cwd=root, env=env, capture_output=True)

    def test_graph_build_reuses_once_then_revalidates_after_scope(self):
        import build_graph as graph
        from scripts import extract_lean_deps as extractor

        store.write(self.legacy, self.rows)
        with patch.object(extractor, "JSON_PATH", self.legacy), patch.object(
            extractor, "_needs_refresh", return_value=False
        ), patch.object(extractor.store, "read", wraps=extractor.store.read) as read:
            with graph._build_memo_scope():
                one = graph._lean_snapshot_within_build(lambda: self.fail("unexpected loader"))
                two = graph._lean_snapshot_within_build(lambda: self.fail("unexpected loader"))
                self.assertEqual(one, self.rows)
                self.assertIs(one, two)
                self.assertEqual(read.call_count, 1)
            self.assertEqual(graph._lean_snapshot_within_build(lambda: "standalone"), "standalone")

            path = self.directory / (store._route(self.rows[0]["module"]) + ".jsonl")
            path.write_bytes(path.read_bytes() + b" ")
            with self.assertRaisesRegex(extractor.store.IntegrityError, "checksum mismatch"):
                with graph._build_memo_scope():
                    graph._lean_snapshot_within_build(lambda: self.fail("unexpected loader"))
            revised = [row("different", "SKEFTHawking.A")]
            store.write(self.legacy, revised)
            with graph._build_memo_scope():
                self.assertEqual(graph._lean_snapshot_within_build(lambda: self.fail("unexpected loader")), revised)
            self.assertEqual(read.call_count, 3)

    def test_readers_never_observe_mixed_generations(self):
        store.write(self.legacy, self.rows)
        changed = [row("p1", "SKEFTHawking.A"), row("q1", "SKEFTHawking.B")]
        def writer():
            for i in range(20):
                store.write(self.legacy, self.rows if i % 2 else changed)
        def reader():
            for _ in range(40):
                self.assertIn(store.read(self.legacy), (self.rows, changed))
        with ThreadPoolExecutor(max_workers=3) as workers:
            jobs = [workers.submit(f) for f in (writer, reader, reader)]
            for job in jobs:
                job.result()


if __name__ == "__main__":
    unittest.main()
