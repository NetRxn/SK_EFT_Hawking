"""Guards for the dashboard graph cache's staleness key.

WHAT THEY PROTECT
-----------------
`_graph_fingerprint` decides when the dashboard rebuilds its graph. The graph
embeds a ReviewFinding node per finding and applies the supersession ledger's
status overrides, so filing a finding — or closing one through
`close_finding.py` — must invalidate the cache. A key that misses an input fails
silently and in the green direction: the dashboard serves a pre-change finding
set with nothing to indicate it.

⛔ The key must stay derived from what the build actually reads. A hand-listed
set of inputs is correct only until someone adds one.

WHY MOST OF THESE ASSERT THE KEY AND ONE ASSERTS THE CACHE
----------------------------------------------------------
A full rebuild is ~7.4 s, so proving every invalidation end-to-end would cost a
minute. Asserting "the fingerprint moved" is, strictly, asserting a PROXY for
"the cache rebuilds" — so exactly one test
(`test_a_newly_filed_finding_reaches_the_dashboard_graph`) goes the whole way
through `get_cached_graph` and requires the node to appear in the served graph.
That one covers the seam; the rest are cheap assertions on the key it depends
on. Deleting the end-to-end test would leave the others provable by a
fingerprint that nothing consumes.
"""
from __future__ import annotations

import sys
from contextlib import contextmanager
from importlib.util import cache_from_source
from pathlib import Path

import pytest

PROJECT_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT_ROOT / "scripts"))

import provenance_dashboard as pd  # noqa: E402

REVIEWS = PROJECT_ROOT / "papers" / "AutomatedReviews"
LEDGER = PROJECT_ROOT / "docs" / "review_finding_supersessions.json"


@pytest.fixture(scope="module")
def warmed():
    """One real build, so a read set exists. Everything else keys off it."""
    pd.app.config["PG_SYNC_ENABLED"] = False
    pd.get_cached_graph(sync_pg=False)
    assert pd._READ_SET["paths"], "no read set was captured — nothing below is meaningful"
    return pd._graph_fingerprint()


class TestTheKeyCoversTheReviewCorpus:
    """The specific inputs the old hand-listed key missed."""

    def test_the_review_corpus_is_in_the_watched_read_set(self, warmed):
        watched = pd._READ_SET["paths"]
        assert any("AutomatedReviews" in p for p in watched), (
            "no review document is watched — this is the original defect")
        assert any("review_finding_supersessions" in p for p in watched), (
            "the supersession ledger is not watched — closing a finding would "
            "not invalidate the cache")

    def test_editing_a_review_document_moves_the_key(self, warmed):
        before = pd._graph_fingerprint()          # NOT `warmed` — see the note below
        sorted(REVIEWS.glob("*/*.md"))[-1].touch()
        assert pd._graph_fingerprint() != before

    def test_editing_the_ledger_moves_the_key(self, warmed):
        before = pd._graph_fingerprint()
        LEDGER.touch()
        assert pd._graph_fingerprint() != before


class TestTheKeyCoversFilesThatDoNotExistYet:
    """The ancestor-directory leg.

    ⛔ Watching each read file's IMMEDIATE parent is not enough: findings live in
    `papers/AutomatedReviews/<date>/*.md`, so the immediate parents are the
    `<date>` directories and `papers/AutomatedReviews/` itself goes unwatched —
    leaving a brand-new `<date>/`, which is what filing a finding creates,
    invalidating nothing.
    """

    def test_the_corpus_root_itself_is_watched(self, warmed):
        assert str(REVIEWS) in pd._READ_SET["dirs"], (
            "papers/AutomatedReviews/ is not watched as a directory, so a newly "
            "filed finding in a new dated subdirectory cannot move the key")

    def test_creating_a_new_finding_directory_moves_the_key(self, warmed):
        """⛔ Take the baseline HERE, never from the module-scoped `warmed`.

        Earlier tests in this file touch files, so `warmed` has already moved for
        reasons of its own and an assertion against it holds no matter what this
        test did — green even under the immediate-parent-only defect it exists to
        catch. Only a baseline captured immediately before the change attributes
        the movement to the change.
        """
        from seed_journal import seeded_directory
        before = pd._graph_fingerprint()
        with seeded_directory(REVIEWS / "2026-08-14-key-coverage-probe",
                              reason="a new dated review directory must move the "
                                     "dashboard's graph key"):
            assert pd._graph_fingerprint() != before, (
                "a new dated directory did not move the key — paths alone cannot "
                "see a file that did not exist at the last build")


class TestTheCacheStillCaches:
    """Non-vacuity in the other direction: a key that never matches would pass
    every test above and make the cache useless."""

    def test_cold_lean_snapshot_tracks_data_but_not_coordination(self, tmp_path, monkeypatch):
        from lean_dep_store import BUCKETS, MANIFEST, SHARD_DIR, coordination_lock_path, read, write

        tmp_path = tmp_path.resolve()
        graph = tmp_path / "lean" / "lean_deps.json"
        graph.parent.mkdir()
        directory = graph.parent / SHARD_DIR
        fingerprint = "a" * 64
        snapshot = [{"name": "test", "module": "Fixture", "kind": "theorem"}]
        write(graph, snapshot, source_fingerprint=fingerprint)

        # Use an independent fresh lock while leaving the production lock logic
        # intact; this also avoids deleting any shared lock inode.
        import lean_dep_store as store
        lock = tmp_path / coordination_lock_path(directory).name
        monkeypatch.setattr(store, "coordination_lock_path", lambda _: lock)
        monkeypatch.setattr(pd, "coordination_lock_path", lambda _: lock)
        monkeypatch.setattr(pd, "PROJECT_ROOT", tmp_path)
        monkeypatch.setattr(pd, "_READ_SET", {"paths": None, "dirs": None})
        assert not lock.exists()
        with pd._record_build_reads():
            assert read(graph) == snapshot
        assert lock.exists()
        watched = {p for p in pd._READ_SET["paths"] if Path(p).is_relative_to(tmp_path.resolve())}
        assert watched == {
            str(directory / MANIFEST), str(graph.with_suffix(".json.hash")),
            *(str(directory / f"{b}.jsonl") for b in BUCKETS),
        }

    def test_an_unchanged_tree_keeps_the_key_stable(self, warmed, tmp_path, monkeypatch):
        assert pd._graph_fingerprint() == pd._graph_fingerprint()

        source = tmp_path / "module.py"
        source.write_text("VALUE = 1\n")
        bytecode = Path(cache_from_source(str(source)))
        monkeypatch.setattr(pd, "_READ_SET", {"paths": None, "dirs": None})
        # A cold import probes for bytecode, reads source, then caches the bytecode.
        with pd._record_build_reads():
            with pytest.raises(FileNotFoundError):
                bytecode.read_bytes()
            source.read_bytes()
        before = pd._graph_fingerprint()
        assert pd._graph_fingerprint() == before
        with pd._record_build_reads():
            with pytest.raises(FileNotFoundError):
                bytecode.read_bytes()
            source.read_bytes()
            bytecode.parent.mkdir(parents=True)
            scratch = bytecode.with_suffix(".pyc.123")
            scratch.write_bytes(b"")
            scratch.replace(bytecode)
        assert str(source.resolve()) in pd._READ_SET["paths"]
        assert str(bytecode.resolve()) not in pd._READ_SET["paths"]
        assert str(scratch.resolve()) not in pd._READ_SET["paths"]
        after = pd._graph_fingerprint()
        assert pd._graph_fingerprint() == after
        source.write_text("VALUE = 100\n")
        assert pd._graph_fingerprint() != after

    def test_an_unchanged_tree_serves_the_cached_object(self, warmed):
        first = pd.get_cached_graph(sync_pg=False)
        second = pd.get_cached_graph(sync_pg=False)
        assert first is second, "the cache rebuilt although nothing changed"


class TestTheFailSafeDirection:

    def test_no_read_set_yields_a_key_that_cannot_match(self, warmed):
        """Before the first build, and after any unrecordable or raced build.

        ⚠️ Must not be `None`: `_GRAPH_CACHE['fingerprint']` is initialised to
        `None`, so a `None` key would compare equal to an empty cache and turn
        the cold-start miss into a hit.
        """
        saved = pd._READ_SET["paths"], pd._READ_SET["dirs"]
        pd._READ_SET["paths"], pd._READ_SET["dirs"] = None, None
        try:
            a, b = pd._graph_fingerprint(), pd._graph_fingerprint()
            assert a != b, "the no-read-set key matched itself — the cold cache would hit"
            assert a is not None and b is not None
        finally:
            pd._READ_SET["paths"], pd._READ_SET["dirs"] = saved


def test_waiting_request_uses_the_fingerprint_published_by_prewarm(monkeypatch):
    import build_graph

    graph = {"nodes": []}
    warmed_key = ("warm",)
    cache = {"graph": None, "fingerprint": None}

    @contextmanager
    def acquire_after_prewarm():
        cache.update(graph=graph, fingerprint=warmed_key)
        yield

    def unexpected_rebuild(**kwargs):
        pytest.fail("the request rebuilt the graph just published by prewarm")

    monkeypatch.setattr(pd, "_GRAPH_CACHE_LOCK", acquire_after_prewarm())
    monkeypatch.setattr(pd, "_GRAPH_CACHE", cache)
    monkeypatch.setattr(pd, "_graph_fingerprint", lambda: cache["fingerprint"] or ("cold",))
    monkeypatch.setattr(build_graph, "build_graph_json", unexpected_rebuild)
    assert pd.get_cached_graph(sync_pg=False) is graph


class TestTheSeam:
    """The one end-to-end proof, through the real consumer."""

    def test_a_newly_filed_finding_reaches_the_dashboard_graph(self, warmed):
        """PRODUCTION-SEEDED. Writes a real review document, then requires the
        graph the dashboard SERVES to contain its node — not merely that a
        fingerprint moved."""
        import build_graph as bg
        from seed_journal import SEED_MARKER, seeded_artifact

        before = pd.get_cached_graph(sync_pg=False)
        expected = bg.mint_finding_id("2026-08-14-seam-probe", "infra", "1")
        with seeded_artifact(
                REVIEWS / "2026-08-14-seam-probe" / "infra.md",
                "# Seam probe\n\n### 1 — probe finding\n\n"
                "- **Severity:** minor\n- **Lane:** infra\n"
                "- **Observed:** seeded by tests/test_dashboard_graph_cache.py "
                f"<!-- {SEED_MARKER} -->\n",
                reason="a newly filed finding must reach the graph the dashboard SERVES"):
            after = pd.get_cached_graph(sync_pg=False)
            assert after is not before, "the dashboard served its cached graph"
            assert expected in {n["id"] for n in after["nodes"]}, (
                "a finding was filed and the dashboard's graph does not contain it")
        restored = pd.get_cached_graph(sync_pg=False)
        assert expected not in {n["id"] for n in restored["nodes"]}


_COUNT_PAGE_BUILDS = """
import sys
sys.path[:0] = [{root!r}, {root!r} + "/scripts"]
import build_graph
real, builds = build_graph.build_graph_json, []
def counted(*args, **kwargs):
    builds.append(1)
    return real(*args, **kwargs)
build_graph.build_graph_json = counted
import provenance_dashboard as pd
pd.app.config["PG_SYNC_ENABLED"] = False
def refuse(*args):
    raise AssertionError("this test must not write to the database")
build_graph.write_graph_to_pg = pd._schedule_pg_sync = refuse
client = pd.app.test_client()
for _ in range(2):
    before = len(builds)
    response = client.get("/?tab={tab}")
    html = response.get_data(as_text=True)
    assert response.status_code == 200 and {failure!r} not in html
    assert {rendered!r} in html
    print("BUILDS", len(builds) - before)
"""


@pytest.mark.slow
@pytest.mark.parametrize("tab, rendered, failure", [
    ("flow", 'class="data-table flow-coverage"', "failed to build the flow pane"),
    ("bundles", 'class="submission-form"', "failed to load bundle summary"),
])
def test_a_page_request_builds_the_graph_once_and_then_reuses_it(tab, rendered, failure):
    """Fresh interpreter: a reader already imported by another test would hide a
    lazy import that moves the cache key during the first request."""
    import subprocess
    result = subprocess.run(
        [sys.executable, "-B", "-c", _COUNT_PAGE_BUILDS.format(
            root=str(PROJECT_ROOT), tab=tab, rendered=rendered, failure=failure)],
        cwd=PROJECT_ROOT, text=True, capture_output=True, timeout=600)
    assert result.returncode == 0, result.stderr[-4000:]
    assert [line for line in result.stdout.splitlines() if line.startswith("BUILDS")] == [
        "BUILDS 1", "BUILDS 0"]
