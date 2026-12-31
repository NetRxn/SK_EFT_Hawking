"""Managed CLI admission and pinned recovery against local Git remotes."""
from pathlib import Path

from scripts.lean_slots import cli
from tests.lean_slot_fixtures import _fresh_commit, _fresh_upstream, run, slot_repo  # noqa: F401


def test_freshness_real_cli_admission_and_release_boundary(slot_repo, tmp_path, monkeypatch, capsys):
    c, repo, _ = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    c.build()
    monkeypatch.setattr(cli, "managed_workspace", lambda _: True)
    from scripts.lean_slots import freshness as f
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    monkeypatch.setattr(f, "_port_open", lambda *_: False)
    inv = str(c.inventory.source)
    target = _fresh_commit(writer, "lean/Test.lean", "-- new\n")
    args = ["--inventory", inv]
    # A write can become uncertain between observation and grant.
    observe = f.admission_snapshot
    def unresolved(*a, **kw):
        snapshot = observe(*a, **kw)
        c.publication_pending_path().touch()
        return snapshot
    with monkeypatch.context() as m:
        m.setattr(f, "admission_snapshot", unresolved)
        assert cli.main(args + ["acquire", "--slot", "1", "--client", "codex",
                                "--base-ref", "main"]) == 2
        assert "publication unresolved" in capsys.readouterr().err
        assert c.inventory.lease(1, required=False) is None
        original = Path.lstat
        def unavailable(path, *a, **kw):
            if path == c.publication_pending_path():
                raise OSError("lookup unavailable")
            return original(path, *a, **kw)
        m.setattr(Path, "lstat", unavailable)
        assert cli.main(args + ["acquire", "--slot", "1", "--client", "codex",
                                "--base-ref", "main"]) == 2
        assert "cannot establish upstream publication status" in capsys.readouterr().err
        assert c.inventory.lease(1, required=False) is None
    c.publication_pending_path().unlink()
    assert cli.main(args + ["acquire", "--slot", "1", "--client", "codex",
                            "--base-ref", "main"]) == 0
    lease = c.inventory.lease(1)
    assert lease["base_sha"] == target
    assert cli.main(args + ["prepare", "--slot", "1"]) == 0
    newer = _fresh_commit(writer, "lean/Test.lean", "-- further\n")
    # Force the later upstream observation while a live lease protects the base.
    assert cli.main(args + ["freshness", "--refresh", "--force-fetch"]) == 1
    assert c.inventory.lease(1)["base_sha"] == target
    assert cli.main(args + ["release", "--slot", "1"]) == 0
    assert run(repo, "git", "rev-parse", "HEAD") == newer
    assert c.inventory.lease(1, required=False) is None


def test_freshness_explicit_pinned_cli_only_with_exact_clean_local_epoch(slot_repo, tmp_path, monkeypatch, capsys):
    c, repo, _ = slot_repo
    _fresh_upstream(repo, tmp_path, "public")
    old = run(repo, "git", "rev-parse", "HEAD")
    c.build()
    monkeypatch.setattr(cli, "managed_workspace", lambda _: True)
    from scripts.lean_slots import freshness as f
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    monkeypatch.setattr(f, "_port_open", lambda *_: False)
    run(repo, "git", "remote", "set-url", "origin", str(tmp_path / "missing.git"))
    args = ["--inventory", str(c.inventory.source), "acquire",
            "--slot", "1", "--client", "codex", "--base-ref", "main"]
    assert cli.main(args) == 2
    c.publication_pending_path().symlink_to("missing")
    assert cli.main(args + ["--allow-pinned"]) == 2
    assert "publication unresolved" in capsys.readouterr().err
    assert c.inventory.lease(1, required=False) is None
    c.publication_pending_path().unlink()
    assert cli.main(args + ["--allow-pinned"]) == 0
    assert c.inventory.lease(1)["base_sha"] == old
    admitted = c.inventory.lease(1)["freshness_admission"]
    assert admitted["base_sha"] == old and admitted["disposition"] == "explicit-pinned"
    assert admitted["upstream_sha"] is None and admitted["epoch_id"]
    c.release(1)
    (repo / "README.md").write_text("dirty primary")
    assert cli.main(args + ["--allow-pinned"]) == 2
    assert c.inventory.lease(1, required=False) is None
