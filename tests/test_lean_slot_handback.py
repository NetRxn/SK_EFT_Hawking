"""Exercise interrupted returns on real linked Git worktrees."""
import pytest

from scripts.lean_slots import handback, freshness
from scripts.lean_slots.state import SlotError
from tests.lean_slot_fixtures import _fresh_commit, _stale_peer_fixture, commit, run
from tests.lean_slot_fixtures import downstream_repo, slot_repo  # noqa: F401


@pytest.fixture()
def prepared(slot_repo, monkeypatch):
    c, _, wts = slot_repo
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID")
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "original")
    c.build()
    c.acquire(1, client="codex", base_ref="main")
    c.prepare(1)
    return c, wts[0]


@pytest.mark.parametrize("stage", ["intent", "retained", "restored", "reclaim"])
def test_recovery_at_every_boundary(prepared, stage, monkeypatch):
    c, wt = prepared
    commit(wt, "lean/A.lean", "example : 1 = 1 := rfl")
    head = commit(wt, "lean/B.lean", "example : 2 = 2 := rfl")
    lease = c.ready(1)

    def crash(*args):
        raise OSError("interruption")

    with monkeypatch.context() as patch:
        if stage == "intent":
            patch.setattr(handback, "_retain", crash)
        elif stage == "retained":
            patch.setattr(c, "_replace_lake", crash)
        else:
            patch.setattr(c, "_restore_paired_backend", crash)
        with pytest.raises(OSError, match="interruption"):
            c.handback(1)
    state = c.inventory.lease(1)
    assert state["state"] == "HANDING_BACK"
    item = state["handback"]
    assert item["head"] == head
    assert run(wt, "git", "rev-parse", "HEAD") == (
        head if stage in ("intent", "retained") else lease["base_sha"])
    with pytest.raises(SlotError):
        c.release(1)
    with pytest.raises(SlotError, match="epoch"):
        c.build()
    if stage == "reclaim":
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "replacement")
        with pytest.raises(SlotError, match="owner mismatch"):
            c.handback(1)
        with pytest.raises(SlotError, match="confirm-owner-gone"):
            c.reclaim(1)
        c.reclaim(1, confirm_owner_gone=True)
    else:
        assert c.handback(1) == item
    assert c.pending()["results"] == [item]
    assert c.inventory.lease(1, required=False) is None
    assert run(wt, "git", "rev-parse", "HEAD") == lease["base_sha"]
    assert run(c.repo, "git", "rev-parse", item["ref"]) == head
    run(c.repo, "git", "merge", "--ff-only", item["ref"])
    assert not c.pending()["results"]


@pytest.mark.parametrize("fault", ["history", "dirty", "moved", "epoch", "other", "lakefile", "symbolic"])
def test_return_preserves_slot_on_invalid_inputs(prepared, fault):
    c, wt = prepared
    if fault == "history":
        commit(wt, "README.md", "unrelated")
        commit(wt, "README.md", "slot fixture\n")
    path = {"other": "outside.lean", "lakefile": "lean/lakefile.lean"}.get(fault, "lean/A.lean")
    head = commit(wt, path, "example : True := True.intro")
    lease = c.ready(1)
    if fault == "dirty":
        (wt / path).write_text("local changes")
    elif fault == "moved":
        head = commit(wt, "lean/B.lean", "new")
    elif fault == "epoch":
        lease["prepared_epoch"] = "0" * 64
        c.inventory.save_lease(1, lease)
    elif fault == "symbolic":
        item = handback._record(c, 1, lease["base_sha"], None, lease["prepared_epoch"], head)
        run(wt, "git", "symbolic-ref", item["ref"], "refs/heads/" + lease["branch"])
    with pytest.raises(SlotError):
        c.handback(1)
    assert run(wt, "git", "rev-parse", "HEAD") == head
    assert (wt / path).exists()
    assert c.inventory.lease(1)["state"] in {"HANDING_BACK", "READY_TO_ABSORB"}
    assert c._primary_sha("main") == lease["base_sha"]


@pytest.mark.parametrize("mixed", [False, True])
def test_align_published_while_idle_only(downstream_repo, tmp_path, monkeypatch, mixed):
    c, public, _, _, dw, pw, _, _ = _stale_peer_fixture(downstream_repo, tmp_path, monkeypatch)
    monkeypatch.setattr(freshness, "_host_idle", lambda _: None)
    monkeypatch.setattr(freshness, "_port_open", lambda *_: False)
    check = freshness.check
    grant = public.acquire(1, client="codex", base_ref="main")
    docs = _fresh_commit(dw, "docs/b.md", "new")
    upstream = _fresh_commit(pw, "lean/P.lean", "example : True := trivial") if mixed else grant["base_sha"]
    with pytest.raises(SlotError, match="requires"):
        check(c, refresh=True, align_published=True)
    assert check(c, refresh=True, force_fetch=True, align_published=True)["disposition"] == "deferred"
    assert public._primary_sha("main") == grant["base_sha"]
    public.release(1)
    result = check(c, refresh=True, force_fetch=True, align_published=not mixed)
    assert result["disposition"] == "refreshed"
    assert all(row["epoch_matches"] for row in result["repositories"])
    assert (public._primary_sha("main"), c._primary_sha("main")) == (upstream, docs)
    c.acquire(2, client="codex", base_ref="main")
    assert c.prepare(2)["public_dependency_sha"] == upstream
    c.release(2)


def test_same_role_rolling_ready_survives_local_absorb(downstream_repo, tmp_path, monkeypatch):
    _, c, *_ = _stale_peer_fixture(downstream_repo, tmp_path, monkeypatch)
    for n in (1, 2):
        c.acquire(n, client="codex", base_ref="main")
        c.prepare(n)
        commit(c.inventory.worktree(n), f"lean/A{n}.lean", "example : True := trivial")
        c.ready(n, local_integration=n == 1)
    with pytest.raises(SlotError, match="use handback"):
        c.absorb(1)
    for n in (2, 1):
        c.handback(n)
    assert len(c.pending()["results"]) == 2


def test_unobservable_process_is_not_absence(slot_repo, monkeypatch):
    import os
    c, _, _ = slot_repo
    c.acquire(1, client="codex", base_ref="main")

    def denied(pid, sig):
        assert sig == 0
        raise PermissionError

    monkeypatch.setattr(os, "kill", denied)
    with pytest.raises(SlotError, match="cannot verify"):
        c.reclaim(1)
    assert c.inventory.lease(1)["state"] == "ACQUIRED"
