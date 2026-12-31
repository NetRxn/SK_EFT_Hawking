"""Real role-entrypoint freshness contention, exact normal authority preserved."""
from concurrent.futures import ThreadPoolExecutor
from threading import Event
import json

import pytest

from scripts.lean_slots import cli, freshness as f
from scripts.lean_slots.admission import Admission
from scripts.lean_slots.state import DirectoryLockBusy, SlotError
from tests.test_lean_slot_admission import queue_controller
from tests.test_lean_slots import slot_repo, downstream_repo, _fresh_upstream  # noqa: F401


@pytest.mark.parametrize("downstream_repo", ["downstream", "private"], indirect=True)
@pytest.mark.parametrize("fault", ["unpreparable", "dirty"])
def test_flexible_role_skips_unavailable_peer_before_publication(
        downstream_repo, tmp_path, monkeypatch, capsys, fault):
    from tests.test_lean_slots import _stale_peer_fixture, commit, run

    down, public, _, _, writer, _, _, pin = _stale_peer_fixture(
        downstream_repo, tmp_path, monkeypatch)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    monkeypatch.setattr(f, "_port_open", lambda *_: False)
    monkeypatch.setattr(cli.Runtime, "enabled", lambda _: False)
    peer = public.inventory.worktree(1)
    old = run(peer, "git", "rev-parse", "HEAD")
    if fault == "unpreparable":
        down.acquire(2, client="codex", base_ref="main")
        down.prepare(2)
        down.release(2)
        commit(writer, "README.md", "documentation only")
        run(writer, "git", "push", "origin", "main")
        assert f.check(public, force_fetch=True)["disposition"] == "source-equivalent-pinned"
        reason = "no qualified peer preparation"
    else:
        (peer / "preserved.txt").write_text("keep")
        reason = "paired dependency wt1 is dirty"
    with pytest.raises(SlotError, match=reason):
        down.acquire_wait(client="codex", base_ref="main", team="blue", slots=(1,))
    args = ["--inventory", str(down.inventory.source), "acquire", "--slot", "any",
            "--repo-role", down.inventory.repo_role, "--client", "codex", "--base-ref", "main",
            "--team", "blue", "--request-id", "match", "--wait-seconds", "30"]
    capsys.readouterr()
    assert cli.main(args) == 0
    lease = json.loads(capsys.readouterr().out)
    assert lease["slot"] == 2 and lease["public_dependency_sha"] == pin
    assert lease["admission"]["request_id"] == "match"
    assert ("peer_prepare" in lease) is (fault == "dirty")
    assert down.prepare(2)["state"] == "ACTIVE"
    assert run(public.inventory.worktree(2), "git", "rev-parse", "HEAD") == pin
    assert run(peer, "git", "rev-parse", "HEAD") == old
    if fault == "dirty":
        assert (peer / "preserved.txt").read_text() == "keep"
    assert all(down.inventory.lease(n, required=False) is None for n in (1, 3))
    assert Admission(down.inventory).summary()["requests"] == []
    down.release(2)


def test_dirty_peer_does_not_mask_global_freshness_loss(
        downstream_repo, tmp_path, monkeypatch):
    from tests.test_lean_slots import _stale_peer_fixture

    down, public, *_ = _stale_peer_fixture(downstream_repo, tmp_path, monkeypatch)
    (public.inventory.worktree(1) / "keep.txt").write_text("unfinished")
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    monkeypatch.setattr(f, "_port_open", lambda *_: False)
    attempts = []
    original = down._paired_dependency_heads

    def record(number, *args, **kwargs):
        attempts.append(number)
        return original(number, *args, **kwargs)

    def changed_epoch(*args, **kwargs):
        raise SlotError("paired epoch moved")

    monkeypatch.setattr(down, "_paired_dependency_heads", record)
    monkeypatch.setattr(f, "verify_admission", changed_epoch)
    with pytest.raises(SlotError, match="paired epoch moved"):
        down.acquire_wait(client="codex", team="blue", base_ref="main")
    assert attempts == [1]
    summary = Admission(down.inventory).summary()
    assert summary["free_slots"] == [1, 2, 3] and not summary["requests"]


def test_paired_role_wait_survives_actual_freshness_overlap(
        downstream_repo, tmp_path, monkeypatch, capsys):
    downstream, public, downstream_path, _ = downstream_repo
    _fresh_upstream(public.repo, tmp_path, "public")
    _fresh_upstream(downstream_path, tmp_path, "downstream")
    public.build()
    downstream.build()
    # Ordinary fixture roots intentionally do not activate a real host runtime.
    # Force actual managed controller freshness path, not endpoint activation.
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    monkeypatch.setattr(cli.Runtime, "enabled", lambda _: False)
    first_defer = Event()
    original_check = f.check
    def observed(controller, **kwargs):
        receipt = original_check(controller, **kwargs)
        if (receipt["disposition"] == "deferred"
                and receipt.get("deferred_kind") == "lock-contention"):
            assert receipt["repositories"] == []
            assert receipt["reason"] == "another freshness caller holds the lock"
            first_defer.set()
        return receipt
    monkeypatch.setattr(f, "check", observed)
    args = ["--inventory", str(downstream.inventory.source), "acquire", "--slot", "1",
            "--repo-role", "downstream", "--client", "codex", "--base-ref", "main",
            "--team", "blue", "--request-id", "blue-overlap", "--wait-seconds", "15"]
    with ThreadPoolExecutor(max_workers=1) as pool:
        with public._freshness_lock():
            pending = pool.submit(cli.main, args)
            assert first_defer.wait(5)
            assert not pending.done()
            records = Admission(public.inventory).summary()["requests"]
            assert [(q["request_id"], q["team"]) for q in records] == [("blue-overlap", "blue")]
            assert public.inventory.lease(1, required=False) is None
        assert pending.result(timeout=15) == 0
    lease = json.loads(capsys.readouterr().out)
    assert lease["slot"] == 1 and lease["repo_role"] == "downstream"
    assert lease["public_dependency_sha"]
    assert lease["admission"]["request_id"] == "blue-overlap"
    assert lease["freshness_admission"]["disposition"] in {
        "current", "source-equivalent-pinned", "refreshed"}
    assert Admission(public.inventory).summary()["requests"] == []
    downstream.release(1)


@pytest.mark.slow
@pytest.mark.parametrize("disposition,tag,reason,retry", [
    ("deferred", "lock-contention", "arbitrary lock message", True),
    ("deferred", None, "another freshness caller holds the lock", False),
    ("deferred", None, "host build/copy activity cannot be established", False),
    ("deferred", None, "live lease wt2; preserve its pin", False),
    ("blocked", "lock-contention", "bad receipt/role", False),
    ("blocked", None, "upstream freshness unknown", False),
    ("refresh-needed", None, "new upstream", False),
])
def test_only_typed_lock_receipt_retries(tmp_path, monkeypatch,
                                       disposition, tag, reason, retry):
    downstream = queue_controller(tmp_path, monkeypatch, role="downstream")
    # The failure precedes worktree access. The overlap test above exercises
    # actual paired admission and Git ref observations.
    monkeypatch.setattr(downstream, "_primary_sha", lambda ref: "a" * 40)
    receipt = {"disposition": disposition, "repositories": [], "reason": reason}
    if tag is not None:
        receipt["deferred_kind"] = tag
    calls = []
    def check(*args, **kwargs):
        calls.append(True)
        return receipt
    monkeypatch.setattr(f, "check", check)
    monkeypatch.setattr(f, "managed", lambda _: True)
    with pytest.raises(SlotError, match=reason) as e:
        f.admission_snapshot(downstream, allow_pinned=False)
    assert isinstance(e.value, DirectoryLockBusy) is retry
    if not retry:
        # Controller.acquire_wait does not spend the requested budget on an
        # unknown/blocked/malformed condition; no implicit pinned fallback.
        with pytest.raises(SlotError, match=reason) as blocked:
            downstream.acquire_wait(client="codex", base_ref="main",
                                    team="blue", slots=(1,), wait_seconds=15)
        assert not isinstance(blocked.value, DirectoryLockBusy)
        assert len(calls) == 2
        assert Admission(downstream.inventory).summary()["requests"] == []
        assert downstream.inventory.lease(1, required=False) is None
