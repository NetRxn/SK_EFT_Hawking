"""Real role-entrypoint freshness contention, exact normal authority preserved."""
from concurrent.futures import ThreadPoolExecutor
from threading import Event
import json

import pytest

from scripts.lean_slots import cli, freshness as f
from scripts.lean_slots.admission import Admission
from scripts.lean_slots.state import DirectoryLockBusy, SlotError
from tests.test_lean_slots import slot_repo, downstream_repo, _fresh_upstream  # noqa: F401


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


@pytest.mark.parametrize("disposition,tag,reason,retry", [
    ("deferred", "lock-contention", "arbitrary lock message", True),
    ("deferred", None, "another freshness caller holds the lock", False),
    ("deferred", None, "host build/copy activity cannot be established", False),
    ("deferred", None, "live lease wt2; preserve its pin", False),
    ("blocked", "lock-contention", "bad receipt/role", False),
    ("blocked", None, "upstream freshness unknown", False),
    ("refresh-needed", None, "new upstream", False),
])
def test_only_typed_lock_receipt_retries(downstream_repo, monkeypatch,
                                       disposition, tag, reason, retry):
    downstream, _, _, _ = downstream_repo
    receipt = {"disposition": disposition, "repositories": [], "reason": reason}
    if tag is not None:
        receipt["deferred_kind"] = tag
    calls = []
    def check(*args, **kwargs):
        calls.append(True)
        return receipt
    monkeypatch.setattr(f, "check", check)
    monkeypatch.setattr(f, "managed", lambda _: True)
    with pytest.raises(SlotError) as e:
        f.admission_snapshot(downstream, allow_pinned=False)
    assert isinstance(e.value, DirectoryLockBusy) is retry
    if not retry:
        # Controller.acquire_wait does not spend the requested budget on an
        # unknown/blocked/malformed condition; no implicit pinned fallback.
        with pytest.raises(SlotError) as blocked:
            downstream.acquire_wait(client="codex", base_ref="main",
                                    team="blue", slots=(1,), wait_seconds=15)
        assert not isinstance(blocked.value, DirectoryLockBusy)
        assert len(calls) == 2
        assert Admission(downstream.inventory).summary()["requests"] == []
        assert downstream.inventory.lease(1, required=False) is None
