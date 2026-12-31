"""Local maintenance fence tests; no network or actual Lean."""
from types import SimpleNamespace
import json
from pathlib import Path
import pytest
from scripts.lean_slots import upgrade_gate as u
from scripts.lean_slots.state import SlotError, DirectoryLockBusy

def inventory(tmp_path):
    registry=tmp_path/".lean-coordinators"; registry.mkdir()
    repo=registry/"pair"/"repo"; repo.mkdir(parents=True)
    inv=SimpleNamespace(repo_root=repo,repo_role="public")
    return inv,registry

def mode(reg,phase,owner=""):
    path=reg/"upgrade-local.json"
    path.write_text(json.dumps({"phase":phase,"owner":owner,"generation":1}))
    path.chmod(0o600)

def test_local_missing_and_overlap(tmp_path):
    inv,reg=inventory(tmp_path)
    with pytest.raises(SlotError,match="missing"):
        u.Gate(inv).check("admission")
    lock=reg/"upgrade-local.lock";lock.touch(mode=0o600)
    with pytest.raises(SlotError,match="missing"):
        u.Gate(inv).check("admission")
    mode(reg,"OPEN")
    gate=u.Gate(inv)
    with gate.authorize("admission"):
        with u.Gate(inv).authorize("refresh"): pass
        with pytest.raises(DirectoryLockBusy):
            with u.Gate(inv).locked(exclusive=True): pass
    with gate.locked(exclusive=True):
        mode(reg,"DRAIN","owner")
    with pytest.raises(SlotError,match="refuses"):
        gate.check("admission")
    gate.check("handback")
    with gate.authorize("absorb"):
        with gate.authorize("observe"): pass
    with gate.locked(exclusive=True):
        mode(reg,"FENCED","owner")
    with pytest.raises(SlotError,match="refuses"):
        gate.check("absorb")
    with pytest.raises(SlotError,match="refuses"):
        gate.check("handback")

def test_validation_owner_and_standalone(tmp_path,monkeypatch):
    inv,reg=inventory(tmp_path)
    lock=reg/"upgrade-local.lock"; lock.touch(mode=0o600)
    mode(reg,"VALIDATING","owner")
    monkeypatch.setattr(u,"local_owner",lambda:"wrong")
    with pytest.raises(SlotError):
        u.Gate(inv).check("admission")
    monkeypatch.setattr(u,"local_owner",lambda:"owner")
    u.Gate(inv).check("admission")
    root=tmp_path/"standalone";root.mkdir()
    with u.Gate(SimpleNamespace(repo_root=root,repo_role="public")).authorize("build"):
        pass

@pytest.mark.parametrize("role", ["public", "downstream"])
def test_runtime_retries_release_only_for_current_unleased_backend(tmp_path, monkeypatch, role):
    """Exercise both roles and real locks. Never start or signal a process."""
    import os
    from contextlib import contextmanager
    from scripts.lean_slots.runtime import Runtime
    from scripts.lean_slots.state import Inventory
    from scripts.lean_slots.supervisor import Supervisor
    from tests.lean_slot_fixtures import _actual_paired_wrapper

    public, downstream, _ = _actual_paired_wrapper(tmp_path)
    (downstream / "scripts").mkdir()
    (downstream / "scripts/slotctl.py").write_text("# fixture wrapper\n")
    state = public.parent / ".lean-slots"
    monkeypatch.setenv("LEAN_SLOT_STATE_DIR", str(state))
    runtime = Runtime(Inventory.load(public / "config/lean-slots.public.json"))
    runtime._resolve()
    value = {"fingerprint": runtime._fingerprint()}
    monkeypatch.setattr(runtime, "_record", lambda: value)
    (state / "leases").mkdir(parents=True, exist_ok=True)
    (state / "processes").mkdir(exist_ok=True)
    released, peer = sorted(runtime.controllers, key=lambda c: c.inventory.repo_role != role)
    for controller, slot in ((released, 1), (peer, 2)):
        controller.inventory.process_path("backend", slot).touch()
    # Even an unreadable reservation must protect its number.
    peer.inventory.lease_path(2).touch()
    stopped = []
    released.inventory.process_path("backend", 1).write_text('{"pid": null}')
    with pytest.raises(SlotError, match="invalid backend pid"):
        Supervisor(released.inventory).process_state("backend", 1)
    monkeypatch.setattr(Supervisor, "process_state", lambda *args: "running")
    monkeypatch.setattr(Supervisor, "_stop_backend_unlocked",
                        lambda sup, n: stopped.append((sup.inventory.repo_role, n)))
    with Supervisor(peer.inventory).lifecycle():
        runtime._retire_released(value)
    with u.Gate(released.inventory).locked(exclusive=True):
        runtime._retire_released(value)
    runtime._retire_released({"fingerprint": "stale"})
    real_stat = os.stat
    calls = []

    def inaccessible(path, *args, **kwargs):
        if path == "wt1.json" and kwargs.get("dir_fd") is not None:
            calls.append(path)
            if len(calls) == 2:
                raise PermissionError("unreadable after locking")
        return real_stat(path, *args, **kwargs)

    with monkeypatch.context() as patch:
        patch.setattr(os, "stat", inaccessible)
        runtime._retire_released(value)
    assert len(calls) == 2
    assert not stopped
    runtime._retire_released(value)
    assert stopped == [(role, 1)]

    # A new grant can win between discovering the receipt and taking the slot lock.
    lock = released._slot_lock

    @contextmanager
    def reacquire(n):
        released.inventory.lease_path(n).touch()
        with lock(n):
            yield

    monkeypatch.setattr(released, "_slot_lock", reacquire)
    runtime._retire_released(value)
    assert released.inventory.lease_path(1).exists()
    assert stopped == [(role, 1)]
