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
