"""Focused provider-neutral boundary controls; no actual Lean runtime."""
from pathlib import Path
from types import SimpleNamespace
import json
import pytest

from scripts.lean_slots import upgrade_gate as u
from scripts.lean_slots.state import SlotError

def inventory(tmp_path):
    registry=tmp_path/".lean-coordinators"
    registry.mkdir()
    repo=registry/"pair"/"repo"
    repo.mkdir(parents=True)
    provider=tmp_path/"provider"
    provider.write_text("#!/bin/sh\nexit 0\n")
    provider.chmod(0o700)
    return SimpleNamespace(repo_root=repo,repo_role="public"),registry,provider

def test_managed_missing_refuses(tmp_path):
    inv,reg,provider=inventory(tmp_path)
    with pytest.raises(SlotError,match="missing"):
        u.Gate(inv)
    (reg/"upgrade-authority.json").write_text(json.dumps({"provider":str(provider)}))
    calls=[]
    def run(args,**kwargs):
        request=json.loads(kwargs["input"]); calls.append(request["operation"])
        return SimpleNamespace(returncode=0,stdout=json.dumps({"ok":True,"token":"a"*32}))
    gate=u.Gate(inv,run=run)
    with gate.authorize("admission"):
        with u.Gate(inv,run=run).authorize("refresh"):
            pass
        with pytest.raises(SlotError,match="nested"):
            with gate.authorize("build"):
                pass
    assert calls==["claim","finish"]
    calls.clear()
    with gate.authorize("absorb",slot=1):
        with u.Gate(inv,run=run).authorize("observe"):
            pass
    assert calls==["claim","finish"]
    calls.clear()
    with pytest.raises(RuntimeError):
        with gate.authorize("build"):
            raise RuntimeError("unknown")
    assert calls==["claim","uncertain"]
    calls.clear()
    with pytest.raises(RuntimeError):
        with gate.authorize("admission"):
            raise RuntimeError("before publication")
    assert calls==["claim","finish"]
    calls.clear()
    with pytest.raises(RuntimeError):
        with gate.authorize("admission"):
            u.admission_mutation_started()
            raise RuntimeError("after publication started")
    assert calls==["claim","uncertain"]

def test_invalid_provider_and_standalone(tmp_path):
    inv,reg,provider=inventory(tmp_path)
    (reg/"upgrade-authority.json").write_text(json.dumps({"provider":str(provider)}))
    provider.chmod(0o777)
    with pytest.raises(SlotError,match="unsafe"):
        u.Gate(inv)
    other=tmp_path/"other";other.mkdir()
    standalone=SimpleNamespace(repo_root=other,repo_role="public")
    with u.Gate(standalone).authorize("build"):
        pass

def test_provider_refusal_before_body(tmp_path):
    inv,reg,provider=inventory(tmp_path)
    (reg/"upgrade-authority.json").write_text(json.dumps({"provider":str(provider)}))
    gate=u.Gate(inv,run=lambda *a,**k: SimpleNamespace(returncode=2,stdout=""))
    with pytest.raises(SlotError,match="refused"):
        with gate.authorize("admission"):
            pytest.fail("unauthorized mutation")
