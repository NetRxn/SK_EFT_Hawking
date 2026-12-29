"""Existing public gate main integration with real disposable source/check
and fixture-only version/profile plumbing. Does not execute Lean."""
import contextlib
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import types
import unittest
from unittest.mock import patch


class PublicGateProducer(unittest.TestCase):
    def test_existing_main_produces_only_successful_exact_receipt(self):
        with tempfile.TemporaryDirectory() as raw:
            root=Path(raw);repo=root/"repo";repo.mkdir();store=root/"store";store.mkdir(mode=0o700)
            def git(*args):return subprocess.check_output(["git","-C",str(repo),*args],text=True).strip()
            git("init","--initial-branch=main");git("config","user.email","fixture@example.invalid");git("config","user.name","fixture")
            (repo/"docs.txt").write_text("base\n");git("add",".");git("commit","-m","base");base=git("rev-parse","HEAD")
            (repo/"docs.txt").write_text("candidate\n");git("add",".");git("commit","-m","candidate");head=git("rev-parse","HEAD")
            continuity=types.ModuleType("codex_continuity")
            continuity.ContinuityError=RuntimeError
            continuity.source_state=lambda _:{"head":git("rev-parse","HEAD"),"changed_files":{} if not git("status","--porcelain") else {"dirty":1}}
            state=types.ModuleType("lean_slots.state");state.Inventory=object;state.SlotError=RuntimeError
            package=types.ModuleType("lean_slots");package.__path__=[]
            profiles=types.ModuleType("verification_profiles");profiles.PROFILES=[]
            profiles.plan=lambda *a,**kw:([("actual scoped fixture check",["git","diff","--check",base,head])],[])
            scripts=Path(__file__).resolve().parents[1]/"scripts"
            spec=importlib.util.spec_from_file_location("scope_fixture",scripts/"verify_scope.py");scope=importlib.util.module_from_spec(spec)
            with patch.dict(sys.modules,{"codex_continuity":continuity,"lean_slots":package,"lean_slots.state":state,"verification_profiles":profiles}),patch.object(sys,"path",[str(scripts)]+sys.path):
                spec.loader.exec_module(scope);scope.REPO=repo
                real=subprocess.run
                def run(argv,*a,**kw):
                    if argv[0]=="uv":return subprocess.CompletedProcess(argv,0,"","") # fixture version probe only
                    return real(argv,*a,**kw)
                d=store/"public"/base/head/"independent"
                path=store
                for part in ("public",base,head,"independent"):
                    path=path/part;path.mkdir(mode=0o700)
                artifact=d/"authoring-evidence.txt";artifact.write_bytes(json.dumps(dict(role="public",head=head,base=base,public_dependency=None,author_session="session:"+hashlib.sha256(b"fixture-public-author").hexdigest(),native_task="fixture-native-case",handoff="actual fixture native authoring handoff")).encode());artifact.chmod(0o600)
                digest=hashlib.sha256(artifact.read_bytes()).hexdigest()
                candidate=d/"candidate.json";candidate.write_text(json.dumps(dict(role="public",head=head,base=base,public_dependency=None,author="session:"+hashlib.sha256(b"fixture-public-author").hexdigest(),case_id=digest,artifact={"path":str(artifact),"sha256":digest})));candidate.chmod(0o600)
                with patch.dict(os.environ,{"LEAN_MERGE_RECEIPT_STORE":str(store),"CODEX_THREAD_ID":"fixture-public-qa"},clear=True),patch.object(scope.subprocess,"run",side_effect=run):
                    assert scope.main(["--merge-gate","--since",base,"--plan"])==0
                    assert not (d/"gate.json").exists()
                    original=scope._plan;scope._plan=lambda *a,**kw:([("fixture",["git","diff","--check",base,head])],["uncovered fixture"])
                    assert scope.main(["--merge-gate","--since",base])==2
                    assert not (d/"gate.json").exists();scope._plan=original
                    assert scope.main(["--merge-gate","--since",base])==0
                    first=((store/"public"/base/head/"independent")/"gate.json").read_bytes()
                    assert scope.main(["--merge-gate","--since",base])==0
                    self.assertEqual(((store/"public"/base/head/"independent")/"gate.json").read_bytes(),first)
                d=(store/"public"/base/head/"independent")
                gate=json.loads((d/"gate.json").read_text())
                self.assertEqual(gate["producer"],"session:"+hashlib.sha256(b"fixture-public-qa").hexdigest())
                self.assertEqual(gate["candidate_sha256"],hashlib.sha256(candidate.read_bytes()).hexdigest())
                self.assertEqual(gate["checks"]["scoped_gate"]["exit_code"],0)
                bound=gate["checks"]["scoped_gate"]["artifact"]
                self.assertEqual(bound["path"],str(d/"scope-measurement.json"))
                self.assertEqual(bound["sha256"],hashlib.sha256((d/"scope-measurement.json").read_bytes()).hexdigest())
                measurement=json.loads((d/"scope-measurement.json").read_text())
                self.assertEqual([m["exit_code"] for m in measurement["measurements"]],[0,0])
                self.assertEqual(measurement["measurements"][1]["argv"],["git","diff","--check",base,head])
