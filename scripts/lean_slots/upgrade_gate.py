"""Provider-neutral paired-upgrade fence for managed controller entrypoints.

The selected workspace must register a trusted authority provider before this
source is commissioned. Standalone repositories do not participate. A
provider is responsible for exact remote pair observations, authenticated
caller and lease validation, durable claims and outcome reconciliation.
"""
from __future__ import annotations
from contextlib import contextmanager
from contextvars import ContextVar
from functools import wraps
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

from .state import SlotError

_ACTIVE = ContextVar("paired_upgrade_claim", default=None)

def _require(ok, message):
    if not ok:
        raise SlotError(message)

def registry_for(inventory):
    return next((p / ".lean-coordinators" for p in inventory.repo_root.parents
                 if os.path.lexists(p / ".lean-coordinators")), None)

class Gate:
    def __init__(self, inventory, *, run=subprocess.run):
        self.inventory,self.run=inventory,run
        self.registry=registry_for(inventory)
        self.identity=(str(inventory.repo_root.resolve()),inventory.repo_role)
        self.command=None
        if self.registry is None:
            return
        registry=self.registry
        _require(registry.is_dir() and not registry.is_symlink(),"invalid paired authority registry")
        config=registry/"upgrade-authority.json"
        _require(config.is_file() and not config.is_symlink(),"missing paired authority registration")
        meta=config.stat()
        _require(stat.S_IMODE(meta.st_mode)&0o022==0 and meta.st_uid==registry.stat().st_uid,"unsafe paired authority registration")
        try:
            spec=json.loads(config.read_text())
            command=Path(spec["provider"])
            _require(command.is_absolute() and command.resolve()==command and command.is_file(),"invalid authority provider")
            cm=command.stat()
            _require(cm.st_uid==meta.st_uid and stat.S_IMODE(cm.st_mode)&0o022==0 and os.access(command,os.X_OK),"unsafe authority provider")
            self.command=command
        except (ValueError,TypeError,KeyError) as exc:
            raise SlotError("malformed paired authority registration") from exc

    def call(self, operation, **value):
        if self.command is None:
            return {"ok":True}
        request={"operation":operation,"role":self.identity[1],"repo":self.identity[0],"driver_pid":os.getppid(),**value}
        try:
            result=self.run([str(self.command)],input=json.dumps(request),capture_output=True,text=True,timeout=60)
            _require(result.returncode==0,"paired upgrade authority refused or unavailable")
            reply=json.loads(result.stdout)
            _require(reply.get("ok") is True,"authority did not positively authorize")
            return reply
        except (ValueError,AttributeError,OSError,subprocess.TimeoutExpired) as exc:
            raise SlotError("invalid or unavailable paired authority") from exc

    def check(self, kind, **identity):
        return self.call("check",kind=kind,**identity)

    @contextmanager
    def authorize(self, kind, **identity):
        if self.command is None:
            yield
            return
        active=_ACTIVE.get()
        if active is not None:
            # Acquire invokes refresh; absorb invokes the upstream observation sub-operation.
            # The provider must authorize both together in the outer claim.
            _require(active["identity"]==self.identity and ((active["kind"]=="admission" and kind=="refresh") or (active["kind"]=="absorb" and kind=="observe")),
                     "unexpected nested upgrade authority")
            yield
            return
        reply=self.call("claim",kind=kind,**identity)
        token=reply.get("token")
        _require(isinstance(token,str) and re.fullmatch(r"[0-9a-f]{32}",token),"missing authority token")
        record={"identity":self.identity,"kind":kind,"token":token,"uncertain":kind!="admission"}
        active_token=_ACTIVE.set(record)
        try:
            yield
        except BaseException:
            # Never guess that failure was before a mutation. Provider must
            # reconcile actual outcome and can clear only a proved safe one.
            self.call("uncertain" if record["uncertain"] else "finish",token=token)
            raise
        else:
            try:
                self.call("finish",token=token)
            except SlotError:
                # A successful controller mutation/lease must not be reported as
                # a failed acquisition and retried. The durable remote claim
                # remains for explicit outcome reconciliation.
                try:
                    folder=self.registry/"upgrade-outcomes"
                    folder.mkdir(mode=0o700,exist_ok=True)
                    _require(folder.is_dir() and not folder.is_symlink() and folder.stat().st_uid==os.getuid() and stat.S_IMODE(folder.stat().st_mode)&0o077==0,"unsafe outcome directory")
                    fd,tmp=tempfile.mkstemp(dir=folder,prefix=".outcome-")
                    try:
                        with os.fdopen(fd,"w") as stream:
                            json.dump({"token":token,"kind":kind,"role":self.identity[1],"repo":self.identity[0],"outcome":"operation-returned"},stream)
                            stream.flush();os.fsync(stream.fileno())
                        os.replace(tmp,folder/(token+".json"))
                        dfd=os.open(folder,os.O_RDONLY|os.O_DIRECTORY)
                        try: os.fsync(dfd)
                        finally: os.close(dfd)
                    finally:
                        if os.path.exists(tmp): os.unlink(tmp)
                except (SlotError,OSError):
                    print("slotctl: cannot persist local outcome receipt; retained authority claim requires operator inspection",file=sys.stderr)
                print("slotctl: operation completed; upgrade authority completion unconfirmed, outstanding claim retained: "+token,file=sys.stderr)
        finally:
            _ACTIVE.reset(active_token)

def controller_authorized(kind, *, slot=False):
    def wrap(fn):
        @wraps(fn)
        def guarded(self,*args,**kwargs):
            identity={}
            if slot:
                identity["slot"]=args[0] if args else kwargs["number"]
            with Gate(self.inventory).authorize(kind,**identity):
                return fn(self,*args,**kwargs)
        return guarded
    return wrap

def admission_mutation_started():
    active=_ACTIVE.get()
    if active is not None and active["kind"]=="admission":
        active["uncertain"]=True

def admission_refresh_completed():
    active=_ACTIVE.get()
    if active is not None and active["kind"]=="admission":
        active["uncertain"]=False
