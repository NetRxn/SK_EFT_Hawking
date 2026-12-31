"""Durable local maintenance boundary for managed paired controllers.

Normal local mutations use one shared local flock and explicit phase record.
Remote publication authority is separate; the owner synchronizes phases under
the exclusive maintenance lock. No network request occurs in this module.
"""
from __future__ import annotations
from contextlib import contextmanager
from contextvars import ContextVar
from functools import wraps
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import stat
from .state import SlotError, process_start_signature

_ACTIVE=ContextVar("paired_upgrade_local_claim",default=None)

def _require(ok,message):
    if not ok: raise SlotError(message)

def registry_for(inventory):
    return next((p/".lean-coordinators" for p in inventory.repo_root.parents if os.path.lexists(p/".lean-coordinators")),None)

def local_owner():
    raw=os.environ.get("LEAN_SLOT_OWNER_PID")
    if raw:
        _require(raw.isdigit(),"invalid owner PID")
        pid=int(raw)
    else:
        for variable in ("LEAN_SLOT_OWNER_SESSION","CODEX_THREAD_ID","CLAUDE_CODE_SESSION_ID"):
            value=os.environ.get(variable)
            if value:
                return "session:"+hashlib.sha256(value.encode()).hexdigest()
        pid=os.getppid()
    sig=process_start_signature(pid)
    _require(bool(sig),"unknown driving process identity")
    return "process:"+str(pid)+":"+str(sig)

class Gate:
    def __init__(self,inventory):
        self.inventory=inventory
        self.registry=registry_for(inventory)
        self.identity=(str(inventory.repo_root.resolve()),inventory.repo_role)

    @contextmanager
    def locked(self,*,exclusive=False):
        if self.registry is None:
            yield
            return
        _require(self.registry.is_dir() and not self.registry.is_symlink(),"invalid upgrade registry")
        path=self.registry/"upgrade-local.lock"
        # Installed one-time by operator. Never silently create missing lock.
        try:
            fd=os.open(path,os.O_RDWR|os.O_NOFOLLOW|os.O_CLOEXEC)
        except OSError as exc:
            raise SlotError("missing managed upgrade maintenance lock") from exc
        try:
            info=os.fstat(fd)
            _require(stat.S_ISREG(info.st_mode) and info.st_uid==os.getuid() and info.st_nlink==1 and info.st_mode&0o077==0,"unsafe upgrade maintenance lock")
            try:
                fcntl.flock(fd,(fcntl.LOCK_EX if exclusive else fcntl.LOCK_SH)|fcntl.LOCK_NB)
            except BlockingIOError as exc:
                from .state import DirectoryLockBusy
                raise DirectoryLockBusy("upgrade maintenance boundary busy") from exc
            yield
        finally:
            os.close(fd)

    def mode(self):
        if self.registry is None: return None
        path=self.registry/"upgrade-local.json"
        _require(path.is_file() and not path.is_symlink(),"missing managed upgrade phase")
        st=path.stat()
        _require(st.st_uid==os.getuid() and st.st_mode&0o077==0,"unsafe upgrade phase")
        try:
            value=json.loads(path.read_text())
            _require(set(value)=={"phase","owner","generation"} and value["phase"] in {"OPEN","DRAIN","FENCED","VALIDATING","ROLLBACK"} and type(value["generation"]) is int and value["generation"]>=0,"invalid upgrade phase")
            _require(bool(value["owner"])==(value["phase"]!="OPEN"),"inconsistent upgrade owner")
            return value
        except (ValueError,KeyError,TypeError) as exc:
            raise SlotError("malformed managed upgrade phase") from exc

    def _allow(self,kind):
        value=self.mode()
        if value is None: return
        phase=value["phase"]
        if phase=="OPEN": return
        if phase=="DRAIN" and kind in {"absorb", "handback"}: return
        if phase=="DRAIN" and kind=="reclaim" and value["owner"]==local_owner(): return
        if phase=="VALIDATING" and value["owner"]==local_owner() and kind in {"admission","build","refresh","observe","wake"}: return
        raise SlotError("managed upgrade phase refuses "+kind)

    def check(self,kind,**identity):
        with self.locked():
            self._allow(kind)

    @contextmanager
    def authorize(self,kind,**identity):
        if self.registry is None:
            yield
            return
        active=_ACTIVE.get()
        if active is not None:
            _require(active==(self.identity,"admission") and kind=="refresh" or active==(self.identity,"absorb") and kind=="observe","unexpected nested local maintenance authorization")
            yield
            return
        with self.locked():
            self._allow(kind)
            token=_ACTIVE.set((self.identity,kind))
            try: yield
            finally: _ACTIVE.reset(token)

def controller_authorized(kind,*,slot=False):
    def wrap(fn):
        @wraps(fn)
        def guarded(self,*args,**kwargs):
            with Gate(self.inventory).authorize(kind):
                return fn(self,*args,**kwargs)
        return guarded
    return wrap

# Existing controller calls were intentionally placed at publication
# boundaries. Local shared authority does not need remote outcome metadata.
def admission_mutation_started(): pass
def admission_refresh_completed(): pass
