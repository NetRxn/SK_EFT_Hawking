"""Optional machine-readable result of the existing public scoped merge gate.

No checks are run here. The normal gate calls this only after successful
measurements and exact candidate/base integrity checks. With no registered
store, the ordinary gate is unchanged.
"""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import tempfile


def _require(ok, why):
    if not ok:
        raise ValueError(why)


def _directory(path):
    _require(path.is_absolute() and path.resolve() == path,
             "noncanonical merge receipt directory")
    s = path.lstat()
    _require(stat.S_ISDIR(s.st_mode) and s.st_uid == os.getuid()
             and not stat.S_IMODE(s.st_mode) & 0o077,
             "unsafe merge receipt directory")
    return path


def _sync(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try: os.fsync(fd)
    finally: os.close(fd)


def _read(path):
    _require(path.resolve()==path,"redirected merge receipt")
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_CLOEXEC)
    with os.fdopen(fd,"rb") as stream:
        s=os.fstat(stream.fileno())
        _require(stat.S_ISREG(s.st_mode) and s.st_uid==os.getuid() and s.st_nlink==1
                 and not stat.S_IMODE(s.st_mode)&0o077,"unsafe merge receipt")
        return stream.read()


def _pairs(items):
    result={}
    for k,v in items:
        _require(k not in result,"duplicate merge receipt key");result[k]=v
    return result


def _publish(directory, name, data):
    raw = (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()
    target = directory / name
    fd, temp = tempfile.mkstemp(prefix=".pending-", dir=directory)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw); stream.flush(); os.fsync(stream.fileno())
        try:
            os.link(temp, target, follow_symlinks=False)
        except FileExistsError:
            _require(target.resolve() == target, "redirected merge receipt")
            existing = os.open(target, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
            with os.fdopen(existing, "rb") as stream:
                s=os.fstat(stream.fileno())
                _require(stat.S_ISREG(s.st_mode) and s.st_uid==os.getuid()
                         and s.st_nlink==1 and not stat.S_IMODE(s.st_mode)&0o077
                         and stream.read()==raw, "conflicting immutable merge receipt")
        else:
            os.unlink(temp); _sync(directory)
    finally:
        if os.path.lexists(temp): os.unlink(temp)
    return {"path": str(target), "sha256": hashlib.sha256(raw).hexdigest()}


def emit_public_gate(candidate, measurements):
    setting = os.environ.get("LEAN_MERGE_RECEIPT_STORE")
    if not setting:
        return None
    _, base, head = candidate
    _require(all(re.fullmatch(r"[0-9a-f]{40}", x) for x in (base, head)),
             "invalid exact gate identity")
    session = next((os.environ.get(k) for k in ("LEAN_SLOT_OWNER_SESSION",
                     "CODEX_THREAD_ID", "CLAUDE_CODE_SESSION_ID") if os.environ.get(k)), None)
    _require(bool(session) and not os.environ.get("LEAN_SLOT_OWNER_PID"),
             "registered merge receipt producer requires an actual session")
    author = "session:" + hashlib.sha256(session.encode()).hexdigest()
    _require(bool(measurements) and all(type(m["exit_code"]) is int and m["exit_code"]==0
             for m in measurements), "merge receipt requires successful measured checks")
    path = _directory(Path(setting))
    for part in ("public",base,head,"independent"):
        parent=path;path=parent/part
        try: path.mkdir(mode=0o700); _sync(parent)
        except FileExistsError: pass
        _directory(path)
    identity=dict(role="public",head=head,base=base,public_dependency=None,author=author)
    value=dict(**identity,measurements=measurements)
    target=path/"scope-measurement.json"
    if os.path.lexists(target):
        old_raw=_read(target);previous=json.loads(old_raw,object_pairs_hook=_pairs)
        strip=lambda v:{**v,"measurements":[{k:val for k,val in m.items() if k!="seconds"} for m in v["measurements"]]}
        _require(strip(previous)==strip(value),"conflicting scoped gate measurements")
        artifact={"path":str(target),"sha256":hashlib.sha256(old_raw).hexdigest()}
    else:
        artifact=_publish(path,"scope-measurement.json",value)
    return _publish(path,"gate.json",dict(**identity,checks={
        "scoped_gate":{"artifact":artifact,"exit_code":0}}))
