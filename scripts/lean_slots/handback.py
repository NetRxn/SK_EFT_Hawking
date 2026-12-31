"""Return committed proof work without advancing either build authority."""

from contextlib import nullcontext
import os
from pathlib import Path
import re

from .controller import _git
from .state import SlotError, heavy_lock
from .supervisor import Supervisor

_NAMESPACE = "refs/lean-handbacks/v1/"
_SHA = r"[0-9a-f]{40}"


def _record(c, number, base, dep, epoch, head):
    if c.inventory.is_public_primary():
        valid = dep is None
    else:
        valid = c.inventory.is_paired_downstream() and isinstance(dep, str) and re.fullmatch(_SHA, dep)
    if (not valid or number not in (1, 2, 3) or base == head
            or not all(isinstance(v, str) and re.fullmatch(_SHA, v) for v in (base, head))
            or not isinstance(epoch, str) or not re.fullmatch(r"[0-9a-f]{64}", epoch)):
        raise SlotError("invalid retained result identity")
    ref = f"{_NAMESPACE}wt{number}/{base}/{dep or 'root'}/{epoch}/{head}"
    return dict(ref=ref, repo_role=c.inventory.repo_role, slot=number, base=base,
                public_dependency_sha=dep, epoch=epoch, head=head)


def pending(c):
    results = []
    lines = _git(c.repo, "for-each-ref", "--no-merged=refs/heads/main",
                 "--format=%(objectname) %(refname) %(symref)", _NAMESPACE)
    for line in lines.splitlines():
        oid, ref, *sym = line.split()
        slot, base, dep, epoch, head = ref.removeprefix(_NAMESPACE).split("/")
        item = _record(c, int(slot.removeprefix("wt")), base,
                       None if dep == "root" else dep, epoch, head)
        if sym or item["ref"] != ref or head != oid:
            raise SlotError("changed retained result ref")
        results.append(item)
    return {"results": results}


def _registered(c, wt):
    args = ("rev-parse", "--path-format=absolute", "--git-common-dir")
    if (_git(wt, *args) != _git(c.repo, *args)
            or f"worktree {wt}" not in _git(c.repo, "worktree", "list",
                                             "--porcelain", "-z").split("\0")):
        raise SlotError("handback requires a registered worktree")
    for name in ("rebase-apply", "rebase-merge", "sequencer", "MERGE_HEAD",
                 "CHERRY_PICK_HEAD", "REVERT_HEAD", "BISECT_LOG"):
        if (wt / _git(wt, "rev-parse", "--git-path", name)).exists():
            raise SlotError("finish the in-progress Git operation before handback")


def _proof_only(repo, base, head):
    parent = base
    for oid in _git(repo, "--no-replace-objects", "rev-list",
                    "--reverse", f"{base}..{head}").splitlines():
        if _git(repo, "--no-replace-objects", "show", "-s", "--format=%P", oid) != parent:
            raise SlotError("handback requires linear proof commits from the prepared base")
        fields = _git(repo, "--no-replace-objects", "diff-tree", "--no-renames",
                      "--raw", "-r", "-z", parent, oid).split("\0")
        if len(fields) < 3 or len(fields) % 2 != 1:
            raise SlotError("expected a nonempty proof delta")
        for metadata, path in zip(fields[::2], fields[1::2]):
            old, new, _, _, kind = metadata.split()
            if ((old, new, kind) not in {(":100644", "100644", "M"),
                                        (":000000", "100644", "A")}
                    or not path.startswith("lean/") or not path.endswith(".lean")
                    or any(p.startswith(".") for p in path.split("/"))
                    or Path(path).name == "lakefile.lean"):
                raise SlotError("handback permits only regular Lean proof additions or edits")
        parent = oid
    if parent != head:
        raise SlotError("missing proof history")


def _verify(repo, item):
    ref = item["ref"]
    if (_git(repo, "symbolic-ref", "-q", ref, check=False)
            or _git(repo, "rev-parse", "--verify", ref) != item["head"]):
        raise SlotError("retained result mismatch")


def _retain(repo, item):
    ref = item["ref"]
    if not _git(repo, "rev-parse", "-q", "--verify", ref, check=False):
        _git(repo, "-c", "core.fsync=reference", "update-ref", "--no-deref",
             ref, item["head"], "0" * 40)
    _verify(repo, item)


def _validate(c, number, lease, item):
    wt, slot = c._assert_worktree_identity(number)
    _registered(c, wt)
    dep, base = item["public_dependency_sha"], item["base"]
    if (lease.get("branch") != slot["branch"] or lease.get("base_ref") != "main"
            or lease.get("ready_reconciliation") is not None or c._dirty(wt)
            or c._dirty(c.repo) or c._branch(c.repo) != "main"
            or c._primary_sha("main") != base
            or c._matching_epoch(base, public_dependency_sha=dep)["epoch_id"] != item["epoch"]):
        raise SlotError("handback requires unchanged clean primaries, epoch and worktree")
    c._assert_paired_dependency(number, dep)
    return wt, _git(wt, "rev-parse", "HEAD")


def finish_locked(c, number, lease):
    """Caller holds maintenance, integration, owner (or stale audit) and slot."""
    inv = c.inventory
    item = _record(c, number, lease["base_sha"], lease.get("public_dependency_sha"),
                   lease["prepared_epoch"], lease["ready_head"])
    supervisor = Supervisor(inv)
    # A returned downstream cache has no consumer until the next mandatory
    # prepare. Public pins, idle services and interrupted copies require repair now.
    # _record validates that only a paired downstream has a dependency.
    defer = (lease["state"] == "READY_TO_ABSORB"
             and item["public_dependency_sha"] is not None
             and not inv.idle_backend_expected()
             and not inv.paired_inventory().idle_backend_expected())
    admission = nullcontext() if defer else heavy_lock()
    with supervisor.lifecycle(), c._authoritative_build_lock(), admission:
        wt, current = _validate(c, number, lease, item)
        if defer:
            c._lake_source()
        base, head = item["base"], item["head"]
        if lease["state"] == "READY_TO_ABSORB":
            if current != head:
                raise SlotError("slot changed after ready")
            _proof_only(c.repo, base, head)
            lease.update(state="HANDING_BACK", handback=item)
            inv.save_lease(number, lease)
        elif (lease["state"] != "HANDING_BACK" or lease.get("handback") != item
              or current not in {base, head}):
            raise SlotError("interrupted handback identity mismatch")
        if current == head:
            _retain(c.repo, item)
        else:
            _verify(c.repo, item)
        if not os.environ.get("LEAN_SLOT_SKIP_SUPERVISOR"):
            supervisor._assert_backend_owned_or_stopped(number)
            supervisor._stop_backend_unlocked(number)
        if not defer:
            c._replace_lake(number)
        if _validate(c, number, lease, item) != (wt, current):
            raise SlotError("slot changed during cache restore")
        _verify(c.repo, item)
        if current != base:
            _git(wt, "switch", "--no-overwrite-ignore", "-C", lease["branch"], base)
        if _validate(c, number, lease, item) != (wt, base):
            raise SlotError("slot restoration incomplete")
        if not os.environ.get("LEAN_SLOT_SKIP_SUPERVISOR") and inv.idle_backend_expected():
            supervisor._start_backend_unlocked(number)
    c._restore_paired_backend(number)
    _verify(c.repo, item)
    inv.lease_path(number).unlink()
    return item
