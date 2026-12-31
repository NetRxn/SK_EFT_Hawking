"""Workspace-wide fair admission for the shared numbered lease slots.

The queue owns no slots or backend processes. The existing lease publication remains
authoritative; waiting is a finite, process-owned request, not a reservation.
"""
from __future__ import annotations

from contextlib import contextmanager
import errno
import fcntl
import math
import json
import os
import random
import re
import stat
import sys
import time
from typing import Any, Iterator
import uuid

from .state import DirectoryLockBusy, Inventory, SlotError, atomic_json, read_json, process_matches, process_start_signature

SLOTS = (1, 2, 3)
MAX_WAITERS = 24
MAX_WAIT = 900.0
LABEL = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,79}\Z")


class AdmissionDeferred(SlotError):
    """The requested slot is not available to this request yet."""


class NumberIneligible(SlotError):
    """This number alone failed an initial, read-only admission check."""


def label(value: str, kind: str) -> str:
    if not isinstance(value, str) or not LABEL.fullmatch(value):
        raise SlotError(f"invalid admission {kind}")
    return value


def assignments(requests: list[dict[str, Any]], free: set[int],
                served: dict[str, int]) -> dict[int, str]:
    """Priority-preserving maximum matching, interleaved by least-recent team.

    Augmenting paths can move a previously matched flexible request, but never
    evict it. Three shared numbers; no quota, no fixed reservation.
    """
    teams: dict[str, list[dict[str, Any]]] = {}
    for request in sorted(requests, key=lambda q: q["sequence"]):
        if free.intersection(request["slots"]):
            teams.setdefault(request["team"], []).append(request)
    order = sorted(teams, key=lambda t: (served.get(t, 0), teams[t][0]["sequence"]))
    ranked = []
    for i in range(max((len(q) for q in teams.values()), default=0)):
        ranked.extend(teams[t][i] for t in order if i < len(teams[t]))
    placed: dict[int, dict[str, Any]] = {}

    def augment(request: dict[str, Any], seen: set[int]) -> bool:
        # Prefer an unassigned eligible slot, preserving earlier choices when
        # possible. A displacement is only to another compatible free slot.
        eligible = sorted(free.intersection(request["slots"]) - seen,
                          key=lambda n: (n in placed, n))
        for n in eligible:
            if n in seen:
                continue
            seen.add(n)
            if n not in placed or augment(placed[n], seen):
                placed[n] = request
                return True
        return False

    for q in ranked:
        augment(q, set())
    return {number: q["request_id"] for number, q in placed.items()}


class Admission:
    def __init__(self, inventory: Inventory):
        self.inventory = inventory
        self.path = inventory.state_root / "admission.json"
        self.lock_path = inventory.state_root / "admission" / "queue.flock"
        self.cancel_root = inventory.state_root / "admission-canceled"
        self._published = False

    @contextmanager
    def locked(self) -> Iterator[dict[str, Any]]:
        # Unlike a heavyweight process-group lock, this lock protects a small
        # state transaction only. The kernel releases it if a waiting CLI dies.
        # Never unlink/replace its inode.
        self._published = False
        self.lock_path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        directory = self.lock_path.parent.lstat()
        if (not stat.S_ISDIR(directory.st_mode) or directory.st_uid != os.getuid()
                or directory.st_mode & 0o077):
            raise SlotError("unsafe admission lock directory")
        fd = os.open(self.lock_path, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
        try:
            info = os.fstat(fd)
            if (not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid()
                    or info.st_mode & 0o077 or info.st_nlink != 1):
                raise SlotError("unsafe admission lock file")
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError as exc:
                if exc.errno in {errno.EACCES, errno.EAGAIN, errno.EWOULDBLOCK}:
                    raise DirectoryLockBusy("shared slot admission is already locked") from exc
                raise
            state = read_json(self.path) if self.path.exists() else {
                "version": 1, "sequence": 0, "grant": 0,
                "last_served": {}, "requests": [], "last_process_check": 0.0,
            }
            self._validate(state)
            before = self._canonical(state)
            canceled = [self.cancel_path(q) for q in state["requests"] if self.cancel_path(q).exists()]
            self._prune(state)
            try:
                yield state
            finally:
                if self._canonical(state) != before:
                    try:
                        atomic_json(self.path, state)
                    except OSError as exc:
                        if not self._published:
                            raise
                        # The actual lease already exists and is authoritative.
                        # The next queue read reconciles its durable admission stamp.
                        print(f"slotctl: lease admitted; queue receipt write failed: {exc}",
                              file=sys.stderr)
                    else:
                        # Persist the removal before deleting a cancellation marker.
                        for marker in canceled:
                            try:
                                marker.unlink(missing_ok=True)
                            except OSError:
                                # A retained generation marker cannot authorize
                                # or block any future generation.
                                pass
        finally:
            os.close(fd)

    @staticmethod
    def _canonical(state: dict[str, Any]) -> str:
        return json.dumps(state, sort_keys=True)

    @staticmethod
    def _validate(s: dict[str, Any]) -> None:
        if s.get("version") != 1 or not isinstance(s.get("requests"), list) or not isinstance(s.get("last_served"), dict):
            raise SlotError("invalid shared admission state")
        if any(type(s.get(k)) is not int or s[k] < 0 for k in ("sequence", "grant")):
            raise SlotError("invalid admission counters")
        if len(s["requests"]) > MAX_WAITERS:
            raise SlotError("too many queued admission requests")
        if type(s.get("last_process_check")) not in (int,float) or not math.isfinite(s["last_process_check"]):
            raise SlotError("invalid liveness check time")
        if len(s["last_served"]) > MAX_WAITERS * 2:
            raise SlotError("too many admission team records")
        for team, grant in s["last_served"].items():
            label(team, "team")
            if type(grant) is not int or not 0 <= grant <= s["grant"]:
                raise SlotError("invalid team grant receipt")
        ids, seqs = set(), set()
        for q in s["requests"]:
            if not isinstance(q, dict) or set(q) != {"request_id","team","role","client","owner","slots","pid","signature","deadline","sequence","entered_at"}:
                raise SlotError("invalid queued admission record")
            rid = label(q["request_id"], "request identity")
            label(q["team"], "team")
            label(q["role"], "role")
            label(q["client"], "client")
            if type(q["sequence"]) is not int:
                raise SlotError("invalid queued sequence")
            if rid in ids or q["sequence"] in seqs:
                raise SlotError("duplicate queued admission identity")
            ids.add(rid)
            seqs.add(q["sequence"])
            if (type(q["sequence"]) is not int or not 0 < q["sequence"] <= s["sequence"]
                or not isinstance(q["slots"], list) or not q["slots"]
                or any(type(n) is not int or n not in SLOTS for n in q["slots"])
                or len(set(q["slots"])) != len(q["slots"])
                or type(q["pid"]) is not int or q["pid"] <= 0
                or not isinstance(q["signature"], str) or not q["signature"]
                or not isinstance(q["owner"], dict)
                or type(q["deadline"]) not in (int,float) or not math.isfinite(q["deadline"])
                or type(q["entered_at"]) not in (int,float) or not math.isfinite(q["entered_at"])):
                raise SlotError("invalid queued admission metadata")

    def _prune(self, state: dict[str, Any]) -> None:
        now = time.monotonic()
        active = [self.inventory.lease(n, required=False) for n in SLOTS]
        # Reconcile publication if a process died after creating a real lease
        # but before the queue transaction was persisted.
        completed = set()
        for lease in active:
            if lease is None:
                continue
            stamp = lease.get("admission")
            if stamp is None:
                continue
            if not isinstance(stamp, dict):
                raise SlotError("invalid lease admission receipt")
            team = label(stamp.get("team"), "team")
            grant = stamp.get("grant")
            if type(grant) is not int or grant <= 0:
                raise SlotError("invalid lease admission grant")
            state["grant"] = max(state["grant"], grant)
            state["last_served"][team] = max(state["last_served"].get(team, 0), grant)
            rid = stamp.get("request_id")
            if rid is not None:
                completed.add(label(rid, "request identity"))
        # Cheap PID absence check on each poll. At most once every two seconds
        # for the whole shared queue, verify start signatures against PID reuse.
        # The final ticket publication also verifies its current process.
        verify = bool(state["requests"]) and (
            now < state["last_process_check"] or now - state["last_process_check"] >= 2.0
        )
        if verify:
            state["last_process_check"] = now

        def alive(q):
            try:
                os.kill(q["pid"], 0)
            except ProcessLookupError:
                return False
            except PermissionError:
                return False
            return not verify or process_matches(q["pid"], q["signature"])

        state["requests"] = [
            q for q in state["requests"]
            if q["request_id"] not in completed and q["deadline"] > now
            and not self.cancel_path(q).exists() and alive(q)
        ]
        # Preserve histories for live queues; evict ancient inactive labels.
        pending_teams = {q["team"] for q in state["requests"]}
        recent = sorted(state["last_served"], key=lambda t: state["last_served"][t], reverse=True)
        keep = set(recent[:MAX_WAITERS]) | pending_teams
        state["last_served"] = {t: v for t, v in state["last_served"].items() if t in keep}

    def free(self) -> set[int]:
        return {n for n in SLOTS if self.inventory.lease(n, required=False) is None}

    def enqueue(self, *, team: str, client: str, owner: dict[str, Any],
                slots: tuple[int, ...], wait_seconds: float,
                request_id: str | None = None) -> dict[str, Any]:
        team, client = label(team, "team"), label(client, "client")
        request_id = label(request_id or uuid.uuid4().hex, "request identity")
        if not slots or any(type(n) is not int or n not in SLOTS for n in slots) or len(set(slots)) != len(slots):
            raise SlotError("invalid compatible slot set")
        if type(wait_seconds) not in (int, float) or not math.isfinite(wait_seconds) or not 0 < wait_seconds <= MAX_WAIT:
            raise SlotError(f"admission wait must be within (0, {MAX_WAIT}] seconds")
        pid = os.getpid()
        sig = process_start_signature(pid)
        if not sig:
            raise SlotError("cannot identify waiting process")
        deadline = time.monotonic() + wait_seconds
        delay = 0.05
        while True:
            if time.monotonic() >= deadline:
                raise AdmissionDeferred("admission request expired before enqueue")
            try:
                with self.locked() as state:
                    if any(q["request_id"] == request_id for q in state["requests"]):
                        raise SlotError("duplicate queued admission request")
                    for n in SLOTS:
                        lease = self.inventory.lease(n, required=False)
                        if lease and (lease.get("admission") or {}).get("request_id") == request_id:
                            raise SlotError("admission request already owns a lease")
                    if len(state["requests"]) >= MAX_WAITERS:
                        raise SlotError("admission queue full")
                    state["sequence"] += 1
                    q = {
                        "request_id": request_id, "team": team, "role": self.inventory.repo_role,
                        "client": client, "owner": owner, "slots": list(slots),
                        "pid": pid, "signature": sig, "deadline": deadline,
                        "sequence": state["sequence"], "entered_at": time.monotonic(),
                    }
                    state["requests"].append(q)
                    return q
            except DirectoryLockBusy:
                time.sleep(min(max(0, deadline-time.monotonic()), delay + random.uniform(0, delay/2)))
                delay = min(delay*2, 1.0)

    def selection(self, q: dict[str, Any]) -> int | None:
        with self.locked() as state:
            if q not in state["requests"]:
                raise SlotError("admission ticket no longer queued")
            assigned = assignments(state["requests"], self.free(), state["last_served"])
            return next((n for n, rid in assigned.items() if rid == q["request_id"]), None)

    def exclude(self, q: dict[str, Any], number: int) -> dict[str, Any]:
        """Narrow this generation only. Other applicants must see the same graph."""
        with self.locked() as state:
            self.check_ticket_live(q)
            if (q not in state["requests"] or q["pid"] != os.getpid()
                    or q["role"] != self.inventory.repo_role
                    or not process_matches(q["pid"], q["signature"])):
                raise SlotError("admission ticket identity mismatch or expired")
            if number not in q["slots"] or len(q["slots"]) < 2:
                raise SlotError("cannot remove number from admission ticket")
            narrowed = {**q, "slots": [n for n in q["slots"] if n != number]}
            state["requests"][state["requests"].index(q)] = narrowed
            return narrowed

    def cancel_path(self, q: dict[str, Any]):
        return self.cancel_root / f"{q['request_id']}.{q['sequence']}.json"

    def cancel(self, q: dict[str, Any]) -> None:
        # Cancellation can be published independently of the shared lock.
        # A live caller catching KeyboardInterrupt cannot hoard its old turn.
        marker = self.cancel_path(q)
        atomic_json(marker, {"request_id": q["request_id"], "sequence": q["sequence"]})
        # Remove marker only AFTER the queue transaction successfully persists.
        # If an interruption prevents cleanup, the marker remains harmless and
        # will suppress this specific request generation, never a later ticket.
        for _ in range(4):
            try:
                with self.locked() as state:
                    if q in state["requests"]:
                        state["requests"].remove(q)
                marker.unlink(missing_ok=True)
                return
            except DirectoryLockBusy:
                time.sleep(0.05 + random.uniform(0, 0.05))

    def authorize(self, state: dict[str, Any], number: int, *,
                  team: str, client: str, owner: dict[str, Any],
                  ticket: dict[str, Any] | None) -> dict[str, Any]:
        assigned = assignments(state["requests"], self.free(), state["last_served"])
        if number not in self.free():
            raise AdmissionDeferred("slot became leased")
        chosen = assigned.get(number)
        if ticket is None:
            if chosen is not None:
                raise AdmissionDeferred("a compatible queued request has admission priority")
        else:
            if (ticket not in state["requests"] or ticket["role"] != self.inventory.repo_role
                or ticket["client"] != client or ticket["team"] != team
                or ticket["owner"] != owner or ticket["pid"] != os.getpid()
                or not process_matches(ticket["pid"], ticket["signature"])):
                raise SlotError("admission ticket identity mismatch or expired")
            self.check_ticket_live(ticket)
            if chosen != ticket["request_id"]:
                raise AdmissionDeferred("queued request has no admission priority for this slot")
        return {
            "team": team,
            "request_id": None if ticket is None else ticket["request_id"],
            "grant": state["grant"] + 1,
            "wait_seconds": 0.0 if ticket is None else max(0.0, time.monotonic()-ticket["entered_at"]),
        }

    def check_ticket_live(self, ticket: dict[str, Any] | None) -> None:
        """Check cutoff/cancel immediately before a lease publication."""
        if ticket is not None and (time.monotonic() >= ticket["deadline"]
                                   or self.cancel_path(ticket).exists()):
            raise SlotError("admission ticket canceled or expired")

    def granted(self, state: dict[str, Any], stamp: dict[str, Any],
                ticket: dict[str, Any] | None) -> None:
        self._published = True
        state["grant"] = stamp["grant"]
        state["last_served"][stamp["team"]] = stamp["grant"]
        if ticket is not None:
            state["requests"].remove(ticket)
        pending = {q["team"] for q in state["requests"]}
        recent = sorted(state["last_served"], key=lambda t: state["last_served"][t], reverse=True)
        keep = set(recent[:MAX_WAITERS]) | pending
        state["last_served"] = {t: v for t, v in state["last_served"].items() if t in keep}

    def summary(self) -> dict[str, Any]:
        """Inspect demand and current assignment without disclosing owner signatures."""
        with self.locked() as state:
            free = self.free()
            assigned = assignments(state["requests"], free, state["last_served"])
            now = time.monotonic()
            return {
                "free_slots": sorted(free),
                "assignment": assigned,
                "grant_count": state["grant"],
                "last_served": state["last_served"].copy(),
                "requests": [
                    {k: q[k] for k in ("request_id", "team", "role", "client", "slots", "sequence")}
                    | {"wait_seconds": max(0.0, now-q["entered_at"])}
                    for q in state["requests"]
                ],
            }
