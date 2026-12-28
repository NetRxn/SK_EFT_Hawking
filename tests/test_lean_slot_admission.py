"""Neutral-team admission tests; no provider session or live workstation."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
import os
import subprocess
import sys
import time

import pytest

from scripts.lean_slots.admission import Admission, AdmissionDeferred, assignments
from scripts.lean_slots.state import DirectoryLockBusy, SlotError
from tests.test_lean_slots import slot_repo, downstream_repo  # noqa: F401


def ticket(controller, team, request_id, slots=(1, 2, 3)):
    return Admission(controller.inventory).enqueue(
        team=team, client="codex", owner=controller._owner(),
        slots=slots, wait_seconds=30, request_id=request_id,
    )


def admit(controller, request):
    number = Admission(controller.inventory).selection(request)
    assert number is not None
    return controller.acquire(
        number, client="codex", base_ref="main",
        team=request["team"], _ticket=request,
    )


def test_maximal_compatible_matching():
    masks = [tuple(n for n in (1, 2, 3) if m & (1 << (n - 1))) for m in range(1, 8)]
    for allowed in product(masks, repeat=3):
        rows = [
            {"sequence": i + 1, "request_id": str(i), "team": ("red", "blue")[i % 2],
             "slots": slots}
            for i, slots in enumerate(allowed)
        ]
        for m in range(8):
            free = {n for n in (1, 2, 3) if m & (1 << (n - 1))}
            got = assignments(rows, free, {"red": 8, "blue": 7})
            candidates = product(*[(0, *[n for n in q["slots"] if n in free]) for q in rows])
            choices = [tuple(n for n in choice if n) for choice in candidates]
            maximum = max(len(choice) for choice in choices if len(choice) == len(set(choice)))
            assert len(got) == maximum
            assert len(set(got.values())) == len(got)
            assert all(n in rows[int(request)]["slots"] for n, request in got.items())


def test_competing_eligible_requests_on_shared_roles(downstream_repo):
    down, pub, _, _ = downstream_repo
    for number in (1, 2, 3):
        assert pub.acquire(number, client="codex", base_ref="main", team="red")["slot"] == number
    b = ticket(down, "blue", "blue-1")
    a = ticket(pub, "red", "red-1")
    assert Admission(down.inventory).selection(b) is None
    pub.release(2)
    assert Admission(down.inventory).selection(b) == 2
    assert Admission(pub.inventory).selection(a) is None
    with pytest.raises(AdmissionDeferred, match="priority"):
        pub.acquire(2, client="codex", base_ref="main", team="red")
    lease = admit(down, b)
    assert lease["repo_role"] == down.inventory.repo_role
    assert lease["public_dependency_sha"]
    down.release(2)
    assert admit(pub, a)["slot"] == 2
    for number in (1, 2, 3):
        pub.release(number)
    assert Admission(pub.inventory).summary()["free_slots"] == [1, 2, 3]


def test_cancellation_dedup_restricted_and_idle_capacity(slot_repo):
    c, _, _ = slot_repo
    scheduler = Admission(c.inventory)
    a = ticket(c, "red", "red-1")
    b = ticket(c, "blue", "blue-1", (1,))
    assert scheduler.selection(b) == 1
    assigned = scheduler.selection(a)
    assert assigned in (2, 3)
    idle = 3 if assigned == 2 else 2
    assert c.acquire(idle, client="codex", base_ref="main", team="red")["slot"] == idle
    with pytest.raises(SlotError, match="duplicate"):
        ticket(c, "blue", "blue-1")
    scheduler.cancel(b)
    assert b["request_id"] not in {q["request_id"] for q in scheduler.summary()["requests"]}
    b2 = ticket(c, "blue", "blue-1", (1,))
    assert b2["sequence"] > b["sequence"]
    scheduler.cancel(b2)
    lease = admit(c, a)
    with pytest.raises(SlotError, match="already owns"):
        ticket(c, "red", a["request_id"])
    c.release(lease["slot"])
    c.release(idle)
    assert scheduler.summary()["free_slots"] == [1, 2, 3]


def test_canceled_live_generation_does_not_block(slot_repo):
    c, _, _ = slot_repo
    scheduler = Admission(c.inventory)
    q = ticket(c, "red", "same", (1,))
    # Simulate interruption while the admission lock is busy. Publication of
    # a cancellation marker needs no lock and excludes this generation.
    from scripts.lean_slots.state import atomic_json
    atomic_json(scheduler.cancel_path(q), {"request_id": q["request_id"], "sequence": q["sequence"]})
    assert scheduler.summary()["requests"] == []
    q2 = ticket(c, "red", "same", (1,))
    assert q2["sequence"] != q["sequence"]
    assert scheduler.selection(q2) == 1
    scheduler.cancel(q2)


def wait_for_requests(controller, count, timeout=15):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        try:
            if len(Admission(controller.inventory).summary()["requests"]) == count:
                return
        except DirectoryLockBusy:
            pass
        time.sleep(0.05)
    raise AssertionError("waiting CLI requests did not register")


def test_concurrent_wait_nonpreemptive_release(slot_repo):
    c, _, _ = slot_repo
    for number in (1, 2, 3):
        c.acquire(number, client="codex", base_ref="main", team="red")

    def acquire(team):
        return c.acquire_wait(client="codex", base_ref="main", team=team,
                              slots=(1,), wait_seconds=20, request_id=team)

    with ThreadPoolExecutor(max_workers=2) as pool:
        blue = pool.submit(acquire, "blue")
        wait_for_requests(c, 1)
        red = pool.submit(acquire, "red")
        wait_for_requests(c, 2)
        assert not blue.done() and not red.done()
        c.release(1)
        assert blue.result(timeout=25)["slot"] == 1
        assert not red.done()
        c.release(1)
        assert red.result(timeout=25)["slot"] == 1
    for number in (1, 2, 3):
        c.release(number)
    assert Admission(c.inventory).summary()["requests"] == []


def test_neutral_separate_processes_real_queue_lock(slot_repo, monkeypatch):
    """Two neutral session-owned waiters using the same provider label."""
    c, _, _ = slot_repo
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID", raising=False)
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "initial-owner")
    for n in (1, 2, 3):
        c.acquire(n, client="codex", base_ref="main", team="red")

    program = (
        "import json,sys; from scripts.lean_slots import Controller; "
        "from scripts.lean_slots.state import Inventory; "
        "c=Controller(Inventory.load(sys.argv[1])); "
        "print(json.dumps(c.acquire_wait(client='codex',base_ref='main',"
        "team=sys.argv[2],slots=(1,),wait_seconds=20,request_id=sys.argv[2])))"
    )
    children = []
    try:
        for team in ("blue", "red"):
            env = os.environ.copy()
            env["LEAN_SLOT_OWNER_SESSION"] = f"neutral-{team}"
            proc = subprocess.Popen(
                [sys.executable, "-c", program, str(c.inventory.source), team],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env,
            )
            children.append(proc)
            wait_for_requests(c, len(children))
        assert all(proc.poll() is None for proc in children)
        c.release(1)
        out, err = children[0].communicate(timeout=25)
        assert children[0].returncode == 0, err
        assert json.loads(out)["admission"]["team"] == "blue"
        assert children[1].poll() is None
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "neutral-blue")
        c.release(1)
        out, err = children[1].communicate(timeout=25)
        assert children[1].returncode == 0, err
        assert json.loads(out)["admission"]["team"] == "red"
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "neutral-red")
        c.release(1)
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "initial-owner")
        c.release(2)
        c.release(3)
        assert Admission(c.inventory).summary()["requests"] == []
    finally:
        for proc in children:
            if proc.poll() is None:
                proc.terminate()
                proc.wait(timeout=10)

def test_continuous_competition_favors_last_unserved_team():
    rows = [
        {"sequence": i + 1, "request_id": str(i), "team": ("red", "blue")[i % 2],
         "slots": (1,)}
        for i in range(12)
    ]
    served = {"red": 5, "blue": 4}
    order = []
    for grant in range(6, 18):
        chosen = assignments(rows, {1}, served)[1]
        row = next(q for q in rows if q["request_id"] == chosen)
        rows.remove(row)
        order.append(row["team"])
        served[row["team"]] = grant
    assert order == ["blue", "red"] * 6


def test_stale_waiter_pruned_without_reclaiming_active_lease(slot_repo):
    c, _, _ = slot_repo
    scheduler = Admission(c.inventory)
    lease = c.acquire(1, client="codex", base_ref="main", team="red")
    stale = ticket(c, "blue", "stale", (2,))
    with scheduler.locked() as state:
        queued = next(q for q in state["requests"] if q["request_id"] == stale["request_id"])
        queued["signature"] = "definitely-not-current-process"
        state["last_process_check"] = 0.0
    assert scheduler.summary()["requests"] == []
    assert c.inventory.lease(1) == lease
    assert c.acquire(2, client="codex", base_ref="main", team="red")["slot"] == 2
    c.release(1)
    c.release(2)


@pytest.mark.parametrize("mode", ["deadline", "canceled"])
def test_ticket_rejected_at_publication_after_authorization(slot_repo, monkeypatch, mode):
    """A cutoff after eligibility/ancestry checks cannot publish an ordinary lease."""
    from scripts.lean_slots import admission as module
    from scripts.lean_slots.state import atomic_json
    c, _, _ = slot_repo
    q = ticket(c, "red", "cutoff", (1,))
    old_authorize = Admission.authorize

    def expire_or_cancel(self, *args, **kwargs):
        stamp = old_authorize(self, *args, **kwargs)
        if mode == "deadline":
            monkeypatch.setattr(module.time, "monotonic", lambda: q["deadline"] + 1)
        else:
            atomic_json(self.cancel_path(q), {"request_id": q["request_id"],
                                                "sequence": q["sequence"]})
        return stamp
    monkeypatch.setattr(Admission, "authorize", expire_or_cancel)
    with pytest.raises(SlotError, match="canceled or expired"):
        c.acquire(1, client="codex", base_ref="main", team="red", _ticket=q)
    assert c.inventory.lease(1, required=False) is None
    assert Admission(c.inventory).summary()["requests"] == []


def test_slow_dirty_check_does_not_publish_expired_quarantine(slot_repo, monkeypatch):
    from scripts.lean_slots import admission as module
    c, _, _ = slot_repo
    q = ticket(c, "red", "quarantine-cutoff", (1,))
    original_dirty = c._dirty

    def dirty(worktree):
        original_dirty(worktree)
        monkeypatch.setattr(module.time, "monotonic", lambda: q["deadline"] + 1)
        return ["untracked.txt"]
    monkeypatch.setattr(c, "_dirty", dirty)
    with pytest.raises(SlotError, match="identity mismatch or expired"):
        c.acquire(1, client="codex", base_ref="main", team="red", _ticket=q)
    assert c.inventory.lease(1, required=False) is None


def test_flock_hardlink_fails_closed(slot_repo):
    c, _, _ = slot_repo
    scheduler = Admission(c.inventory)
    assert scheduler.summary()["requests"] == []
    os.link(scheduler.lock_path, scheduler.lock_path.parent / "alias")
    with pytest.raises(SlotError, match="unsafe admission lock file"):
        scheduler.summary()
