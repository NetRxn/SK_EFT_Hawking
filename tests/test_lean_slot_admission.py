"""Neutral-team admission tests; no provider session or live workstation."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
import os
import subprocess
import sys
import time
from threading import Event

import pytest

from scripts.lean_slots.admission import Admission, AdmissionDeferred, assignments
from scripts.lean_slots.state import DirectoryLockBusy, SlotError
from scripts.lean_slots import cli, freshness as f
from tests.lean_slot_fixtures import (
    _fresh_upstream, _stale_peer_fixture, commit, queue_controller, run,
)
from tests.lean_slot_fixtures import downstream_repo, slot_repo  # noqa: F401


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


@pytest.mark.slow
def test_canceled_live_generation_does_not_block(tmp_path, monkeypatch):
    c = queue_controller(tmp_path, monkeypatch)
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
    # Both waiters request only WT1. Free peers must not satisfy either request.
    c.acquire(1, client="codex", base_ref="main", team="red")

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


@pytest.mark.slow
def test_flock_hardlink_fails_closed(tmp_path, monkeypatch):
    c = queue_controller(tmp_path, monkeypatch)
    scheduler = Admission(c.inventory)
    assert scheduler.summary()["requests"] == []
    os.link(scheduler.lock_path, scheduler.lock_path.parent / "alias")
    with pytest.raises(SlotError, match="unsafe admission lock file"):
        scheduler.summary()


def test_flexible_skip_preserves_ticket_and_rematches_other_waiters(slot_repo, monkeypatch):
    c, _, _ = slot_repo
    scheduler = Admission(c.inventory)
    (c.inventory.worktree(1) / "keep.txt").write_text("unfinished")
    original = Admission.selection
    attempts = []

    def selection(self, q):
        attempts.append(dict(q))
        if len(attempts) == 2:
            # A numbered waiter can only use wt2. The matcher must move the
            # flexible request to wt3 while keeping both requests eligible.
            ticket(c, "other", "fixed", (2,))
        return original(self, q)

    monkeypatch.setattr(Admission, "selection", selection)
    lease = c.acquire_wait(client="codex", team="blue", base_ref="main",
                           request_id="flexible", wait_seconds=15)
    assert lease["slot"] == 3 and lease["admission"]["grant"] == 1
    assert lease["admission"]["request_id"] == "flexible"
    assert len(attempts) == 2
    assert attempts[1] == {**attempts[0], "slots": [2, 3]}
    assert scheduler.summary()["assignment"] == {2: "fixed"}
    assert c.inventory.lease(1, required=False) is None
    assert (c.inventory.worktree(1) / "keep.txt").read_text() == "unfinished"
    c.release(3)


def test_flexible_no_viable_tree_preserves_work_and_fixed_quarantine(slot_repo):
    c, _, _ = slot_repo
    for n in (1, 2):
        (c.inventory.worktree(n) / "keep.txt").write_text("unfinished")
    with pytest.raises(SlotError, match="dirty"):
        c.acquire_wait(client="codex", team="red", base_ref="main", slots=(1, 2))
    queue = Admission(c.inventory).summary()
    assert queue["requests"] == [] and queue["grant_count"] == 0
    assert queue["free_slots"] == [1, 2, 3]
    for n in (1, 2):
        assert (c.inventory.worktree(n) / "keep.txt").read_text() == "unfinished"
    with pytest.raises(SlotError, match="quarantined"):
        c.acquire_wait(client="codex", team="red", base_ref="main", slots=(1,))
    assert c.inventory.lease(1)["state"] == "QUARANTINED"
    assert c.inventory.lease(2, required=False) is None


def test_flexible_does_not_reinterpret_untyped_errors(slot_repo, monkeypatch):
    c, _, _ = slot_repo
    attempts = []

    def unknown(number, *args, **kwargs):
        attempts.append(number)
        raise SlotError(f"paired dependency wt{number} is dirty")

    monkeypatch.setattr(c, "_paired_dependency_heads", unknown)
    with pytest.raises(SlotError, match="wt1 is dirty"):
        c.acquire_wait(client="codex", team="blue", base_ref="main")
    assert attempts == [1]
    assert Admission(c.inventory).summary()["requests"] == []


def test_flexible_quarantine_is_terminal(slot_repo):

    c, _, worktrees = slot_repo
    sha = commit(worktrees[0], "keep.txt", "unabsorbed")
    with pytest.raises(SlotError, match="wt1 quarantined"):
        c.acquire_wait(client="codex", team="blue", base_ref="main")
    assert run(worktrees[0], "git", "rev-parse", "HEAD") == sha
    assert c.inventory.lease(1)["state"] == "QUARANTINED"
    summary = Admission(c.inventory).summary()
    assert summary["free_slots"] == [2, 3]
    assert summary["grant_count"] == 0 and not summary["requests"]


@pytest.mark.parametrize("fault", ["deadline", "cancel"])
def test_flexible_reselection_never_revives_expired_or_canceled_ticket(
        slot_repo, monkeypatch, fault):
    from scripts.lean_slots.state import atomic_json

    c, _, _ = slot_repo
    scheduler = Admission(c.inventory)
    (c.inventory.worktree(1) / "keep.txt").write_text("unfinished")
    original = c._dirty
    calls = []

    def dirty(path):
        calls.append(path)
        result = original(path)
        with scheduler.locked() as state:
            q, = state["requests"]
        if fault == "deadline":
            monkeypatch.setattr(time, "monotonic", lambda: q["deadline"] + 1)
        else:
            atomic_json(scheduler.cancel_path(q), {"request_id": q["request_id"],
                                                    "sequence": q["sequence"]})
        return result

    monkeypatch.setattr(c, "_dirty", dirty)
    with pytest.raises(SlotError):
        c.acquire_wait(client="codex", team="blue", base_ref="main")
    assert calls == [c.inventory.worktree(1)]
    assert scheduler.summary()["free_slots"] == [1, 2, 3]
    assert scheduler.summary()["requests"] == []


@pytest.mark.parametrize("downstream_repo", ["downstream", "private"], indirect=True)
@pytest.mark.parametrize("fault", ["unpreparable", "dirty"])
def test_flexible_role_skips_unavailable_peer_before_publication(
        downstream_repo, tmp_path, monkeypatch, capsys, fault):
    down, public, _, _, writer, _, _, pin = _stale_peer_fixture(
        downstream_repo, tmp_path, monkeypatch)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    monkeypatch.setattr(f, "_port_open", lambda *_: False)
    monkeypatch.setattr(cli.Runtime, "enabled", lambda _: False)
    peer = public.inventory.worktree(1)
    old = run(peer, "git", "rev-parse", "HEAD")
    if fault == "unpreparable":
        down.acquire(2, client="codex", base_ref="main")
        down.prepare(2)
        down.release(2)
        commit(writer, "README.md", "documentation only")
        run(writer, "git", "push", "origin", "main")
        assert f.check(public, force_fetch=True)["disposition"] == "source-equivalent-pinned"
        reason = "no qualified peer preparation"
    else:
        (peer / "preserved.txt").write_text("keep")
        reason = "paired dependency wt1 is dirty"
    with pytest.raises(SlotError, match=reason):
        down.acquire_wait(client="codex", base_ref="main", team="blue", slots=(1,))
    args = ["--inventory", str(down.inventory.source), "acquire", "--slot", "any",
            "--repo-role", down.inventory.repo_role, "--client", "codex", "--base-ref", "main",
            "--team", "blue", "--request-id", "match", "--wait-seconds", "30"]
    capsys.readouterr()
    assert cli.main(args) == 0
    lease = json.loads(capsys.readouterr().out)
    assert lease["slot"] == 2 and lease["public_dependency_sha"] == pin
    assert lease["admission"]["request_id"] == "match"
    assert ("peer_prepare" in lease) is (fault == "dirty")
    assert down.prepare(2)["state"] == "ACTIVE"
    assert run(public.inventory.worktree(2), "git", "rev-parse", "HEAD") == pin
    assert run(peer, "git", "rev-parse", "HEAD") == old
    if fault == "dirty":
        assert (peer / "preserved.txt").read_text() == "keep"
    assert all(down.inventory.lease(n, required=False) is None for n in (1, 3))
    assert Admission(down.inventory).summary()["requests"] == []
    down.release(2)


def test_dirty_peer_does_not_mask_global_freshness_loss(
        downstream_repo, tmp_path, monkeypatch):
    down, public, *_ = _stale_peer_fixture(downstream_repo, tmp_path, monkeypatch)
    (public.inventory.worktree(1) / "keep.txt").write_text("unfinished")
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    monkeypatch.setattr(f, "_port_open", lambda *_: False)
    attempts = []
    original = down._paired_dependency_heads

    def record(number, *args, **kwargs):
        attempts.append(number)
        return original(number, *args, **kwargs)

    def changed_epoch(*args, **kwargs):
        raise SlotError("paired epoch moved")

    monkeypatch.setattr(down, "_paired_dependency_heads", record)
    monkeypatch.setattr(f, "verify_admission", changed_epoch)
    with pytest.raises(SlotError, match="paired epoch moved"):
        down.acquire_wait(client="codex", team="blue", base_ref="main")
    assert attempts == [1]
    summary = Admission(down.inventory).summary()
    assert summary["free_slots"] == [1, 2, 3] and not summary["requests"]


def test_paired_role_wait_survives_actual_freshness_overlap(
        downstream_repo, tmp_path, monkeypatch, capsys):
    downstream, public, downstream_path, _ = downstream_repo
    _fresh_upstream(public.repo, tmp_path, "public")
    _fresh_upstream(downstream_path, tmp_path, "downstream")
    public.build()
    downstream.build()
    # Ordinary fixture roots intentionally do not activate a real host runtime.
    # Force actual managed controller freshness path, not endpoint activation.
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    monkeypatch.setattr(cli.Runtime, "enabled", lambda _: False)
    first_defer = Event()
    original_check = f.check
    def observed(controller, **kwargs):
        receipt = original_check(controller, **kwargs)
        if (receipt["disposition"] == "deferred"
                and receipt.get("deferred_kind") == "lock-contention"):
            assert receipt["repositories"] == []
            assert receipt["reason"] == "another freshness caller holds the lock"
            first_defer.set()
        return receipt
    monkeypatch.setattr(f, "check", observed)
    args = ["--inventory", str(downstream.inventory.source), "acquire", "--slot", "1",
            "--repo-role", "downstream", "--client", "codex", "--base-ref", "main",
            "--team", "blue", "--request-id", "blue-overlap", "--wait-seconds", "15"]
    with ThreadPoolExecutor(max_workers=1) as pool:
        with public._freshness_lock():
            pending = pool.submit(cli.main, args)
            assert first_defer.wait(5)
            assert not pending.done()
            records = Admission(public.inventory).summary()["requests"]
            assert [(q["request_id"], q["team"]) for q in records] == [("blue-overlap", "blue")]
            assert public.inventory.lease(1, required=False) is None
        assert pending.result(timeout=15) == 0
    lease = json.loads(capsys.readouterr().out)
    assert lease["slot"] == 1 and lease["repo_role"] == "downstream"
    assert lease["public_dependency_sha"]
    assert lease["admission"]["request_id"] == "blue-overlap"
    assert lease["freshness_admission"]["disposition"] in {
        "current", "source-equivalent-pinned", "refreshed"}
    assert Admission(public.inventory).summary()["requests"] == []
    downstream.release(1)


@pytest.mark.slow
@pytest.mark.parametrize("disposition,tag,reason,retry", [
    ("deferred", "lock-contention", "arbitrary lock message", True),
    ("deferred", None, "another freshness caller holds the lock", False),
    ("deferred", None, "host build/copy activity cannot be established", False),
    ("deferred", None, "live lease wt2; preserve its pin", False),
    ("blocked", "lock-contention", "bad receipt/role", False),
    ("blocked", None, "upstream freshness unknown", False),
    ("refresh-needed", None, "new upstream", False),
])
def test_only_typed_lock_receipt_retries(tmp_path, monkeypatch,
                                       disposition, tag, reason, retry):
    downstream = queue_controller(tmp_path, monkeypatch, role="downstream")
    # The failure precedes worktree access. The overlap test above exercises
    # actual paired admission and Git ref observations.
    monkeypatch.setattr(downstream, "_primary_sha", lambda ref: "a" * 40)
    receipt = {"disposition": disposition, "repositories": [], "reason": reason}
    if tag is not None:
        receipt["deferred_kind"] = tag
    calls = []
    def check(*args, **kwargs):
        calls.append(True)
        return receipt
    monkeypatch.setattr(f, "check", check)
    monkeypatch.setattr(f, "managed", lambda _: True)
    with pytest.raises(SlotError, match=reason) as e:
        f.admission_snapshot(downstream, allow_pinned=False)
    assert isinstance(e.value, DirectoryLockBusy) is retry
    if not retry:
        # Controller.acquire_wait does not spend the requested budget on an
        # unknown/blocked/malformed condition; no implicit pinned fallback.
        with pytest.raises(SlotError, match=reason) as blocked:
            downstream.acquire_wait(client="codex", base_ref="main",
                                    team="blue", slots=(1,), wait_seconds=15)
        assert not isinstance(blocked.value, DirectoryLockBusy)
        assert len(calls) == 2
        assert Admission(downstream.inventory).summary()["requests"] == []
        assert downstream.inventory.lease(1, required=False) is None
