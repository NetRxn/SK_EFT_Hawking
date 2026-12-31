"""Rolling ADR-008 work through the CLI with local Git remotes and inert builds."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import time

import pytest

from scripts.lean_slots import cli, freshness, state
from scripts.lean_slots.admission import Admission
from scripts.lean_slots.supervisor import Supervisor
from tests.lean_slot_fixtures import _stale_peer_fixture, commit, run
from tests.lean_slot_fixtures import downstream_repo, slot_repo  # noqa: F401


pytestmark = pytest.mark.parametrize("downstream_repo", ["private"], indirect=True)


@pytest.fixture()
def pair(downstream_repo, tmp_path, monkeypatch):
    down, public, _, _, dw, pw, _, _ = _stale_peer_fixture(
        downstream_repo, tmp_path, monkeypatch)
    for role, writer in ((down, dw), (public, pw)):
        assert role.inventory.state_root == tmp_path / "state"
        assert role.inventory.raw["build"]["command"] == ["/usr/bin/true"]
        for repo in (role.repo, writer):
            assert repo.resolve().is_relative_to(tmp_path)
            origin = run(repo, "git", "remote", "get-url", "origin")
            assert Path(origin).resolve().is_relative_to(tmp_path)
    assert state.heavy_lock_path().is_relative_to(tmp_path)
    assert os.environ["LEAN_SLOT_SKIP_SUPERVISOR"] == "1"
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID")
    monkeypatch.setattr(freshness, "_host_idle", lambda _: None)
    monkeypatch.setattr(freshness, "_port_open", lambda *_: False)
    monkeypatch.setattr(cli, "managed_workspace", freshness.managed)
    monkeypatch.setattr(cli.Runtime, "enabled", lambda _: False)
    return public, down, {public: pw, down: dw}


def _args(role, verb, number=None):
    args = ["--inventory", str(role.inventory.source), verb]
    if number is not None:
        args += ["--slot", str(number)]
    if verb == "acquire":
        args += ["--client", "codex", "--team", "codex", "--base-ref", "main",
                 "--repo-role", role.inventory.repo_role, "--wait-seconds", "30"]
    if verb == "freshness":
        args += ["--refresh", "--force-fetch"]
    return args


@pytest.fixture()
def call(pair, monkeypatch, capsys):
    def invoke(role, owner, verb, number=None, *, code=0):
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", owner)
        capsys.readouterr()
        actual = cli.main(_args(role, verb, number))
        out, err = capsys.readouterr()
        assert actual == code, (verb, owner, out, err)
        if code == 2:
            assert "slotctl:" in err
            return err
        return json.loads(out)
    return invoke


# A separate interpreter gives the waiter its own stable owner environment.
_WAITER = """
import os, sys
from pathlib import Path
from scripts.lean_slots import cli, freshness, state
root = Path(sys.argv[1])
assert Path(os.environ['LEAN_SLOT_STATE_DIR']) == root / 'state'
assert Path(sys.argv[3]).resolve().is_relative_to(root)
assert os.environ['LEAN_SLOT_SKIP_SUPERVISOR'] == '1'
state.heavy_lock_path = lambda: root / 'heavy.lock'
freshness.managed = lambda _: True
cli.managed_workspace = freshness.managed
freshness._host_idle = lambda _: None
freshness._port_open = lambda *_: False
cli.Runtime.enabled = lambda _: False
sys.exit(cli.main(sys.argv[2:]))
"""


def _wait_for_slot(role, tmp_path):
    proc = subprocess.run(
        [sys.executable, "-B", "-c", _WAITER, str(tmp_path), *_args(role, "acquire", "any")],
        env=dict(os.environ, LEAN_SLOT_OWNER_SESSION="fourth"),
        cwd=Path(__file__).resolve().parents[1], capture_output=True, text=True, timeout=50)
    assert proc.returncode == 0, (proc.stdout, proc.stderr)
    return json.loads(proc.stdout)


def _prepare(call, role, owner, number):
    active = call(role, owner, "prepare", number)
    assert active["state"] == "ACTIVE"
    assert active["freshness_admission"]["disposition"] in {"current", "refreshed"}
    return active


def _ready(call, role, owner, number, name):
    head = commit(role.inventory.worktree(number), f"lean/{name}.lean",
                  f"theorem {name} : True := True.intro\n")
    ready = call(role, owner, "ready", number)
    assert ready["state"] == "READY_TO_ABSORB" and ready["ready_head"] == head
    return ready


def _primary(role):
    return run(role.repo, "git", "rev-parse", "HEAD"), role.inventory.epoch_path().read_bytes()


def _handback(call, role, owner, ready):
    number = ready["slot"]
    result = call(role, owner, "handback", number)
    assert result["head"] == ready["ready_head"]
    assert result["base"] == ready["base_sha"]
    assert result["epoch"] == ready["prepared_epoch"]
    assert result["public_dependency_sha"] == ready.get("public_dependency_sha")
    assert run(role.repo, "git", "show-ref", "--verify", "--hash", result["ref"]) == result["head"]
    wt = role.inventory.worktree(number)
    assert run(wt, "git", "rev-parse", "HEAD") == result["base"]
    assert run(wt, "git", "status", "--porcelain") == ""
    return result


def _publish(role, writer, result):
    # Simulate the reviewed upstream merge using the retained ref in this fixture.
    remote = Path(run(writer, "git", "remote", "get-url", "origin"))
    assert run(remote, "git", "rev-parse", "main") == result["base"]
    run(writer, "git", "fetch", str(role.repo), result["ref"])
    assert run(writer, "git", "rev-parse", "FETCH_HEAD") == result["head"]
    run(writer, "git", "merge", "--no-ff", "-m", "fixture publication", "FETCH_HEAD")
    assert run(writer, "git", "rev-parse", "HEAD^{tree}") == run(
        role.repo, "git", "rev-parse", result["head"] + "^{tree}")
    run(writer, "git", "push", "origin", "main")
    return run(writer, "git", "rev-parse", "HEAD")


@pytest.mark.parametrize("public_first", [True, False])
def test_mixed_waves_with_waiter_and_concurrent_publication(pair, call, tmp_path, public_first):
    public, down, writers = pair
    first, other = (public, down) if public_first else (down, public)
    queue = Admission(first.inventory)
    before = {r: _primary(r) for r in writers}
    leads = ((first, "first"), (first, "second"), (other, "third"))
    for n, (role, owner) in enumerate(leads, 1):
        assert call(role, owner, "acquire", "any")["slot"] == n
        _prepare(call, role, owner, n)
    early = _ready(call, first, "first", 1, "Early")
    same = _ready(call, first, "second", 2, "SameRole")
    stale = public.inventory.lean_root(1) / ".lake/build/Early.olean"
    if public_first:
        call(first, "first", "absorb", 1, code=2)
        assert first.inventory.lease(1)["state"] == "READY_TO_ABSORB"
        stale.write_text("unpublished")
        with state.heavy_lock():
            assert "already locked" in call(first, "first", "handback", 1, code=2)
            assert first.inventory.lease(1)["state"] == "READY_TO_ABSORB"
    with ThreadPoolExecutor(max_workers=1) as pool:
        waiter = pool.submit(_wait_for_slot, other, tmp_path)
        deadline = time.monotonic() + 15
        while time.monotonic() < deadline:
            if waiter.done():
                pytest.fail(f"fourth lead admitted unexpectedly: {waiter.result()}")
            try:
                summary = queue.summary()
                if summary["requests"]:
                    break
            except state.DirectoryLockBusy:
                pass
            time.sleep(0.05)
        else:
            pytest.fail("fourth lead never queued")
        assert summary["free_slots"] == [] and summary["grant_count"] == 3
        retained = _handback(call, first, "first", early)
        grant = waiter.result()
        assert grant["slot"] == 1 and grant["owner_session_hash"] != early["owner_session_hash"]
    _prepare(call, other, "fourth", 1)
    if public_first:
        assert not stale.exists()
    assert queue.summary()["grant_count"] == 4 and not queue.summary()["requests"]
    assert call(other, "fourth", "pending")["results"] == []
    first_pending = call(first, "successor", "pending")["results"]
    assert [r["ref"] for r in first_pending] == [retained["ref"]]
    assert {r: _primary(r) for r in writers} == before

    published = _publish(first, writers[first], retained)
    deferred = call(first, "successor", "freshness", code=1)
    assert deferred["disposition"] == "deferred" and "live lease" in deferred["reason"]
    assert first.inventory.lease(2)["state"] == "READY_TO_ABSORB"
    assert other.inventory.lease(3)["state"] == "ACTIVE"
    cross = _ready(call, other, "third", 3, "CrossRole")
    replacement = _ready(call, other, "fourth", 1, "Replacement")
    remaining = [(first, "second", same), (other, "third", cross)]
    if not public_first:
        remaining.reverse()
    remaining.append((other, "fourth", replacement))
    results = {first: [], other: []}
    for role, owner, ready in remaining:
        results[role].append(_handback(call, role, owner, ready))
    assert {r: _primary(r) for r in writers} == before
    assert queue.summary()["free_slots"] == [1, 2, 3]

    refreshed = call(public, "successor", "freshness")
    assert refreshed["disposition"] == "refreshed"
    assert _primary(first)[0] == published
    assert len(refreshed["repositories"]) == 2
    assert all(r["epoch_matches"] and r["primary_sha"] == r["upstream_sha"]
               for r in refreshed["repositories"])
    assert (first.repo / "lean/Early.lean").is_file()
    assert run(first.repo, "git", "rev-parse", retained["ref"]) == retained["head"]
    # A single new lead can now produce another independent result in each role.
    for n, role in enumerate((down, public), 1):
        assert call(role, "successor", "acquire", "any")["slot"] == n
        active = _prepare(call, role, "successor", n)
        assert active["base_sha"] == _primary(role)[0]
        if role is down:
            assert active["public_dependency_sha"] == _primary(public)[0]
        assert (role.inventory.worktree(n) / "lean/Early.lean").exists() == (role is first)
    for n, role in ((2, public), (1, down)):
        ready = _ready(call, role, "successor", n, f"Next{n}")
        results[role].append(_handback(call, role, "successor", ready))
        pending = {r["ref"]: r["head"] for r in call(role, "reader", "pending")["results"]}
        for result in results[role]:
            assert pending[result["ref"]] == result["head"]
            assert run(role.repo, "git", "rev-parse", result["ref"]) == result["head"]
    assert queue.summary()["grant_count"] == 6 and queue.summary()["free_slots"] == [1, 2, 3]


def test_fixed_refusal_and_flexible_handback_preserve_dirty_peer(pair, call, monkeypatch):
    public, down, _ = pair
    unsaved = public.inventory.worktree(1) / "unsaved.txt"
    unsaved.write_text("keep")
    assert "dirty" in call(down, "lead", "acquire", 1, code=2)
    assert call(down, "lead", "acquire", "any")["slot"] == 2
    _prepare(call, down, "lead", 2)
    ready = _ready(call, down, "lead", 2, "Flexible")
    artifact = down.inventory.lean_root(2) / ".lake/build/Flexible.olean"
    artifact.write_text("unpublished")
    with state.heavy_lock():
        for role in (down, public):
            with monkeypatch.context() as patch:
                patch.setattr(state.Inventory, "paired_inventory",
                              lambda inv: public.inventory if inv is down.inventory else None)
                patch.setitem(role.inventory.raw["server"], "backend_policy", "default")
                with pytest.raises(state.DirectoryLockBusy):
                    down.handback(2)
        source = down.repo / "lean/.lake/build"
        source.rename(source.with_name("missing"))
        assert "missing or unbuilt" in call(down, "lead", "handback", 2, code=2)
        assert down.inventory.lease(2)["state"] == "READY_TO_ABSORB"
        source.with_name("missing").rename(source)
        result = _handback(call, down, "lead", ready)
        assert artifact.exists()
        summary = Admission(down.inventory).summary()
        assert summary["grant_count"] == 1 and summary["free_slots"] == [1, 2, 3]
        assert not summary["requests"] and unsaved.read_text() == "keep"
        assert call(down, "next", "acquire", 2)["slot"] == 2
        assert "remains ACQUIRED" in call(down, "next", "prepare", 2, code=2)
        assert artifact.exists()
    active = _prepare(call, down, "next", 2)
    assert active["public_dependency_sha"] == result["public_dependency_sha"]
    assert not artifact.exists() and unsaved.read_text() == "keep"
    assert call(down, "next", "pending")["results"] == [result]
    retry = _ready(call, down, "next", 2, "Retry")
    artifact.write_text("unpublished")

    def stop_failed(self, number):
        raise state.SlotError("backend stop failed")

    with state.heavy_lock():
        with monkeypatch.context() as patch:
            patch.delenv("LEAN_SLOT_SKIP_SUPERVISOR")
            patch.setattr(Supervisor, "_assert_backend_owned_or_stopped", lambda *_: None)
            patch.setattr(Supervisor, "_stop_backend_unlocked", stop_failed)
            assert "backend stop failed" in call(down, "next", "handback", 2, code=2)
        assert "already locked" in call(down, "next", "handback", 2, code=2)
        assert down.inventory.lease(2)["state"] == "HANDING_BACK"
    _handback(call, down, "next", retry)
    assert not artifact.exists()


@pytest.mark.parametrize("fault", ["head", "peer"])
def test_turnover_cannot_recycle_changed_ready_result(pair, call, fault):
    public, down, _ = pair
    before = _primary(down)
    call(down, "owner", "acquire", 1)
    _prepare(call, down, "owner", 1)
    ready = _ready(call, down, "owner", 1, "Original")
    assert "owner mismatch" in call(down, "successor", "handback", 1, code=2)
    wt, peer = down.inventory.worktree(1), public.inventory.worktree(1)
    changed = wt if fault == "head" else peer
    head = commit(changed, "lean/Unexpected.lean", "theorem Unexpected : True := True.intro\n")
    call(down, "owner", "handback", 1, code=2)
    assert run(changed, "git", "rev-parse", "HEAD") == head
    assert (wt / "lean/Original.lean").is_file() and _primary(down) == before
    assert down.inventory.lease(1)["owner_session_hash"] == ready["owner_session_hash"]
    assert call(down, "successor", "pending")["results"] == []
    assert Admission(down.inventory).summary()["free_slots"] == [2, 3]
