"""Exact #2321+2322 CLI composition controls, no real runtime activation."""
from contextlib import contextmanager
import json

import pytest

from scripts.lean_slots import cli
from tests.test_lean_slot_admission import queue_controller
from tests.test_lean_slots import commit, run, slot_repo  # noqa: F401


def test_cli_wait_holds_activity_and_preserves_fixed_acquire(slot_repo, monkeypatch, capsys):
    controller, repo, worktrees = slot_repo
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID")
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "first")
    controller.build()
    events = []
    class TestRuntime:
        @staticmethod
        def enabled(_controller):
            return True

        def __init__(self, _inventory):
            pass

        @contextmanager
        def activity(self, *, wake):
            events.append(("enter", wake))
            try:
                yield
            finally:
                events.append(("exit",))
    monkeypatch.setattr(cli, "Runtime", TestRuntime)
    monkeypatch.delenv("LEAN_SLOT_TEAM", raising=False)
    original_wait = cli.Controller.acquire_wait
    def wait(self, **kwargs):
        assert events[-1] == ("enter", True)
        events.append(("wait", kwargs["slots"]))
        return original_wait(self, **kwargs)
    monkeypatch.setattr(cli.Controller, "acquire_wait", wait)
    args = ["--inventory", str(controller.inventory.source), "acquire",
            "--client", "codex", "--base-ref", "main"]

    assert cli.main(args + ["--slot", "1"]) == 0
    fixed = json.loads(capsys.readouterr().out)
    assert fixed["slot"] == 1
    assert events == [("enter", True), ("exit",)]
    events.clear()

    assert cli.main(args + ["--slot", "any", "--team", "red",
                           "--wait-seconds", "4", "--request-id", "red1"]) == 0
    got = json.loads(capsys.readouterr().out)
    assert got["slot"] in (2, 3)
    assert got["admission"]["team"] == "red"
    assert events == [("enter", True), ("wait", (1, 2, 3)), ("exit",)]

    controller.release(got["slot"])

    def call(command):
        assert cli.main(args[:2] + [command, "--slot", "1"]) == 0
        return json.loads(capsys.readouterr().out)

    assert call("prepare")["state"] == "ACTIVE"
    proof = "lean/Result.lean"
    head = commit(worktrees[0], proof, "example : True := trivial")
    assert call("ready")["ready_head"] == head
    retained = call("handback")
    assert retained["head"] == head
    assert run(worktrees[0], "git", "rev-parse", "HEAD") == fixed["base_sha"]
    assert run(repo, "git", "rev-parse", "main") == fixed["base_sha"]

    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "next")
    assert cli.main(args + ["--slot", "1"]) == 0
    assert json.loads(capsys.readouterr().out)["owner_session_hash"] != fixed["owner_session_hash"]
    assert call("prepare")["state"] == "ACTIVE"
    assert not (worktrees[0] / proof).exists()
    assert cli.main(args[:2] + ["pending"]) == 0
    assert json.loads(capsys.readouterr().out)["results"] == [retained]
    assert cli.main(args[:2] + ["release", "--slot", "1"]) == 0
    assert controller.inventory.lease(1, required=False) is None


@pytest.mark.slow
def test_cli_rejects_invalid_wait_without_waking(tmp_path, monkeypatch, capsys):
    controller = queue_controller(tmp_path, monkeypatch)
    class NoWake:
        @staticmethod
        def enabled(_controller):
            return True

        def __init__(self, _inventory):
            raise AssertionError("invalid admission woke runtime")
    monkeypatch.setattr(cli, "Runtime", NoWake)
    monkeypatch.delenv("LEAN_SLOT_TEAM", raising=False)
    args = ["--inventory", str(controller.inventory.source), "acquire",
            "--client", "codex", "--base-ref", "main"]
    for extra in (
        ["--slot", "any"],
        ["--slot", "any", "--team", "red", "--wait-seconds", "nan"],
        ["--slot", "any", "--team", "red", "--wait-seconds", "901"],
        ["--slot", "any", "--team", "bad!"],
        ["--slot", "1", "--request-id", "req"],
        ["--slot", "4"],
        ["--slot", "any", "--team", "red", "--repo-role", "not-public"],
    ):
        assert cli.main(args + extra) == 2
        assert not capsys.readouterr().out
    assert all(controller.inventory.lease(n, required=False) is None for n in (1,2,3))


def test_persistent_admission_inode_does_not_block_runtime_stop_rewake(slot_repo, monkeypatch):
    """Real queue + lease + lifecycle locks; endpoint and daemon I/O simulated."""
    from scripts.lean_slots import runtime as module
    from scripts.lean_slots.admission import Admission

    controller, _, _ = slot_repo
    runtime = module.Runtime.__new__(module.Runtime)
    runtime.controller = runtime.public = controller
    runtime.controllers = [controller]
    runtime.root = controller.inventory.state_root / "runtime"
    events = []

    class NoEndpointIO:
        def __init__(self, inventory):
            assert inventory.state_root == controller.inventory.state_root

        def global_backend_count(self):
            return 0

        def process_state(self, kind, number):
            return "down"

        def cached_tool_list(self):
            return ["fixture"]

        def start(self, *, cached_only=False):
            assert cached_only
            events.append("start")

        def stop(self):
            events.append("stop")

        def status(self):
            return {"slots": [
                {"proxy_running": False, "backend_running": False,
                 "proxy_state": "down", "backend_state": "down"}
                for _ in range(3)
            ]}

    monkeypatch.setattr(runtime, "_resolve", lambda: None)
    monkeypatch.setattr(module, "Supervisor", NoEndpointIO)
    monkeypatch.setattr(module, "_port_open", lambda *_: False)
    monkeypatch.setattr(module, "heavy_lock_path",
                        lambda: runtime.root / "fixture-heavy.lock")
    monkeypatch.setattr(runtime, "_spawn_daemon", lambda: events.append("daemon"))

    with runtime.activity(wake=True):
        lease = controller.acquire_wait(client="codex", base_ref="main",
                                        team="red", wait_seconds=4)
        assert runtime._busy_reason() == "one or more shared numbered slots have leases"
    path = Admission(controller.inventory).lock_path
    assert path.is_file()
    inode = path.stat().st_ino
    assert path.parent != controller.inventory.state_root / "locks"

    with runtime.activity():
        controller.release(lease["slot"])
    assert runtime._busy_reason() is None
    assert runtime.stop()["state"] == "dormant"
    assert path.stat().st_ino == inode
    assert events == ["start", "daemon", "stop"]

    with runtime.activity(wake=True):
        lease = controller.acquire_wait(client="codex", base_ref="main",
                                        team="blue", wait_seconds=4)
    with runtime.activity():
        controller.release(lease["slot"])
    assert runtime._busy_reason() is None
    assert path.stat().st_ino == inode
    assert runtime.stop()["state"] == "dormant"
    assert events == ["start", "daemon", "stop", "start", "daemon", "stop"]
