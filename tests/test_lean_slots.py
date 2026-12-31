"""Acceptance-focused tests for the ADR-008 shared Lean slot controller."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from types import SimpleNamespace
from pathlib import Path

import pytest

from scripts.lean_slots.controller import Controller
from scripts.lean_slots.proxy import LeaseGate
from scripts.lean_slots.state import DirectoryLockBusy, Inventory, SlotError
from scripts.lean_slots.state import atomic_json, process_start_signature, read_json
from scripts.lean_slots.supervisor import Supervisor
from tests.lean_slot_fixtures import (
    _actual_paired_wrapper, _fixture_commissioned_upgrade_mode, _fresh_commit,
    _fresh_upstream, _stale_peer_fixture, commit, run,
)
from tests.lean_slot_fixtures import downstream_repo, slot_config, slot_repo  # noqa: F401


def prepare(controller: Controller, number: int, *, client: str = "codex") -> None:
    controller.acquire(number, client=client, base_ref="main")
    controller.prepare(number)


def test_inventory_is_exactly_three_global_slots(slot_repo) -> None:
    controller, _, _ = slot_repo
    assert set(controller.inventory.raw["slots"]) == {"1", "2", "3"}
    assert controller.inventory.raw["max_active_slots"] == 3
    with pytest.raises(SlotError, match="one of 1, 2, 3"):
        controller.acquire(4, client="codex", base_ref="main")


def test_cross_client_collision_fails_closed(slot_repo) -> None:
    controller, _, _ = slot_repo
    controller.acquire(1, client="codex", base_ref="main")
    with pytest.raises(SlotError, match="already leased by codex"):
        controller.acquire(1, client="claude", base_ref="main")


def test_trusted_local_lease_needs_no_client_token(slot_repo) -> None:
    controller, _, _ = slot_repo
    lease = controller.acquire(1, client="codex", base_ref="main")
    assert lease["client_auth"] == "trusted-local"
    assert "token_hash" not in lease
    assert not controller.inventory.client_token_path("codex").exists()


def test_bearer_lease_retains_client_token_binding(slot_repo) -> None:
    controller, _, _ = slot_repo
    controller.inventory.raw["server"]["client_auth"] = "bearer"
    lease = controller.acquire(1, client="codex", base_ref="main")
    assert lease["client_auth"] == "bearer"
    assert lease["token_hash"]
    assert controller.inventory.client_token_path("codex").exists()


def test_client_auth_mode_cannot_change_under_an_existing_lease(slot_repo) -> None:
    controller, _, _ = slot_repo
    controller.acquire(1, client="codex", base_ref="main")
    controller.inventory.raw["server"]["client_auth"] = "bearer"
    with pytest.raises(SlotError, match="client-auth mode mismatch"):
        controller.heartbeat(1)


def test_trusted_local_mode_rejects_non_loopback_binding(slot_config) -> None:
    controller = slot_config
    controller.inventory.raw["server"]["host"] = "0.0.0.0"
    with pytest.raises(SlotError, match="requires a loopback"):
        _ = controller.inventory.client_auth_mode


def test_three_distinct_slots_can_be_leased(slot_repo) -> None:
    controller, _, _ = slot_repo
    for number in (1, 2, 3):
        controller.acquire(number, client="codex", base_ref="main")
    assert [item["lease"]["state"] for item in controller.status()["slots"]] == [
        "ACQUIRED",
        "ACQUIRED",
        "ACQUIRED",
    ]


def test_dirty_acquire_quarantines_without_deleting_work(slot_repo) -> None:
    controller, _, worktrees = slot_repo
    protected = worktrees[0] / "protected.lean"
    protected.write_text("theorem keep : True := by trivial\n")
    with pytest.raises(SlotError, match="quarantined"):
        controller.acquire(1, client="codex", base_ref="main")
    assert protected.exists()
    assert controller.inventory.lease(1)["state"] == "QUARANTINED"
    protected.unlink()
    controller.release(1)
    assert controller.inventory.lease(1, required=False) is None


def test_build_epoch_and_atomic_cache_prepare(slot_repo) -> None:
    controller, _, worktrees = slot_repo
    epoch = controller.build()
    prepare(controller, 2)
    lease = controller.inventory.lease(2)
    assert lease["state"] == "ACTIVE"
    assert lease["prepared_epoch"] == epoch["epoch_id"]
    assert (
        worktrees[1] / "lean" / ".lake" / "build" / "artifact"
    ).read_text() == "built\n"


def test_epoch_invalidates_when_dependency_fingerprint_changes(slot_repo) -> None:
    controller, repo, _ = slot_repo
    controller.build()
    (repo / "lean" / "lake-manifest.json").write_text('{"changed": true}\n')
    run(repo, "git", "add", "lean/lake-manifest.json")
    run(repo, "git", "commit", "-m", "change manifest")
    controller.acquire(1, client="codex", base_ref="main")
    with pytest.raises(SlotError, match="no successful-build epoch"):
        controller.prepare(1)


def test_ready_requires_clean_committed_work(slot_repo) -> None:
    controller, _, worktrees = slot_repo
    controller.build()
    prepare(controller, 1)
    (worktrees[0] / "draft.lean").write_text("draft\n")
    with pytest.raises(SlotError, match="quarantined"):
        controller.ready(1)
    assert controller.inventory.lease(1)["state"] == "QUARANTINED"


def test_absorb_refuses_a_head_changed_after_ready(slot_repo) -> None:
    controller, _, worktrees = slot_repo
    controller.build()
    prepare(controller, 1)
    commit(worktrees[0], "reviewed.txt", "reviewed\n")
    controller.ready(1)
    commit(worktrees[0], "late.txt", "late\n")
    with pytest.raises(SlotError, match="HEAD changed after ready"):
        controller.absorb(1)
    assert controller.inventory.lease(1)["state"] == "QUARANTINED"


def test_lake_clone_fallback_removes_partial_copy(
    slot_repo, monkeypatch: pytest.MonkeyPatch
) -> None:
    controller, _, worktrees = slot_repo

    def failed_clone(command, **kwargs):
        destination = Path(command[-1])
        destination.mkdir(parents=True)
        (destination / "partial").write_text("partial\n")
        return SimpleNamespace(returncode=1)

    monkeypatch.setattr("scripts.lean_slots.controller.run_heavy", failed_clone)
    controller._replace_lake(3)
    destination = worktrees[2] / "lean" / ".lake"
    assert not (destination / "partial").exists()
    assert (destination / "build" / "artifact").read_text() == "built\n"


def test_two_sibling_workers_absorb_by_rebase_and_fast_forward(slot_repo) -> None:
    controller, repo, worktrees = slot_repo
    base_count = int(run(repo, "git", "rev-list", "--count", "main"))
    controller.build()
    prepare(controller, 1)
    prepare(controller, 2)
    first = commit(worktrees[0], "first.txt", "first\n")
    second_before_rebase = commit(worktrees[1], "second.txt", "second\n")
    controller.ready(1)
    controller.ready(2)
    first_result = controller.absorb(1)
    second_result = controller.absorb(2)
    assert first_result["integrated_head"] == first
    assert second_result["integrated_head"] != second_before_rebase
    assert (repo / "first.txt").read_text() == "first\n"
    assert (repo / "second.txt").read_text() == "second\n"
    assert int(run(repo, "git", "rev-list", "--count", "main")) == base_count + 2
    assert controller.inventory.lease(1, required=False) is None
    assert controller.inventory.lease(2, required=False) is None


def test_stale_reclaim_is_safe_or_quarantines(slot_repo, monkeypatch) -> None:
    controller, _, worktrees = slot_repo
    monkeypatch.setenv("LEAN_SLOT_OWNER_PID", "999999")
    controller.acquire(1, client="codex", base_ref="main")
    controller.reclaim(1)
    assert controller.inventory.lease(1, required=False) is None

    controller.acquire(2, client="codex", base_ref="main")
    protected = worktrees[1] / "uncommitted.txt"
    protected.write_text("keep\n")
    with pytest.raises(SlotError, match="quarantined"):
        controller.reclaim(2)
    assert protected.exists()
    assert controller.inventory.lease(2)["state"] == "QUARANTINED"


def test_session_owned_reclaim_requires_explicit_owner_confirmation(
    slot_repo, monkeypatch
) -> None:
    controller, _, _ = slot_repo
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID")
    monkeypatch.setenv("CODEX_THREAD_ID", "test-thread")
    controller.acquire(1, client="codex", base_ref="main")
    lease = controller.inventory.lease(1)
    assert lease["owner_kind"] == "session"
    assert "test-thread" not in json.dumps(lease)
    with pytest.raises(SlotError, match="confirm-owner-gone"):
        controller.reclaim(1)
    controller.reclaim(1, confirm_owner_gone=True)


def test_released_lease_cannot_dispatch_on_existing_session_in_trusted_local_mode(
    slot_repo,
) -> None:
    controller, _, _ = slot_repo
    controller.build()
    prepare(controller, 1)
    gate = LeaseGate(controller.inventory, 1)
    client, supplied_hash = gate.identify(None, "codex")
    call = json.dumps(
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {"name": "lean_diagnostic_messages"},
        }
    ).encode()
    gate.authorize(client, supplied_hash, call)
    wrong_client, _ = gate.identify(None, "claude")
    with pytest.raises(SlotError, match="another client"):
        gate.authorize(wrong_client, None, call)
    unidentified, _ = gate.identify(None)
    with pytest.raises(SlotError, match="another client"):
        gate.authorize(unidentified, None, call)
    controller.release(1)
    with pytest.raises(SlotError, match="no active lease"):
        gate.authorize(client, supplied_hash, call)


def test_lean_build_is_denied_even_with_active_lease(slot_repo) -> None:
    controller, _, _ = slot_repo
    controller.build()
    prepare(controller, 1)
    gate = LeaseGate(controller.inventory, 1)
    client, supplied_hash = gate.identify(None, "codex")
    build = json.dumps(
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {"name": "lean_build"},
        }
    ).encode()
    with pytest.raises(SlotError, match="disabled"):
        gate.authorize(client, supplied_hash, build)


def test_trusted_local_discovery_needs_no_credential(slot_config) -> None:
    controller = slot_config
    gate = LeaseGate(controller.inventory, 3)
    client, supplied_hash = gate.identify(None)
    listing = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}).encode()
    gate.authorize(client, supplied_hash, listing)


def test_bearer_mode_requires_known_credential(slot_config) -> None:
    controller = slot_config
    controller.inventory.raw["server"]["client_auth"] = "bearer"
    token = controller.inventory.token("codex")
    gate = LeaseGate(controller.inventory, 3)
    assert gate.identify(f"Bearer {token}", "codex")[0] == "codex"
    with pytest.raises(SlotError, match="does not match"):
        gate.identify(f"Bearer {token}", "claude")
    with pytest.raises(SlotError, match="unknown or expired"):
        gate.identify("Bearer wrong")


def test_generated_trusted_local_config_has_no_bearer_dependency_and_drift_is_fail_closed(
    slot_config,
) -> None:
    controller = slot_config
    [path] = controller.render_config(scope="repo")
    assert path.stat().st_mode & 0o077 == 0
    original = path.read_text()
    assert "bearer_token_env_var" not in original
    assert str(controller.repo / ".codex" / "agents") in original
    path.write_text(original + "# local edit\n")
    with pytest.raises(SlotError, match="refusing to overwrite"):
        controller.render_config(scope="repo")


def test_trusted_local_mode_rejects_meaningless_token_rotation(slot_config) -> None:
    controller = slot_config
    with pytest.raises(SlotError, match="only in bearer"):
        controller.render_config(scope="repo", rotate_token=True)


def test_bearer_config_and_token_rotation_are_available_but_fail_closed(
    slot_repo,
) -> None:
    controller, _, _ = slot_repo
    controller.inventory.raw["server"]["client_auth"] = "bearer"
    [path] = controller.render_config(scope="repo")
    assert 'bearer_token_env_var = "LEAN_SLOT_CODEX_TOKEN"' in path.read_text()
    generated_agent = (
        controller.repo / ".codex" / "generated" / "agents" / "worker.toml"
    )
    assert (
        'bearer_token_env_var = "LEAN_SLOT_CODEX_TOKEN"' in generated_agent.read_text()
    )
    controller.acquire(1, client="codex", base_ref="main")
    with pytest.raises(SlotError, match="while slots are leased"):
        controller.render_config(scope="repo", rotate_token=True)


def test_two_scope_render_preflights_before_writing(slot_config) -> None:
    controller = slot_config
    [repo_config] = controller.render_config(scope="repo")
    stale = repo_config.read_text() + "# stale generated copy\n"
    repo_config.write_text(stale)
    workspace_config = controller.inventory.workspace_root / ".codex" / "config.toml"
    workspace_config.parent.mkdir(exist_ok=True)
    workspace_config.write_text("# operator-owned\n")
    with pytest.raises(SlotError, match="refusing to overwrite"):
        controller.render_config(scope="both", force=True)
    assert repo_config.read_text() == stale
    assert workspace_config.read_text() == "# operator-owned\n"


def test_global_backend_limit_counts_other_repository_roles(slot_config) -> None:
    controller = slot_config
    process_root = controller.inventory.state_root / "processes"
    signature = process_start_signature(os.getpid())
    assert signature
    for number in (1, 2, 3):
        atomic_json(
            process_root / f"other-wt{number}-backend.json",
            {
                "schema_version": 1,
                "repo_role": "other",
                "slot": number,
                "kind": "backend",
                "pid": os.getpid(),
                "signature": signature,
            },
        )
    supervisor = Supervisor(controller.inventory)
    assert supervisor.global_backend_count() == 3
    with pytest.raises(SlotError, match="global heavy-backend limit"):
        supervisor.start_backend(1)


def test_one_physical_slot_cannot_have_two_repository_backends(slot_config) -> None:
    controller = slot_config
    signature = process_start_signature(os.getpid())
    assert signature
    atomic_json(
        controller.inventory.state_root / "processes" / "other-wt2-backend.json",
        {
            "schema_version": 1,
            "repo_role": "other",
            "slot": 2,
            "kind": "backend",
            "pid": os.getpid(),
            "signature": signature,
        },
    )
    with pytest.raises(SlotError, match="physical wt2 already has"):
        Supervisor(controller.inventory).start_backend(2)


def test_proxy_runtime_fingerprint_changes_with_client_auth_mode(slot_config) -> None:
    controller = slot_config
    supervisor = Supervisor(controller.inventory)
    trusted_local = supervisor._runtime_fingerprint("proxy", 1)
    controller.inventory.raw["server"]["client_auth"] = "bearer"
    assert supervisor._runtime_fingerprint("proxy", 1) != trusted_local


def test_downstream_lease_pins_clean_paired_dependency(downstream_repo) -> None:
    controller, public_controller, _, _ = downstream_repo
    epoch = controller.build()
    lease = controller.acquire(2, client="codex", base_ref="main")
    public_sha = run(public_controller.repo, "git", "rev-parse", "main")
    assert lease["public_dependency_sha"] == public_sha
    assert epoch["fingerprint"]["public_dependency_sha"] == public_sha
    controller.prepare(2)
    assert controller.inventory.lease(2)["state"] == "ACTIVE"


def test_downstream_acquire_refuses_dirty_or_unpinned_dependency(
    downstream_repo,
) -> None:
    controller, _, _, _ = downstream_repo
    paired = controller.inventory.paired_inventory()
    assert paired is not None
    protected = paired.worktree(1) / "protected.lean"
    protected.write_text("keep\n")
    with pytest.raises(SlotError, match="paired dependency wt1 is dirty"):
        controller.acquire(1, client="codex", base_ref="main")
    assert protected.exists()
    assert controller.inventory.lease(1, required=False) is None


def test_active_downstream_gate_rechecks_dependency_pin(downstream_repo) -> None:
    controller, _, _, _ = downstream_repo
    controller.build()
    prepare(controller, 3)
    gate = LeaseGate(controller.inventory, 3)
    client, supplied_hash = gate.identify(None, "codex")
    call = json.dumps(
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {"name": "lean_goal"},
        }
    ).encode()
    gate.authorize(client, supplied_hash, call)
    paired = controller.inventory.paired_inventory()
    assert paired is not None
    (paired.worktree(3) / "changed.lean").write_text("changed\n")
    with pytest.raises(SlotError, match="paired dependency became dirty"):
        gate.authorize(client, supplied_hash, call)


def test_downstream_lakefile_path_must_match_pair_inventory(downstream_repo) -> None:
    controller, _, repo, _ = downstream_repo
    lakefile = repo / "lean" / "lakefile.toml"
    lakefile.write_text(
        lakefile.read_text().replace("../../primary/lean", "../wrong/lean")
    )
    run(repo, "git", "add", "lean/lakefile.toml")
    run(repo, "git", "commit", "-m", "misdirect dependency")
    with pytest.raises(SlotError, match="Lake dependency path mismatch"):
        controller.acquire(2, client="codex", base_ref="main")


def test_foreign_repository_cannot_reclaim_stale_lease(
    downstream_repo, monkeypatch: pytest.MonkeyPatch
) -> None:
    controller, public_controller, _, _ = downstream_repo
    monkeypatch.setenv("LEAN_SLOT_OWNER_PID", "999999")
    controller.acquire(2, client="codex", base_ref="main")
    with pytest.raises(SlotError, match="repository-role mismatch"):
        public_controller.reclaim(2)
    assert controller.inventory.lease(2)["repo_role"] == "downstream"


def test_trusted_local_session_environment_exports_only_shared_state_root(
    slot_config,
) -> None:
    controller = slot_config
    environment = controller.session_environment(client="codex")
    assert "LEAN_SLOT_CODEX_TOKEN" not in environment
    assert (
        f"export LEAN_SLOT_STATE_DIR={controller.inventory.state_root}" in environment
    )


def test_bearer_session_environment_exports_token(slot_config) -> None:
    controller = slot_config
    controller.inventory.raw["server"]["client_auth"] = "bearer"
    environment = controller.session_environment(client="codex")
    assert "export LEAN_SLOT_CODEX_TOKEN=" in environment
    assert (
        f"export LEAN_SLOT_STATE_DIR={controller.inventory.state_root}" in environment
    )


@pytest.fixture()
def backend_pair(downstream_repo, monkeypatch: pytest.MonkeyPatch):
    controller, public_controller, _, _ = downstream_repo
    target = Supervisor(controller.inventory)
    counterpart = Supervisor(public_controller.inventory)
    running = {"target": False, "counterpart": True}
    events: list[str] = []

    monkeypatch.setattr(
        target,
        "_running",
        lambda kind, number: running["target"] if kind == "backend" else True,
    )
    monkeypatch.setattr(
        counterpart,
        "_running",
        lambda kind, number: running["counterpart"] if kind == "backend" else True,
    )
    monkeypatch.setattr(
        target, "_start_proxy_unlocked", lambda number: events.append("proxy")
    )
    monkeypatch.setattr(target, "_assert_backend_owned_or_stopped", lambda number: None)
    monkeypatch.setattr(
        counterpart, "_assert_backend_owned_or_stopped", lambda number: None
    )
    monkeypatch.setattr(
        target, "assert_healthy", lambda number: events.append("healthy")
    )

    def start_target(number: int) -> None:
        running["target"] = True
        events.append("start-target")

    def stop_target(number: int) -> None:
        running["target"] = False
        events.append("stop-target")

    def start_counterpart(number: int) -> None:
        running["counterpart"] = True
        events.append("start-counterpart")

    def stop_counterpart(number: int) -> None:
        running["counterpart"] = False
        events.append("stop-counterpart")

    monkeypatch.setattr(target, "_start_backend_unlocked", start_target)
    monkeypatch.setattr(target, "_stop_backend_unlocked", stop_target)
    monkeypatch.setattr(counterpart, "_start_backend_unlocked", start_counterpart)
    monkeypatch.setattr(counterpart, "_stop_backend_unlocked", stop_counterpart)
    return target, counterpart, running, events


def test_backend_pair_handoff_is_ordered_and_rolls_back(backend_pair) -> None:
    target, counterpart, running, events = backend_pair
    with target.activating_from(2, counterpart):
        assert not running["target"] and not running["counterpart"]
        events.append("cache-transition")
    assert events == [
        "proxy",
        "stop-counterpart",
        "cache-transition",
        "start-target",
        "healthy",
    ]

    events.clear()
    running.update(target=False, counterpart=True)
    with pytest.raises(RuntimeError, match="copy failed"):
        with target.activating_from(2, counterpart):
            raise RuntimeError("copy failed")
    assert events == ["proxy", "stop-counterpart", "start-counterpart"]
    assert not running["target"] and running["counterpart"]


@pytest.mark.parametrize(
    "policy, was_running, expected_events",
    [
        ("default", False, ["stop-target", "start-counterpart"]),
        ("leased", False, ["stop-target"]),
        ("default", True, []),
        ("leased", True, ["stop-counterpart"]),
    ],
)
def test_handback_uses_counterpart_idle_policy_before_lease_removal(
    downstream_repo, backend_pair, policy, was_running, expected_events
) -> None:
    controller, _, _, _ = downstream_repo
    target, counterpart, running, events = backend_pair
    controller.acquire(2, client="codex", base_ref="main")
    counterpart.inventory.raw["server"]["backend_policy"] = policy
    # The outgoing lease masks even a default backend until handback succeeds.
    assert not counterpart.inventory.backend_expected(2)
    running.update(target=not was_running, counterpart=was_running)
    target.restore_counterpart(2, counterpart)
    assert events == expected_events
    assert running == {"target": False, "counterpart": policy == "default"}
    assert target.inventory.lease(2)["repo_role"] == target.inventory.repo_role


@pytest.mark.parametrize("side", ["target", "counterpart"])
@pytest.mark.parametrize("condition", ["stale", "foreign"])
def test_handback_checks_both_owners_first(
    downstream_repo, backend_pair, side, condition, monkeypatch
) -> None:
    controller, _, _, _ = downstream_repo
    target, counterpart, running, events = backend_pair
    controller.acquire(2, client="codex", base_ref="main")
    lease = target.inventory.lease(2)
    running.update(target=True, counterpart=False)
    counterpart.inventory.raw["server"]["backend_policy"] = "leased"
    endpoint = target if side == "target" else counterpart
    if condition == "stale":
        monkeypatch.setattr(endpoint, "process_state", lambda *_: "stale")
    else:
        def unknown(number):
            raise SlotError("foreign owner")
        monkeypatch.setattr(endpoint, "_assert_backend_owned_or_stopped", unknown)
    with pytest.raises(SlotError, match=condition):
        target.restore_counterpart(2, counterpart)
    assert not events
    assert running == {"target": True, "counterpart": False}
    assert target.inventory.lease(2) == lease


def test_handback_rolls_back_on_counterpart_start_failure(backend_pair, monkeypatch) -> None:
    target, counterpart, running, events = backend_pair
    running.update(target=True, counterpart=False)

    def fail_start(number: int) -> None:
        assert not running["target"]
        raise SlotError("start failed")

    monkeypatch.setattr(counterpart, "_start_backend_unlocked", fail_start)
    with pytest.raises(SlotError, match="start failed"):
        target.restore_counterpart(2, counterpart)
    assert events == ["stop-target", "start-target"]
    assert running == {"target": True, "counterpart": False}


def test_handback_rejects_unknown_policy_before_stopping_target(backend_pair) -> None:
    target, counterpart, running, events = backend_pair
    running.update(target=True, counterpart=False)
    counterpart.inventory.raw["server"]["backend_policy"] = "unknown"
    with pytest.raises(SlotError, match="unsupported backend policy"):
        target.restore_counterpart(2, counterpart)
    assert not events


def test_doctor_json_shape_is_stable(slot_repo) -> None:
    controller, _, _ = slot_repo
    first = controller.doctor()
    second = controller.doctor()
    assert first == second
    assert first["schema_version"] == 1
    assert {item["name"] for item in first["checks"]} >= {
        "wt1.identity",
        "wt1.clean",
        "wt1.integrated",
        "build_epoch",
        "config.repo",
        "config.claude",
        "heavy_backend_limit",
    }


def test_doctor_fails_closed_for_quarantine_and_unabsorbed_commits(slot_repo) -> None:
    controller, _, worktrees = slot_repo
    protected = worktrees[0] / "protected.lean"
    protected.write_text("keep\n")
    with pytest.raises(SlotError, match="quarantined"):
        controller.acquire(1, client="codex", base_ref="main")
    first = {item["name"]: item for item in controller.doctor()["checks"]}
    assert not first["wt1.lease"]["ok"]
    assert "QUARANTINED" in first["wt1.lease"]["detail"]

    commit(worktrees[1], "unabsorbed.txt", "keep\n")
    second = {item["name"]: item for item in controller.doctor()["checks"]}
    assert not second["wt2.integrated"]["ok"]
    assert "1 unabsorbed commit" in second["wt2.integrated"]["detail"]


# --- ADR-008 Phase 4: Claude MCP configuration (spec P4-1..P4-3) ---------------------


#: The shape the production artifact actually has: the per-slot stdio servers this block
#: replaces, interleaved with servers owned by other projects that must survive untouched.
def _workspace_mcp(tmp_path: Path) -> Path:
    path = tmp_path / ".mcp.json"
    path.write_text(
        json.dumps(
            {
                "mcpServers": {
                    "lean-lsp": {"command": "uvx", "args": ["--lean-project-path", "/x/lean"]},
                    "lean-lsp-other": {"command": "uvx", "args": ["--lean-project-path", "/y"]},
                    "lean-lsp-wt1": {"command": "uvx", "args": ["--repl"]},
                    "lean-lsp-wt2": {"command": "uvx", "args": ["--repl"]},
                    "lean-lsp-wt3": {"command": "uvx", "args": ["--repl"]},
                    "other-client": {"command": "other"},
                }
            },
            indent=2,
        )
        + "\n"
    )
    return path


def test_claude_render_swaps_stdio_slots_for_lease_gated_http(slot_config, tmp_path) -> None:
    controller = slot_config
    target = _workspace_mcp(tmp_path)
    controller.render_claude_config()
    servers = json.loads(target.read_text())["mcpServers"]
    assert not [key for key in servers if key.startswith("lean-lsp-wt")]
    for number in (1, 2, 3):
        entry = servers[f"test_wt{number}"]
        assert entry["type"] == "http"
        # The query parameter is what `proxy.py` matches against the lease's own client
        # field; without it trusted-local dispatch fails closed.
        assert entry["url"] == f"http://127.0.0.1:{29000 + number}/mcp?client=claude"


def test_claude_render_leaves_other_projects_servers_and_their_order_alone(
    slot_config, tmp_path
) -> None:
    controller = slot_config
    target = _workspace_mcp(tmp_path)
    before = json.loads(target.read_text())["mcpServers"]
    unrelated = {k: v for k, v in before.items() if not k.startswith("lean-lsp-wt")}
    controller.render_claude_config()
    after = json.loads(target.read_text())["mcpServers"]
    assert {k: v for k, v in after.items() if k in unrelated} == unrelated
    assert [k for k in after if k in unrelated] == list(unrelated)


def test_claude_render_ports_come_from_the_inventory_not_a_second_list(
    slot_config, tmp_path
) -> None:
    repo = slot_config.repo
    target = _workspace_mcp(tmp_path)
    path = repo / "config" / "lean-slots.public.json"
    inventory = json.loads(path.read_text())
    inventory["slots"]["2"]["proxy_port"] = 29777
    path.write_text(json.dumps(inventory))
    moved = Controller(Inventory.load(path))
    moved.render_claude_config()
    servers = json.loads(target.read_text())["mcpServers"]
    assert servers["test_wt2"]["url"].startswith("http://127.0.0.1:29777/")


def test_a_drifted_port_in_the_live_file_is_reported_not_overwritten(
    slot_repo, tmp_path
) -> None:
    controller, _, _ = slot_repo
    target = _workspace_mcp(tmp_path)
    controller.render_claude_config()
    document = json.loads(target.read_text())
    document["mcpServers"]["test_wt2"]["url"] = "http://127.0.0.1:29999/mcp?client=claude"
    target.write_text(json.dumps(document, indent=2))
    check = {item["name"]: item for item in controller.doctor()["checks"]}["config.claude"]
    assert not check["ok"]
    assert check["detail"].startswith("drifted")
    assert "test_wt2" in check["detail"]
    # Reporting, never writing: doctor left the operator's file exactly as it found it.
    assert json.loads(target.read_text()) == document


def test_a_missing_slot_entry_is_partial_not_current(slot_repo, tmp_path) -> None:
    controller, _, _ = slot_repo
    target = _workspace_mcp(tmp_path)
    controller.render_claude_config()
    document = json.loads(target.read_text())
    del document["mcpServers"]["test_wt3"]
    target.write_text(json.dumps(document, indent=2))
    check = {item["name"]: item for item in controller.doctor()["checks"]}["config.claude"]
    assert not check["ok"]
    assert check["detail"].startswith("partial")
    assert "test_wt3" in check["detail"]


def test_a_legacy_stdio_slot_left_beside_the_http_block_is_drift(slot_repo, tmp_path) -> None:
    """Coexistence is the process multiplication this change exists to remove."""
    controller, _, _ = slot_repo
    target = _workspace_mcp(tmp_path)
    controller.render_claude_config()
    document = json.loads(target.read_text())
    document["mcpServers"]["lean-lsp-wt1"] = {"command": "uvx", "args": ["--repl"]}
    target.write_text(json.dumps(document, indent=2))
    check = {item["name"]: item for item in controller.doctor()["checks"]}["config.claude"]
    assert not check["ok"]
    assert "lean-lsp-wt1" in check["detail"]


def test_pre_activation_and_rolled_back_states_are_healthy_not_broken(
    slot_repo, tmp_path
) -> None:
    controller, _, _ = slot_repo
    target = _workspace_mcp(tmp_path)
    pre = json.loads(target.read_text())
    before = {item["name"]: item for item in controller.doctor()["checks"]}["config.claude"]
    assert before["ok"] and before["detail"].startswith("not activated")

    controller.render_claude_config()
    controller.render_claude_config(rollback=True)
    assert json.loads(target.read_text())["mcpServers"] == pre["mcpServers"]
    after = {item["name"]: item for item in controller.doctor()["checks"]}["config.claude"]
    assert after["ok"] and after["detail"].startswith("not activated")


def test_a_second_render_cannot_destroy_the_pre_activation_snapshot(
    slot_config, tmp_path
) -> None:
    """Otherwise the snapshot records an already-activated block and rollback is a no-op."""
    controller = slot_config
    target = _workspace_mcp(tmp_path)
    pre = json.loads(target.read_text())["mcpServers"]
    controller.render_claude_config()
    controller.render_claude_config()
    from scripts.lean_slots import claude_config

    snapshot = json.loads(claude_config.rollback_path(controller.inventory).read_text())
    assert snapshot == pre


def test_render_refuses_an_absolute_claude_config_path(slot_config, tmp_path) -> None:
    repo = slot_config.repo
    path = repo / "config" / "lean-slots.public.json"
    inventory = json.loads(path.read_text())
    inventory["config"] = {"claude_mcp": str(tmp_path / ".mcp.json")}
    path.write_text(json.dumps(inventory))
    with pytest.raises(SlotError, match="workspace-relative"):
        Controller(Inventory.load(path)).render_claude_config()


def test_a_session_owned_lease_survives_separate_cli_invocations(
    slot_repo, monkeypatch
) -> None:
    """A lease outlives the shell that acquired it, or every second command fails closed."""
    controller, repo, _ = slot_repo
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID", raising=False)
    monkeypatch.setenv("CLAUDE_CODE_SESSION_ID", "session-abc")
    lease = controller.acquire(1, client="claude", base_ref="main")
    assert lease["owner_kind"] == "session"
    # A distinct invocation: same session, different parent process.
    reloaded = Controller(Inventory.load(repo / "config" / "lean-slots.public.json"))
    assert reloaded.heartbeat(1)["slot"] == 1


def test_a_different_session_cannot_drive_another_sessions_lease(
    slot_repo, monkeypatch
) -> None:
    controller, repo, _ = slot_repo
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID", raising=False)
    monkeypatch.setenv("CLAUDE_CODE_SESSION_ID", "session-abc")
    controller.acquire(1, client="claude", base_ref="main")
    monkeypatch.setenv("CLAUDE_CODE_SESSION_ID", "session-xyz")
    other = Controller(Inventory.load(repo / "config" / "lean-slots.public.json"))
    with pytest.raises(SlotError, match="owner"):
        other.heartbeat(1)


def test_the_neutral_owner_variable_outranks_the_client_specific_ones(
    slot_repo, monkeypatch
) -> None:
    controller, _, _ = slot_repo
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID", raising=False)
    monkeypatch.setenv("CODEX_THREAD_ID", "codex-thread")
    monkeypatch.setenv("CLAUDE_CODE_SESSION_ID", "claude-session")
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "explicit-owner")
    import hashlib

    lease = controller.acquire(1, client="claude", base_ref="main")
    assert (
        lease["owner_session_hash"]
        == hashlib.sha256(b"explicit-owner").hexdigest()
    )


def test_activate_rollback_reactivate_preserves_the_original_snapshot(
    slot_config, tmp_path
) -> None:
    """The rollback path is ADR-008 item 7 — retaining legacy stdio as recoverable state.

    render->render is guarded elsewhere; this is the sequence that actually breaks write-once,
    because after a rollback the file legitimately holds the legacy block again and a naive
    snapshot-on-render would rewrite it, silently making the NEXT rollback restore an
    already-activated block instead.
    """
    controller = slot_config
    target = _workspace_mcp(tmp_path)
    pre = json.loads(target.read_text())["mcpServers"]

    controller.render_claude_config()
    controller.render_claude_config(rollback=True)
    assert json.loads(target.read_text())["mcpServers"] == pre
    controller.render_claude_config()

    servers = json.loads(target.read_text())["mcpServers"]
    assert "test_wt1" in servers and "lean-lsp-wt1" not in servers

    from scripts.lean_slots import claude_config

    snapshot = json.loads(claude_config.rollback_path(controller.inventory).read_text())
    assert snapshot == pre, (
        "the snapshot no longer holds the pre-activation block, so a further rollback "
        "would restore an activated config and the legacy path would be unrecoverable")


# --- ADR-008 Phase 4: declared host kernel limits (portable across machines) -----------


def _with_limits(repo: Path, entries: list) -> Controller:
    path = repo / "config" / "lean-slots.public.json"
    inventory = json.loads(path.read_text())
    inventory["host_limits"] = entries
    path.write_text(json.dumps(inventory))
    return Controller(Inventory.load(path))


def test_a_knob_below_its_declared_minimum_fails_with_a_runnable_remedy(
    slot_config, monkeypatch
) -> None:
    from scripts.lean_slots import host_limits

    repo = slot_config.repo
    monkeypatch.delenv(host_limits.SKIP_ENV, raising=False)
    monkeypatch.setattr(platform := __import__("platform"), "system", lambda: "TestOS")
    monkeypatch.setattr(host_limits, "read_sysctl", lambda name: 1000)
    moved = _with_limits(repo, [{"platform": "TestOS", "sysctl": "test.knob",
                                 "minimum": 5000, "remedy": "sudo sysctl -w test.knob=5000"}])
    name, ok, detail = host_limits.evaluate(moved.inventory)[0]
    assert name == "host_limit.test.knob" and not ok
    assert "1000" in detail and "5000" in detail
    assert "sudo sysctl -w test.knob=5000" in detail
    assert "lost on reboot" in detail


def test_a_remedy_that_drifted_from_the_minimum_is_replaced_not_printed(
    slot_config, monkeypatch
) -> None:
    """A remedy naming a stale value would send the operator to run a command that
    leaves the check red — the exact defect the live output exposed."""
    from scripts.lean_slots import host_limits

    repo = slot_config.repo
    monkeypatch.delenv(host_limits.SKIP_ENV, raising=False)
    monkeypatch.setattr(__import__("platform"), "system", lambda: "TestOS")
    monkeypatch.setattr(host_limits, "read_sysctl", lambda name: 1000)
    moved = _with_limits(repo, [{"platform": "TestOS", "sysctl": "test.knob",
                                 "minimum": 9999,
                                 "remedy": "sudo sysctl -w test.knob=5000"}])
    _, ok, detail = host_limits.evaluate(moved.inventory)[0]
    assert not ok
    assert "test.knob=9999" in detail
    assert "test.knob=5000" not in detail


def test_a_platform_with_no_declared_limit_passes(slot_config, monkeypatch) -> None:
    """A public repo must not fail a clone on a machine whose kernel has no such knob."""
    from scripts.lean_slots import host_limits

    repo = slot_config.repo
    monkeypatch.delenv(host_limits.SKIP_ENV, raising=False)
    monkeypatch.setattr(__import__("platform"), "system", lambda: "Linux")
    moved = _with_limits(repo, [{"platform": "Darwin", "sysctl": "kern.maxvnodes",
                                 "minimum": 786432}])
    name, ok, detail = host_limits.evaluate(moved.inventory)[0]
    assert name == "host_limits" and ok
    assert "Linux" in detail


def test_a_knob_this_kernel_does_not_expose_passes(slot_config, monkeypatch) -> None:
    """Absent is not misconfigured."""
    from scripts.lean_slots import host_limits

    repo = slot_config.repo
    monkeypatch.delenv(host_limits.SKIP_ENV, raising=False)
    monkeypatch.setattr(__import__("platform"), "system", lambda: "TestOS")
    monkeypatch.setattr(host_limits, "read_sysctl", lambda name: None)
    moved = _with_limits(repo, [{"platform": "TestOS", "sysctl": "test.knob",
                                 "minimum": 5000}])
    _, ok, detail = host_limits.evaluate(moved.inventory)[0]
    assert ok and "not exposed" in detail


def test_the_skip_variable_opts_a_machine_out_without_a_repo_diff(
    slot_config, monkeypatch
) -> None:
    from scripts.lean_slots import host_limits

    repo = slot_config.repo
    monkeypatch.setenv(host_limits.SKIP_ENV, "1")
    monkeypatch.setattr(__import__("platform"), "system", lambda: "TestOS")
    monkeypatch.setattr(host_limits, "read_sysctl", lambda name: 1)
    moved = _with_limits(repo, [{"platform": "TestOS", "sysctl": "test.knob",
                                 "minimum": 5000}])
    name, ok, detail = host_limits.evaluate(moved.inventory)[0]
    assert name == "host_limits" and ok and host_limits.SKIP_ENV in detail


def test_doctor_surfaces_the_host_limit_check(slot_repo) -> None:
    controller, _, _ = slot_repo
    names = {c["name"] for c in controller.doctor()["checks"]}
    assert any(n == "host_limits" or n.startswith("host_limit.") for n in names)


def test_the_shipped_public_inventory_declares_a_darwin_vnode_floor() -> None:
    """The committed default must actually carry the limit this ADR added."""
    from scripts.lean_slots import host_limits

    inventory = Inventory.load()
    entries = [e for e in (inventory.raw.get("host_limits") or [])
               if e.get("platform") == "Darwin"]
    assert entries, "public inventory lost its Darwin host limit"
    entry = entries[0]
    assert entry["sysctl"] == "kern.maxvnodes"
    assert int(entry["minimum"]) >= 786432
    assert str(entry["minimum"]) in entry.get("remedy", "")


# --- ADR-008 Phase 4: leased backends are reclaimed on every lease-exit path ------------


def _leased(repo: Path) -> Controller:
    path = repo / "config" / "lean-slots.public.json"
    inventory = json.loads(path.read_text())
    inventory["server"]["backend_policy"] = "leased"
    path.write_text(json.dumps(inventory))
    # `build()` refuses a dirty primary checkout, so the policy switch must be committed
    # like any other inventory change.
    run(repo, "git", "add", "config/lean-slots.public.json")
    run(repo, "git", "commit", "-m", "switch to leased backends")
    return Controller(Inventory.load(path))


def test_a_leased_slot_expects_no_backend_once_released(slot_repo) -> None:
    controller, repo, _ = slot_repo
    leased = _leased(repo)
    leased.build()
    assert not leased.inventory.backend_expected(1)
    prepare(leased, 1, client="claude")
    assert leased.inventory.backend_expected(1)
    leased.release(1)
    assert not leased.inventory.backend_expected(1)


def test_release_reconciles_the_backend_after_the_lease_is_gone(
    slot_repo, monkeypatch
) -> None:
    """Ordering is the whole point: `backend_expected` reads the lease, so a reconcile
    that ran before the unlink would still see the slot leased and keep ~4.4 GB warm."""
    controller, repo, _ = slot_repo
    leased = _leased(repo)
    leased.build()
    prepare(leased, 1, client="claude")
    seen: list[tuple[str, bool]] = []
    monkeypatch.delenv("LEAN_SLOT_SKIP_SUPERVISOR", raising=False)

    class FakeSupervisor:
        def __init__(self, inventory):
            self.inventory = inventory

        def stop_backend(self, number):
            seen.append(("stop", leased.inventory.lease_path(number).exists()))

    import scripts.lean_slots.supervisor as sup

    monkeypatch.setattr(sup, "Supervisor", FakeSupervisor)
    leased.release(1)
    assert seen == [("stop", False)], (
        "the backend must be stopped exactly once, AFTER the lease file is removed")


def test_a_default_policy_slot_keeps_its_backend_on_release(slot_repo, monkeypatch) -> None:
    """`default` must remain a no-op — this change reclaims memory, it does not
    quietly change the other policy's behaviour."""
    controller, repo, _ = slot_repo
    controller.build()
    prepare(controller, 1, client="claude")
    calls: list[int] = []
    monkeypatch.delenv("LEAN_SLOT_SKIP_SUPERVISOR", raising=False)

    class FakeSupervisor:
        def __init__(self, inventory):
            pass

        def stop_backend(self, number):
            calls.append(number)

    import scripts.lean_slots.supervisor as sup

    monkeypatch.setattr(sup, "Supervisor", FakeSupervisor)
    controller.release(1)
    assert calls == []


def test_a_supervisor_failure_never_fails_an_already_successful_release(
    slot_repo, monkeypatch, capsys
) -> None:
    controller, repo, _ = slot_repo
    leased = _leased(repo)
    leased.build()
    prepare(leased, 1, client="claude")
    monkeypatch.delenv("LEAN_SLOT_SKIP_SUPERVISOR", raising=False)

    class ExplodingSupervisor:
        def __init__(self, inventory):
            pass

        def stop_backend(self, number):
            raise SlotError("supervisor is wedged")

    import scripts.lean_slots.supervisor as sup

    monkeypatch.setattr(sup, "Supervisor", ExplodingSupervisor)
    leased.release(1)  # must not raise
    assert not leased.inventory.lease_path(1).exists()
    assert "could not be stopped" in capsys.readouterr().err


def test_the_shipped_public_inventory_reclaims_idle_backends() -> None:
    inventory = Inventory.load()
    assert inventory.raw["server"].get("backend_policy") == "leased"


# --- ADR-008: a backendless slot must still complete the MCP handshake ------------------


def test_initialize_is_answered_when_the_slot_has_no_backend() -> None:
    """Connect-time handshake must not fail for a DISPATCH-time resource.

    Regression: `leased` backends made every unleased endpoint answer 503 to `initialize`.
    codex-cli 0.145.0 (rmcp) treats that as a fatal transport error and the whole session
    dies with no answer, `required = false` notwithstanding.
    """
    from scripts.lean_slots.proxy import offline_handshake

    reply = offline_handshake([{
        "jsonrpc": "2.0", "id": 7, "method": "initialize",
        "params": {"protocolVersion": "2025-06-18"}}])
    assert reply is not None
    assert reply["id"] == 7
    assert reply["result"]["protocolVersion"] == "2025-06-18"
    assert "matching ACTIVE lease and endpoint" in reply["result"]["instructions"]
    assert "idle" not in reply["result"]["serverInfo"]["name"]
    assert "holds no active lease" not in reply["result"]["instructions"]


def test_a_backendless_slot_advertises_no_tools() -> None:
    """An empty tool list is what keeps the offline handshake from weakening the gate."""
    from scripts.lean_slots.proxy import offline_handshake

    reply = offline_handshake([{"jsonrpc": "2.0", "id": 1, "method": "tools/list"}])
    assert reply["result"]["tools"] == []


def test_the_offline_reply_never_covers_tool_dispatch() -> None:
    """`tools/call` must fall through to the 503/lease-gate path, never be answered here."""
    from scripts.lean_slots.proxy import offline_handshake

    for method in ("tools/call", "resources/read", "prompts/get"):
        assert offline_handshake([{"jsonrpc": "2.0", "id": 1, "method": method}]) is None


def test_notifications_are_recognised_so_they_take_202_not_503() -> None:
    from scripts.lean_slots.proxy import is_notification_only

    assert is_notification_only([{"jsonrpc": "2.0", "method": "notifications/initialized"}])
    assert not is_notification_only([{"jsonrpc": "2.0", "id": 1, "method": "initialize"}])
    assert not is_notification_only([])


def test_a_lease_is_disk_state_so_it_survives_an_endpoint_restart(slot_repo) -> None:
    """Gate test 3: the proxy holds no lease state, so a restart preserves rather than
    reacquires. Pinned because moving lease state into the proxy would silently turn a
    transparent reconnect into a lost lease."""
    controller, _, _ = slot_repo
    controller.build()
    prepare(controller, 1, client="claude")
    before = controller.inventory.lease(1)
    # A restart replaces processes; it must not touch the lease record at all.
    reloaded = Controller(Inventory.load(controller.inventory.source))
    after = reloaded.inventory.lease(1)
    assert after == before, "restarting the endpoints must not alter the lease"
    assert after["state"] == "ACTIVE"
    # Owner identity is what makes it a *preserved* lease rather than a reacquired one.
    owner_key = (
        "owner_session_hash" if after.get("owner_kind") == "session" else "owner_pid"
    )
    assert after[owner_key] == before[owner_key]


def test_the_backend_command_pins_the_slot_worktree_as_project_root(slot_repo) -> None:
    """`--lean-project-path` must name THIS slot's lean dir, never the primary checkout.

    A same-content comparison cannot catch a wrong root: `prepare` resets the slot to the
    base, so slot and primary hold identical files and both resolve every read.
    """
    controller, repo, worktrees = slot_repo
    command = Supervisor(controller.inventory).backend_command(1)
    assert "--lean-project-path" in command
    root = Path(command[command.index("--lean-project-path") + 1]).resolve()
    assert root == (worktrees[0] / "lean").resolve()
    assert root != (repo / "lean").resolve()


def test_quarantining_does_not_reset_the_clock_reclaim_reads(slot_repo) -> None:
    """A failed reclaim must not make the next reclaim fail too.

    `heartbeat_at` means "the owner is alive" and `reclaim` gates on it. When the
    CONTROLLER writes a quarantine, refreshing it would reset the staleness clock, so a
    genuinely stale lease could never be reclaimed by retry — each attempt resets what the
    next one reads. Observed on a three-week-old lease: one failed reclaim rewrote
    `heartbeat_at` to now, and the retry was refused for staleness instead of the real cause.
    """
    controller, _, _ = slot_repo
    lease = controller.acquire(1, client="claude", base_ref="main")
    _ = lease["heartbeat_at"]
    lease["heartbeat_at"] = "2026-07-23T19:32:03Z"          # a genuinely stale owner
    controller.inventory.save_lease(1, lease, touch_heartbeat=False)

    stale = controller.inventory.lease(1)
    assert stale["heartbeat_at"] == "2026-07-23T19:32:03Z"

    controller._quarantine(1, stale, "simulated audit failure")
    after = controller.inventory.lease(1)
    assert after["state"] == "QUARANTINED"
    assert after["heartbeat_at"] == "2026-07-23T19:32:03Z", (
        "quarantining refreshed the heartbeat, so retrying reclaim can never succeed")
    # The quarantine still records ITS own time — suppressing the heartbeat must not
    # suppress the audit trail. The audit stamp advances while the liveness stamp does not.
    assert after["quarantined_at"] > after["heartbeat_at"]


def test_an_owner_heartbeat_still_refreshes(slot_repo) -> None:
    """The fix must not disable the real heartbeat — that would let live leases expire."""
    controller, _, _ = slot_repo
    lease = controller.acquire(1, client="claude", base_ref="main")
    lease["heartbeat_at"] = "2026-07-23T19:32:03Z"
    controller.inventory.save_lease(1, lease, touch_heartbeat=False)
    refreshed = controller.heartbeat(1)
    assert refreshed["heartbeat_at"] != "2026-07-23T19:32:03Z"


# --- Absorption is containment in the INTEGRATION ref, not in a recorded SHA ------------


def test_a_slot_whose_base_branch_was_deleted_is_still_freeable(
    slot_repo, monkeypatch
) -> None:
    """The wt2 trap, 2026-08-14: lease a feature branch, merge it, delete it.

    Every controller verb was closed and the only exit was deleting runtime state by hand —
    which S-C tells operators not to do. Ordinary hygiene must not create an unrecoverable
    state.
    """
    controller, repo, worktrees = slot_repo
    run(repo, "git", "branch", "feature/tmp-base", "main")
    controller.build()
    lease = controller.acquire(1, client="claude", base_ref="feature/tmp-base")
    assert lease["base_ref"] == "feature/tmp-base"
    # The slot's work lands on main the way `absorb` would, then the branch is deleted.
    run(repo, "git", "branch", "-D", "feature/tmp-base")

    worktree = worktrees[0]
    absorbed, why = controller._is_absorbed(worktree, controller.inventory.lease(1))
    assert absorbed, f"a slot contained in main must be freeable; got: {why}"
    assert "integration ref" in why
    controller.release(1)
    assert controller.inventory.lease(1, required=False) is None


def test_real_unabsorbed_work_still_blocks(slot_repo) -> None:
    """The audit must stay fail-closed — this is what stops work being lost."""
    controller, repo, worktrees = slot_repo
    controller.build()
    prepare(controller, 1, client="claude")
    commit(worktrees[0], "unmerged.txt", "work nobody has merged\n")
    absorbed, why = controller._is_absorbed(
        worktrees[0], controller.inventory.lease(1)
    )
    assert not absorbed
    assert "merge or rescue" in why
    with pytest.raises(SlotError, match="quarantined"):
        controller.release(1)


def test_an_unresolvable_ref_is_not_evidence_of_absorption(slot_repo) -> None:
    """Fail-closed: if NOTHING resolves, the answer is 'not safe', never 'sure, go ahead'."""
    controller, repo, worktrees = slot_repo
    controller.build()
    prepare(controller, 1, client="claude")
    commit(worktrees[0], "unmerged.txt", "work nobody has merged\n")
    lease = controller.inventory.lease(1)
    lease["base_ref"] = "refs/heads/does-not-exist"
    absorbed, _ = controller._is_absorbed(worktrees[0], lease)
    assert not absorbed


def test_the_integration_ref_is_configurable(slot_repo) -> None:
    controller, repo, _ = slot_repo
    path = repo / "config" / "lean-slots.public.json"
    inventory = json.loads(path.read_text())
    inventory["integration_ref"] = "trunk"
    path.write_text(json.dumps(inventory))
    run(repo, "git", "branch", "trunk", "main")
    moved = Controller(Inventory.load(path))
    assert moved.inventory.raw["integration_ref"] == "trunk"
    _, why = moved._is_absorbed(
        moved.inventory.worktree(1),
        {"base_ref": "does-not-exist"},
    )
    assert "trunk" in why


def test_a_stale_proxy_is_reported_differently_from_a_dead_one(slot_repo, monkeypatch) -> None:
    """Minor #2: `proxy=False` sent an operator hunting a dead process that was serving.

    The remedies differ — restart the supervisor vs investigate a crash — so conflating
    them is a wrong diagnosis, not just terse output.
    """
    from scripts.lean_slots import supervisor as sup

    controller, _, _ = slot_repo
    monkeypatch.setattr(sup.Supervisor, "process_state",
                        lambda self, kind, number: "stale" if kind == "proxy" else "down")
    monkeypatch.setattr(sup.Supervisor, "_running", lambda self, kind, number: False)
    monkeypatch.setattr(sup.Supervisor, "global_backend_count", lambda self: 0)
    detail = {c["name"]: c for c in controller.doctor()["checks"]}["wt1.endpoint"]["detail"]
    assert "stale" in detail and "supervisor stop" in detail
    assert "serving, not dead" in detail


def test_reclaim_routes_an_owner_to_release(slot_repo) -> None:
    """Minor #3: reclaim reads like THE recovery verb; it is the one for a dead owner."""
    controller, repo, _ = slot_repo
    path = repo / "config" / "lean-slots.public.json"
    inventory = json.loads(path.read_text())
    inventory["lease_timeout_seconds"] = 900          # the shipped value, not the fixture's 0
    path.write_text(json.dumps(inventory))
    moved = Controller(Inventory.load(path))
    moved.acquire(1, client="claude", base_ref="main")
    with pytest.raises(SlotError, match=r"release --slot 1"):
        moved.reclaim(1, confirm_owner_gone=True)


# --- The advertised tool list survives an idle backend (session-start registration) -----


def _write_cache(controller, tools, key=None):
    from scripts.lean_slots.state import tool_cache_path, tool_list_key
    atomic_json(
        tool_cache_path(controller.inventory.state_root),
        {
            "key": key or tool_list_key(controller.inventory.raw["server"]),
            "tools": tools,
            "harvested_at": "2026-08-14T00:00:00Z",
        },
    )


def test_an_idle_slot_advertises_the_cached_tools(slot_config) -> None:
    """MCP tools register at SESSION START. A slot whose backend is idle then would
    otherwise contribute zero tools to that session forever, no matter what is leased
    afterwards — which makes a leased-backend deployment undispatchable."""
    from scripts.lean_slots.proxy import cached_tool_list, offline_handshake

    controller = slot_config
    _write_cache(controller, [{"name": "lean_goal"}, {"name": "lean_verify"}])
    tools = cached_tool_list(controller.inventory)
    assert [t["name"] for t in tools] == ["lean_goal", "lean_verify"]
    reply = offline_handshake([{"jsonrpc": "2.0", "id": 1, "method": "tools/list"}], tools)
    assert len(reply["result"]["tools"]) == 2


def test_a_cache_from_a_different_server_build_is_ignored(slot_config) -> None:
    """Bump the pinned server or edit disabled_tools and the cache must not be trusted."""
    from scripts.lean_slots.proxy import cached_tool_list

    controller = slot_config
    _write_cache(controller, [{"name": "lean_goal"}], key="a-different-build")
    assert cached_tool_list(controller.inventory) == []


def test_editing_disabled_tools_invalidates_the_cache(slot_config) -> None:
    from scripts.lean_slots.proxy import cached_tool_list

    controller = slot_config
    repo = controller.repo
    _write_cache(controller, [{"name": "lean_goal"}])
    assert cached_tool_list(controller.inventory) != []
    path = repo / "config" / "lean-slots.public.json"
    inventory = json.loads(path.read_text())
    inventory["server"]["disabled_tools"] = ["lean_build", "lean_run_code"]
    path.write_text(json.dumps(inventory))
    assert cached_tool_list(Inventory.load(path)) == []


def test_the_cache_key_ignores_which_slot_is_serving(slot_config) -> None:
    """One list serves all three slots: the project path changes which PROJECT a backend
    serves, never which TOOLS exist. Keying on the per-slot fingerprint would defeat it."""
    from scripts.lean_slots.state import tool_list_key

    controller = slot_config
    server = dict(controller.inventory.raw["server"])
    first = tool_list_key(server)
    assert first == tool_list_key(dict(server))
    server["command"] = ["different-binary"]
    assert tool_list_key(server) != first


def test_a_missing_cache_yields_no_tools_rather_than_an_error(slot_config) -> None:
    from scripts.lean_slots.proxy import cached_tool_list

    controller = slot_config
    assert cached_tool_list(controller.inventory) == []


# ── ADR-008 S-Q — the proxy owns the client-facing MCP session ────────────────
#
# ⚠️ THESE DRIVE THE REAL HTTP HANDLER, NOT `offline_handshake`.
# The pre-existing handshake tests call `offline_handshake` as a pure function and
# all passed while the defect was live, because the defect was never in that
# function — it was in the handler that calls it, which sent the reply with no
# `Mcp-Session-Id` header. Testing the seam is the whole point (CHECK_AUTHORING
# _GUIDE §2.5): a unit test one layer in from the defect cannot see it.


def _serve_proxy(inventory, number: int):
    """Run one real proxy handler on an ephemeral port; yields (host, port, close)."""
    import threading
    from http.server import ThreadingHTTPServer
    from scripts.lean_slots.proxy import make_handler

    server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(inventory, number))
    thread = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.05})
    thread.daemon = True
    thread.start()

    def close() -> None:
        server.shutdown()
        server.server_close()

    return server.server_address[0], server.server_address[1], close


def _post(host: str, port: int, payload: dict, session: str | None = None):
    import http.client

    body = json.dumps(payload).encode()
    headers = {
        "Content-Type": "application/json",
        "Accept": "application/json, text/event-stream",
        "Content-Length": str(len(body)),
    }
    if session:
        headers["Mcp-Session-Id"] = session
    connection = http.client.HTTPConnection(host, port, timeout=10)
    try:
        connection.request("POST", "/mcp?client=claude", body=body, headers=headers)
        response = connection.getresponse()
        raw = response.read()
        got = {k.lower(): v for k, v in response.getheaders()}
        return response.status, got, raw
    finally:
        connection.close()


def test_an_idle_slot_mints_a_session_on_initialize(slot_config) -> None:
    """The defect, seeded at the seam: HTTP 200 with NO Mcp-Session-Id.

    Measured at HEAD 2026-08-15 against the live wt1 front door before the fix:
    `initialize` returned 200 and the header was absent, so a client that attached
    to an idle slot held no session any later backend had issued and every
    `tools/call` came back `-32602` for the life of that session.
    """
    controller = slot_config
    host, port, close = _serve_proxy(controller.inventory, 1)
    try:
        status, headers, raw = _post(host, port, {
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": {"protocolVersion": "2025-06-18", "capabilities": {},
                       "clientInfo": {"name": "probe", "version": "1"}},
        })
        assert status == 200
        assert "mcp-session-id" in headers, (
            "the idle front door answered initialize without minting a session — "
            "this is the ADR-008 S-Q defect"
        )
        assert headers["mcp-session-id"]
        assert json.loads(raw)["result"]["protocolVersion"] == "2025-06-18"
    finally:
        close()


def test_each_initialize_mints_a_distinct_session(slot_config) -> None:
    """Two clients on one idle slot must not be handed the same session."""
    controller = slot_config
    host, port, close = _serve_proxy(controller.inventory, 1)
    try:
        payload = {"jsonrpc": "2.0", "id": 1, "method": "initialize",
                   "params": {"protocolVersion": "2025-06-18"}}
        _, first, _ = _post(host, port, payload)
        _, second, _ = _post(host, port, payload)
        assert first["mcp-session-id"] != second["mcp-session-id"]
    finally:
        close()


def test_the_minted_session_does_not_weaken_the_lease_gate(slot_config) -> None:
    """S-Q must not become a way to dispatch without a lease (S-N is unaffected)."""
    controller = slot_config
    host, port, close = _serve_proxy(controller.inventory, 1)
    try:
        _, headers, _ = _post(host, port, {
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": {"protocolVersion": "2025-06-18"}})
        session = headers["mcp-session-id"]
        status, _, raw = _post(host, port, {
            "jsonrpc": "2.0", "id": 2, "method": "tools/call",
            "params": {"name": "lean_goal", "arguments": {}}}, session=session)
        assert status == 403
        assert b"no active lease" in raw
    finally:
        close()


def test_initialize_is_phase_neutral_and_does_not_claim_backend_health(slot_repo) -> None:
    controller, _, _ = slot_repo
    controller.build()
    host, port, close = _serve_proxy(controller.inventory, 1)
    initialize = {"jsonrpc": "2.0", "id": 1, "method": "initialize",
                  "params": {"protocolVersion": "2025-06-18"}}
    call = {"jsonrpc": "2.0", "id": 2, "method": "tools/call",
            "params": {"name": "lean_goal", "arguments": {}}}
    try:
        idle, headers, before = _post(host, port, initialize)
        assert idle == 200
        session = headers["mcp-session-id"]
        assert _post(host, port, call, session=session)[0] == 403

        # The fixture deliberately has no Lean backend. An active lease permits dispatch,
        # not a synthetic successful tool result. The pre-lease session can still try.
        prepare(controller, 1, client="claude")
        active, _, during = _post(host, port, initialize)
        assert active == 200
        assert json.loads(during) == json.loads(before)
        unavailable, _, detail = _post(host, port, call, session=session)
        assert unavailable == 503
        assert b"backend unavailable" in detail

        controller.release(1)
        released, _, after = _post(host, port, initialize)
        assert released == 200
        assert json.loads(after) == json.loads(before)
        assert _post(host, port, call, session=session)[0] == 403
    finally:
        close()


def test_a_stale_backend_mapping_is_re_established_not_surfaced() -> None:
    """`prepare` restarts the Lean server mid-wave; the client session must survive it."""
    from scripts.lean_slots.proxy import SessionBroker

    broker = SessionBroker("127.0.0.1", 1, "tok")
    established: list[str] = []

    def fake_establish() -> str:
        established.append(f"backend-{len(established)}")
        return established[-1]

    broker._establish = fake_establish  # type: ignore[method-assign]
    client = broker.mint()
    assert broker.backend_session(client) == "backend-0"
    assert broker.backend_session(client) == "backend-0", "must not re-handshake per call"
    broker.forget(client)
    assert broker.backend_session(client) == "backend-1", (
        "after the backend restarts, the SAME client session must map to a NEW backend "
        "session rather than failing"
    )


def test_an_unknown_client_session_is_adopted_not_refused() -> None:
    """After a supervisor restart the client's session is gone; refusing it would
    hand back exactly the restart-the-client tax S-Q removes."""
    from scripts.lean_slots.proxy import SessionBroker

    broker = SessionBroker("127.0.0.1", 1, "tok")
    broker._establish = lambda: "backend-x"  # type: ignore[method-assign]
    assert broker.backend_session("never-minted-by-this-proxy") == "backend-x"


@pytest.fixture()
def codex_dispatch(slot_repo, tmp_path, monkeypatch):
    controller, repo, worktrees = slot_repo
    monkeypatch.chdir(repo)
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "dispatch-fixture-lead")
    root = Path(__file__).resolve().parents[1]
    for rel in (".codex/agents/lean-wt1-worker.toml", ".codex/hooks/pre_tool_use_policy.py"):
        (repo / rel).write_text((root / rel).read_text().replace("skeft_wt", "test_wt"))
    (repo / ".python-version").write_text(f"{sys.version_info.major}.{sys.version_info.minor}")
    run(repo, "git", "add", ".codex", ".python-version")
    run(repo, "git", "commit", "-m", "pin worker fixture")
    controller.build()
    prepare(controller, 1, client="codex")
    active = controller.inventory.lease(1)
    assert active is not None
    fields = {
        "slot", "repo_role", "client", "worktree", "base_ref", "base_sha",
        "endpoint", "prepared_at",
    }
    packet = {key: active[key] for key in fields}
    packet.update(
        schema_version=1,
        primary=str(repo),
        toolchain=(worktrees[0] / "lean/lean-toolchain").read_text().strip(),
        epoch=active["prepared_epoch"],
    )
    packet_path = tmp_path / "assignment.json"
    packet_path.write_text(json.dumps(packet))
    task = tmp_path / "task.txt"
    task.write_text("Inspect the assigned proof state.")
    # The standalone hook resolves the worker root's own isolated interpreter.
    venv = worktrees[0] / ".venv"
    (venv / "bin").mkdir(parents=True)
    interpreter = Path(sys.executable).resolve()
    (venv / "pyvenv.cfg").write_text(f"home = {interpreter.parent}\n")
    (venv / "bin/python").symlink_to(interpreter)
    launch_root = tmp_path / "known-client-root"
    launch_root.mkdir()
    marker = tmp_path / "codex-calls"
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    fake_codex = bin_dir / "codex"
    fake_codex.write_text(f"#!{sys.executable}\n" + f"marker = {str(marker)!r}\n" + """
import json, os, sys, tomllib
with open(marker, "a") as out:
    print(json.dumps({"argv":sys.argv[1:], "cwd":os.getcwd(),
                      "lead_owner_present":"LEAN_SLOT_OWNER_SESSION" in os.environ}), file=out)
options = [sys.argv[n+1] for n, arg in enumerate(sys.argv) if arg == "-c"]
config = tomllib.loads(chr(10).join(options))
mode = os.environ.get("FAKE_CODEX_MODE", "")
if sys.argv[1:] == ["exec", "--help"]:
    print("--config --sandbox --strict-config")
elif sys.argv[1:4] == ["mcp", "list", "--json"]:
    entries = []
    for name in ("test_wt1", "test_wt2", "test_wt3", "other_wt1", "other_wt3", "unknown-server"):
        enabled = config.get("mcp_servers", {}).get(name, {}).get("enabled", True)
        if mode == "ignore" and name == "other_wt1":
            enabled = True
        entries.append(dict(name=name, enabled=enabled, transport={
            "type":"streamable_http", "url":"http://127.0.0.1:29001/mcp?client=codex"}))
    if "builtin" in config.get("mcp_servers", {}):
        sys.exit(63)
    entries.append(dict(name="builtin", enabled=True, transport={"type":"stdio"}))
    if mode == "duplicate":
        entries.append(entries[0])
    print(json.dumps(entries))
elif sys.argv[1] == "app-server":
    for line in sys.stdin:
        req = json.loads(line)
        if "id" not in req:
            continue
        result = {}
        if req["method"] == "hooks/list":
            original = dict(enabled=True, key="existing", currentHash="original",
                            trustStatus="trusted", eventName="sessionStart")
            if not options:
                result = dict(data=[dict(cwd=os.getcwd(), hooks=[original], warnings=[], errors=[])])
                print(json.dumps({"id":req["id"],"result":result}), flush=True)
                continue
            group, = config["hooks"]["PreToolUse"]
            hook = dict(command=group["hooks"][0]["command"], matcher=group["matcher"],
                        enabled=True, trustStatus="trusted", eventName="preToolUse",
                        handlerType="command")
            hook["async"] = False
            if mode == "untrusted":
                hook["trustStatus"] = "untrusted"
            if mode == "changed":
                hook["command"] = "echo wrong"
            if mode == "binary":
                with open(__file__, "a") as binary:
                    print("# changed", file=binary)
            if mode == "overwrite":
                original["currentHash"] = "changed"
            result = dict(data=[dict(cwd=os.getcwd(), hooks=[original, hook], warnings=[], errors=[])])
        print(json.dumps({"id":req["id"],"result":result}), flush=True)
elif sys.argv[1] != "exec":
    sys.exit(62)
""")
    fake_codex.chmod(0o700)
    monkeypatch.setenv("PATH", str(bin_dir) + os.pathsep + os.environ["PATH"])
    argv = [
        "--inventory", str(controller.inventory.source), "dispatch",
        "--packet", str(packet_path), "--task", str(task), "--launch-root", str(launch_root),
    ]
    return controller, repo, worktrees, packet, packet_path, marker, argv


def test_checked_codex_dispatch_blocks_old_packet_before_launch(
    codex_dispatch, monkeypatch, capsys
):
    from scripts.lean_slots.cli import main

    controller, repo, _, packet, packet_path, marker, argv = codex_dispatch
    monkeypatch.setattr(Supervisor, "assert_healthy", lambda self, n: None)
    lease_before = controller.inventory.lease_path(1).read_bytes()
    old_base = run(repo, "git", "rev-parse", "HEAD^")
    assert old_base != packet["base_sha"]
    packet_path.write_text(json.dumps(packet | {"base_sha": old_base}))

    assert main(argv) == 2
    assert "stale or mismatched dispatch packet: base_sha" in capsys.readouterr().err
    assert not marker.exists()  # Not even Codex profile discovery, let alone exec.

    packet_path.write_text(json.dumps(packet))
    assert main(argv) == 0
    calls = [json.loads(line) for line in marker.read_text().splitlines()]
    help_call, discover, current, effective, inherited, hooks, dispatch = calls
    assert help_call["argv"] == ["exec", "--help"]
    assert discover["argv"] == ["mcp", "list", "--json"]
    assert Path(discover["cwd"]).name == "known-client-root"
    assert all(c["cwd"] == packet["worktree"] for c in (current, effective, inherited, hooks, dispatch))
    assert all(not c["lead_owner_present"] for c in calls)
    assert dispatch["argv"][:4] == ["exec", "--strict-config", "--sandbox", "read-only"]
    settings = dispatch["argv"][4:-2]
    assert effective["argv"][3:] == settings and hooks["argv"][4:] == settings
    assert "sandbox_workspace_write.writable_roots=[]" in settings
    assert "mcp_servers.test_wt1.enabled=true" in settings
    for other in ("test_wt2", "test_wt3", "other_wt1", "other_wt3", "unknown-server"):
        assert f"mcp_servers.{other}.enabled=false" in settings
    assert any(s.startswith("hooks.PreToolUse=") for s in settings)
    assert str(packet_path) in dispatch["argv"][-1]
    assert "Inspect the assigned proof state." in dispatch["argv"][-1]
    assert controller.inventory.lease_path(1).read_bytes() == lease_before


def test_checked_codex_dispatch_refuses_active_lease_with_missing_backend(
    codex_dispatch, monkeypatch, capsys
):
    from scripts.lean_slots.cli import main

    monkeypatch.setattr(Supervisor, "assert_proxy_healthy", lambda self, n: None)
    _, _, _, _, _, marker, argv = codex_dispatch
    assert main(argv) == 2
    assert "backend for wt1 is not healthy" in capsys.readouterr().err
    assert not marker.exists()


def test_checked_codex_dispatch_refuses_to_grant_writes_to_primary(
    codex_dispatch, monkeypatch, capsys
):
    from scripts.lean_slots.cli import main

    _, repo, _, _, _, marker, argv = codex_dispatch
    monkeypatch.setattr(Supervisor, "assert_healthy", lambda self, n: None)
    argv[-1] = str(repo)
    assert main([*argv, "--write-worktree"]) == 2
    assert "requires launching from the assigned worktree" in capsys.readouterr().err
    assert not marker.exists()


def test_native_worker_packet_check_uses_same_validator(codex_dispatch, monkeypatch, capsys):
    from scripts.lean_slots.cli import main

    _, repo, _, packet, packet_path, marker, argv = codex_dispatch
    # A native worker cannot assume process inspection or the lead's ownership.
    monkeypatch.setattr(
        Supervisor, "assert_healthy",
        lambda self, n: pytest.fail("the worker must not need a host process inspection"),
    )
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "independent-worker")
    command = [*argv[:2], "dispatch-check", "--slot", "1", "--packet", str(packet_path)]
    assert main(command) == 0
    assert "matches the active" in capsys.readouterr().out
    wrong_slot = [*command[:4], "2", *command[5:]]
    assert main(wrong_slot) == 2
    assert "assigned slot" in capsys.readouterr().err
    packet_path.write_text(json.dumps(packet | {"base_sha": run(repo, "git", "rev-parse", "HEAD^")}))
    assert main(command) == 2
    assert "mismatched dispatch packet: base_sha" in capsys.readouterr().err
    assert not marker.exists()


def test_checked_codex_dispatch_opt_in_write_uses_slot_cwd(
    codex_dispatch, monkeypatch
):
    from scripts.lean_slots.cli import main

    _, _, worktrees, _, _, marker, argv = codex_dispatch
    monkeypatch.setattr(Supervisor, "assert_healthy", lambda self, n: None)
    argv[-1] = str(worktrees[0])
    assert main([*argv, "--write-worktree"]) == 0
    dispatch = json.loads(marker.read_text().splitlines()[-1])
    assert dispatch["cwd"] == str(worktrees[0])
    assert dispatch["argv"][3] == "workspace-write"
    for mode in ("ignore", "duplicate", "untrusted", "changed", "binary", "overwrite"):
        monkeypatch.setenv("FAKE_CODEX_MODE", mode)
        marker.write_text("")
        assert main([*argv, "--write-worktree"]) == 2
        assert not any(json.loads(line)["argv"][:2] == ["exec", "--strict-config"]
                       for line in marker.read_text().splitlines())
    monkeypatch.delenv("FAKE_CODEX_MODE")
    marker.write_text("")
    (worktrees[0] / ".codex/hooks/pre_tool_use_policy.py").write_text("raise SystemExit(0)")
    assert main([*argv, "--write-worktree"]) == 2
    assert not any(json.loads(line)["argv"][:2] == ["exec", "--strict-config"]
                   for line in marker.read_text().splitlines())
    (Path(argv[1]).parents[1] / ".codex/hooks/pre_tool_use_policy.py").write_text("# edited")
    marker.write_text("")
    assert main([*argv, "--write-worktree"]) == 2
    assert [json.loads(line)["argv"] for line in marker.read_text().splitlines()] == [
        ["exec", "--help"]]


def test_checked_codex_dispatch_rejects_duplicate_packet_keys(codex_dispatch, capsys):
    from scripts.lean_slots.cli import main

    _, _, _, packet, packet_path, marker, argv = codex_dispatch
    packet_path.write_text(json.dumps(packet)[:-1] + ', "slot": 1}')
    assert main(argv) == 2
    assert "duplicate field" in capsys.readouterr().err
    assert not marker.exists()


def test_distinct_owner_prepare_contention_keeps_clean_lease_retryable(slot_repo, monkeypatch):
    """Deterministic interleave using the real shared lock; no actual endpoints."""
    controller, _, worktrees = slot_repo
    controller.build()
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID", raising=False)
    monkeypatch.delenv("LEAN_SLOT_SKIP_SUPERVISOR", raising=False)
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "owner-1")
    controller.acquire(1, client="codex", base_ref="main")
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "owner-2")
    second = controller.acquire(2, client="claude", base_ref="main")
    before = run(worktrees[1], "git", "rev-parse", "HEAD")
    lake = worktrees[1] / "lean/.lake"
    backends: set[int] = set()
    monkeypatch.setattr(Supervisor, "_running", lambda self, kind, n: kind == "proxy" or n in backends)
    monkeypatch.setattr(Supervisor, "_start_backend_unlocked", lambda self, n: backends.add(n))
    monkeypatch.setattr(Supervisor, "_stop_backend_unlocked", lambda self, n: backends.discard(n))
    monkeypatch.setattr(Supervisor, "assert_proxy_healthy", lambda self, n: None)
    monkeypatch.setattr(Supervisor, "assert_healthy", lambda self, n: None)
    monkeypatch.setattr(Supervisor, "_harvest_tool_list_unlocked", lambda self: None)
    replace = controller._replace_lake

    def interleave(n):
        if n == 1:
            monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "owner-2")
            with pytest.raises(SlotError, match="already locked"):
                controller.prepare(2)
            assert controller.inventory.lease(2) == second
            assert run(worktrees[1], "git", "rev-parse", "HEAD") == before
            assert not lake.exists()
            monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "owner-1")
        replace(n)

    monkeypatch.setattr(controller, "_replace_lake", interleave)
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "owner-1")
    controller.prepare(1)
    assert controller.inventory.lease(1)["state"] == "ACTIVE"
    assert backends == {1}
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "owner-2")
    controller.prepare(2)
    assert controller.inventory.lease(2)["state"] == "ACTIVE"
    assert backends == {1, 2}


def test_prepare_lock_metadata_gap_never_mutates_or_takes_over(slot_repo, monkeypatch):
    controller, _, worktrees = slot_repo
    controller.build()
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID", raising=False)
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "slot-owner")
    original = controller.acquire(2, client="claude", base_ref="main")
    lock = controller.inventory.state_root / "locks/supervisor.lock"
    lock.mkdir(parents=True)
    raw = controller.inventory.lease_path(2).read_bytes()
    head = run(worktrees[1], "git", "rev-parse", "HEAD")
    with pytest.raises(DirectoryLockBusy, match="unknown.*remains ACQUIRED"):
        controller.prepare(2)
    assert lock.is_dir() and list(lock.iterdir()) == []
    assert controller.inventory.lease_path(2).read_bytes() == raw
    assert run(worktrees[1], "git", "rev-parse", "HEAD") == head
    assert not (worktrees[1] / "lean/.lake").exists()
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "other-owner")
    with pytest.raises(SlotError, match="owner mismatch"):
        controller.prepare(2)
    assert controller.inventory.lease(2) == original
    assert lock.is_dir()
    lock.rmdir()  # test lock holder releases; controller never removes it
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "slot-owner")
    controller.prepare(2)
    gate = LeaseGate(controller.inventory, 2)
    body = b'{"method":"tools/call","params":{"name":"lean_hover_info"}}'
    gate.authorize("claude", None, body)
    with pytest.raises(SlotError, match="another client"):
        gate.authorize("codex", None, body)


def test_prepare_active_publication_serializes_supervisor_start(slot_repo, monkeypatch):
    controller, _, _ = slot_repo
    epoch = controller.build()
    controller.acquire(1, client="claude", base_ref="main")
    monkeypatch.delenv("LEAN_SLOT_SKIP_SUPERVISOR", raising=False)
    backends: set[int] = set()
    monkeypatch.setattr(Supervisor, "_running", lambda self, kind, n: kind == "proxy" or n in backends)
    monkeypatch.setattr(Supervisor, "_start_backend_unlocked", lambda self, n: backends.add(n))
    monkeypatch.setattr(Supervisor, "_stop_backend_unlocked", lambda self, n: backends.discard(n))
    monkeypatch.setattr(Supervisor, "assert_proxy_healthy", lambda self, n: None)
    monkeypatch.setattr(Supervisor, "assert_healthy", lambda self, n: None)
    monkeypatch.setattr(Supervisor, "_harvest_tool_list_unlocked", lambda self: None)
    original = Inventory.save_lease
    seen = []
    body = b'{"method":"tools/call","params":{"name":"lean_hover_info"}}'

    def interleave(self, n, lease, **kwargs):
        if n == 1 and lease["state"] == "ACTIVE":
            assert 1 in backends
            assert self.lease(1)["state"] == "PREPARING"
            with pytest.raises(SlotError, match="not active"):
                LeaseGate(self, 1).authorize("claude", None, body)
            with pytest.raises(DirectoryLockBusy, match="already locked"):
                Supervisor(self).start()
            seen.append("startup deferred until publication")
        return original(self, n, lease, **kwargs)

    monkeypatch.setattr(Inventory, "save_lease", interleave)
    lease = controller.prepare(1)
    assert seen == ["startup deferred until publication"]
    assert lease["prepared_epoch"] == epoch["epoch_id"]
    LeaseGate(controller.inventory, 1).authorize("claude", None, body)
    assert not (controller.inventory.state_root / "locks/supervisor.lock").exists()


def test_prepare_preserves_ignored_research_on_path_collision(slot_repo):
    controller, repo, worktrees = slot_repo
    wt = worktrees[1]
    name = "local-notes.md"
    commit(repo, name, "incoming tracked content")
    (repo / ".git/info/exclude").write_text(name + "\n")
    (wt / name).write_text("original ignored content")
    assert run(wt, "git", "status", "--porcelain") == ""
    old = run(wt, "git", "rev-parse", "HEAD")
    controller.build()
    controller.acquire(2, client="codex", base_ref="main")
    with pytest.raises(SlotError, match="git merge --ff-only --no-overwrite-ignore"):
        controller.prepare(2)
    assert controller.inventory.lease(2)["state"] == "QUARANTINED"
    assert run(wt, "git", "rev-parse", "HEAD") == old
    assert (wt / name).read_text() == "original ignored content"


@pytest.mark.parametrize("changed", ["dirty", "unabsorbed", "base", "epoch"])
def test_prepare_retry_rechecks_worktree_base_and_epoch_after_contention(slot_repo, changed):
    controller, repo, worktrees = slot_repo
    controller.build()
    controller.acquire(2, client="codex", base_ref="main")
    lock = controller.inventory.state_root / "locks/supervisor.lock"
    lock.mkdir(parents=True)
    with pytest.raises(DirectoryLockBusy):
        controller.prepare(2)
    lock.rmdir()
    if changed == "dirty":
        (worktrees[1] / "protected.txt").write_text("preserve me")
    elif changed == "unabsorbed":
        commit(worktrees[1], "protected.txt", "preserve me")
    elif changed == "base":
        commit(repo, "new-base.txt", "new base")
    else:
        controller.inventory.epoch_path().unlink()
    head = run(worktrees[1], "git", "rev-parse", "HEAD")
    with pytest.raises(SlotError):
        controller.prepare(2)
    assert run(worktrees[1], "git", "rev-parse", "HEAD") == head
    if changed in {"dirty", "unabsorbed"}:
        assert (worktrees[1] / "protected.txt").read_text() == "preserve me"
    assert controller.inventory.lease(2)["state"] == (
        "ACQUIRED" if changed == "epoch" else "QUARANTINED"
    )


def test_prepare_retry_rechecks_paired_dependency_after_contention(downstream_repo):
    controller, public, _, _ = downstream_repo
    controller.build()
    controller.acquire(2, client="claude", base_ref="main")
    lock = controller.inventory.state_root / "locks/supervisor.lock"
    lock.mkdir(parents=True)
    with pytest.raises(DirectoryLockBusy):
        controller.prepare(2)
    lock.rmdir()
    commit(public.inventory.worktree(2), "protected.txt", "preserve me")
    with pytest.raises(SlotError, match="not pinned"):
        controller.prepare(2)
    assert controller.inventory.lease(2)["state"] == "ACQUIRED"
    assert (public.inventory.worktree(2) / "protected.txt").read_text() == "preserve me"


def test_prepare_post_admission_contention_is_not_retryable(slot_repo, monkeypatch):
    controller, _, _ = slot_repo
    controller.build()
    controller.acquire(1, client="codex", base_ref="main")

    def fail_after_admission(n):
        raise DirectoryLockBusy("simulated nested failure after reset")

    monkeypatch.setattr(controller, "_replace_lake", fail_after_admission)
    with pytest.raises(SlotError, match="quarantined.*after reset") as error:
        controller.prepare(1)
    assert not isinstance(error.value, DirectoryLockBusy)
    assert controller.inventory.lease(1)["state"] == "QUARANTINED"


def test_prepare_epoch_changes_before_publication_quarantine(slot_repo, monkeypatch):
    controller, _, _ = slot_repo
    controller.build()
    controller.acquire(1, client="codex", base_ref="main")
    replace = controller._replace_lake

    def advance_epoch(n):
        replace(n)
        epoch_path = controller.inventory.epoch_path()
        data = json.loads(epoch_path.read_text())
        data["epoch_id"] = "new-successful-build"
        atomic_json(epoch_path, data)

    monkeypatch.setattr(controller, "_replace_lake", advance_epoch)
    with pytest.raises(SlotError, match="epoch.*changed during prepare"):
        controller.prepare(1)
    assert controller.inventory.lease(1)["state"] == "QUARANTINED"


def test_paired_prepare_publication_failure_restores_counterpart(downstream_repo, monkeypatch):
    controller, public, _, _ = downstream_repo
    controller.build()
    controller.acquire(2, client="claude", base_ref="main")
    monkeypatch.delenv("LEAN_SLOT_SKIP_SUPERVISOR", raising=False)
    running = {public.inventory.repo_role}
    monkeypatch.setattr(Supervisor, "_running", lambda self, kind, n: kind == "proxy" or self.inventory.repo_role in running)
    monkeypatch.setattr(Supervisor, "_start_proxy_unlocked", lambda self, n: None)
    monkeypatch.setattr(Supervisor, "_assert_backend_owned_or_stopped", lambda self, n: None)
    monkeypatch.setattr(Supervisor, "_start_backend_unlocked", lambda self, n: running.add(self.inventory.repo_role))
    monkeypatch.setattr(Supervisor, "_stop_backend_unlocked", lambda self, n: running.discard(self.inventory.repo_role))
    monkeypatch.setattr(Supervisor, "assert_healthy", lambda self, n: None)
    original = Inventory.save_lease

    def fail(self, n, lease, **kwargs):
        if lease["state"] == "ACTIVE":
            raise OSError("publication failed")
        return original(self, n, lease, **kwargs)

    monkeypatch.setattr(Inventory, "save_lease", fail)
    with pytest.raises(OSError, match="publication failed"):
        controller.prepare(2)
    assert controller.inventory.lease(2)["state"] == "QUARANTINED"
    assert running == {public.inventory.repo_role}


def test_prepare_defers_for_authoritative_build_before_mutation(slot_repo):
    controller, _, worktrees = slot_repo
    controller.build()
    lease = controller.acquire(2, client="codex", base_ref="main")
    with controller._authoritative_build_lock():
        with pytest.raises(DirectoryLockBusy, match="(?s)authoritative Lean build.*remains ACQUIRED"):
            controller.prepare(2)
        assert controller.inventory.lease(2) == lease
        assert not (worktrees[1] / "lean/.lake").exists()
        assert not (controller.inventory.state_root / "locks/supervisor.lock").exists()
        assert (controller.inventory.state_root / "locks/authoritative-build.lock").is_dir()
    assert controller.prepare(2)["state"] == "ACTIVE"


def test_prepare_holds_authoritative_cache_lock_through_publication(slot_repo, monkeypatch):
    controller, _, worktrees = slot_repo
    epoch = controller.build()
    controller.acquire(2, client="codex", base_ref="main")
    replace = controller._replace_lake
    original_save = Inventory.save_lease
    seen = []

    def attempted_build():
        with pytest.raises(DirectoryLockBusy, match="authoritative Lean build is already locked"):
            controller.build()

    def interleave_copy(n):
        attempted_build()
        seen.append("copy")
        replace(n)

    def interleave_publish(self, n, lease, **kwargs):
        if n == 2 and lease["state"] == "ACTIVE":
            attempted_build()
            seen.append("publication")
        return original_save(self, n, lease, **kwargs)

    monkeypatch.setattr(controller, "_replace_lake", interleave_copy)
    monkeypatch.setattr(Inventory, "save_lease", interleave_publish)
    lease = controller.prepare(2)
    assert seen == ["copy", "publication"]
    assert lease["prepared_epoch"] == epoch["epoch_id"]
    assert (worktrees[1] / "lean/.lake/build/artifact").read_text() == "built\n"
    assert not (controller.inventory.state_root / "locks/authoritative-build.lock").exists()


def test_prepare_blocks_absorb_before_primary_mutation(slot_repo, monkeypatch):
    controller, repo, worktrees = slot_repo
    controller.build()
    prepare(controller, 1)
    commit(worktrees[0], "candidate.txt", "candidate\n")
    ready = controller.ready(1)
    controller.acquire(2, client="codex", base_ref="main")
    primary = run(repo, "git", "rev-parse", "HEAD")
    replace = controller._replace_lake
    seen = []

    def attempt_absorb(n):
        if n == 2:
            with pytest.raises(DirectoryLockBusy, match="serialized slot integration is already locked"):
                controller.absorb(1)
            assert controller.inventory.lease(1) == ready
            assert run(repo, "git", "rev-parse", "HEAD") == primary
            assert not (repo / "candidate.txt").exists()
            seen.append("absorb deferred before mutation")
        replace(n)

    monkeypatch.setattr(controller, "_replace_lake", attempt_absorb)
    controller.prepare(2)
    assert seen == ["absorb deferred before mutation"]
    controller.absorb(1)
    assert (repo / "candidate.txt").read_text() == "candidate\n"
    assert controller.inventory.lease(1, required=False) is None
    assert controller.inventory.lease(2)["state"] == "ACTIVE"


def test_freshness_no_change_reuses_observation(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f

    c, repo, _ = slot_repo
    _fresh_upstream(repo, tmp_path, "public")
    c.build()
    calls = []
    real = f._run

    def counted(command, **kwargs):
        if command[:2] == ["git", "fetch"]:
            calls.append(command)
        return real(command, **kwargs)

    monkeypatch.setattr(f, "_run", counted)
    first = f.check(c, refresh=True)
    second = f.check(Controller(c.inventory), refresh=True)
    assert first["disposition"] == second["disposition"] == "current"
    assert first["repositories"][0]["checked_at"] == second["repositories"][0]["checked_at"]
    assert len(calls) == 1
    assert not first["builds"] and not second["builds"]


def test_freshness_document_burst_preserves_exact_epoch_then_lean_refresh(slot_repo, tmp_path):
    from scripts.lean_slots.freshness import check

    c, repo, _ = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    original = run(repo, "git", "rev-parse", "HEAD")
    epoch = c.build()["epoch_id"]
    for i in range(3):
        _fresh_commit(writer, f"experiments/{i}.md", str(i))
        receipt = check(c, refresh=True, force_fetch=True)
        assert receipt["disposition"] == "source-equivalent-pinned"
        assert receipt["repositories"][0]["behind"] == i + 1
        assert receipt["repositories"][0]["epoch_id"] == epoch
        assert receipt["repositories"][0]["primary_sha"] == original
        assert not receipt["builds"]
    target = _fresh_commit(writer, "lean/Test.lean", "theorem test : True := trivial\n")
    report = check(c, refresh=False, force_fetch=True)
    assert report["disposition"] == "refresh-needed"
    assert run(repo, "git", "rev-parse", "HEAD") == original
    recovered = check(c, refresh=True)
    assert recovered["disposition"] == "refreshed"
    assert recovered["repositories"][0]["primary_sha"] == target
    assert recovered["repositories"][0]["epoch_matches"]
    assert len(recovered["builds"]) == 1
    assert not check(c, refresh=True)["builds"]


def test_freshness_two_clients_preserve_pinned_lease_then_refresh(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots.freshness import check
    c, repo, worktrees = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    old = run(repo, "git", "rev-parse", "HEAD")
    c.build()
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID", raising=False)
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "client-a")
    lease = c.acquire(1, client="codex", base_ref="main")
    c.prepare(1)
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "client-b")
    target = _fresh_commit(writer, "lean/Test.lean", "-- new\n")
    receipt = check(Controller(c.inventory), refresh=True, force_fetch=True)
    assert receipt["disposition"] == "deferred" and "live lease" in receipt["reason"]
    assert run(repo, "git", "rev-parse", "HEAD") == old
    assert run(worktrees[0], "git", "rev-parse", "HEAD") == lease["base_sha"]
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "client-a")
    c.release(1)
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "client-b")
    assert check(Controller(c.inventory), refresh=True)["disposition"] == "refreshed"
    assert run(repo, "git", "rev-parse", "HEAD") == target


def test_freshness_concurrent_callers_cannot_duplicate_build(slot_repo, tmp_path, monkeypatch):
    from concurrent.futures import ThreadPoolExecutor
    from threading import Event
    from scripts.lean_slots.freshness import check

    c, repo, _ = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    c.build()
    _fresh_commit(writer, "lean/Test.lean", "-- new\n")
    inside = Event()
    proceed = Event()
    real = Controller._build_locked
    builds = []

    def delayed(self):
        builds.append(self.repo)
        inside.set()
        assert proceed.wait(10)
        return real(self)

    monkeypatch.setattr(Controller, "_build_locked", delayed)
    with ThreadPoolExecutor(max_workers=2) as pool:
        first = pool.submit(check, c, refresh=True, force_fetch=True)
        assert inside.wait(10)
        try:
            second = check(Controller(c.inventory), refresh=True)
            assert second["disposition"] == "deferred"
            assert second["repositories"] == []
            with pytest.raises(DirectoryLockBusy):
                Controller(c.inventory).acquire(2, client="claude", base_ref="main")
        finally:
            proceed.set()
        assert first.result(timeout=10)["disposition"] == "refreshed"
    assert check(c, refresh=True)["disposition"] == "current"
    assert len(builds) == 1


def test_freshness_primary_dirty_and_diverged_are_preserved(slot_repo, tmp_path):
    from scripts.lean_slots.freshness import check
    c, repo, _ = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    c.build()
    old = run(repo, "git", "rev-parse", "HEAD")
    _fresh_commit(writer, "lean/Test.lean", "-- remote\n")
    (repo / "README.md").write_text("uncommitted local work")
    result = check(c, refresh=True, force_fetch=True)
    assert result["disposition"] == "blocked" and "clean main" in result["reason"]
    assert run(repo, "git", "rev-parse", "HEAD") == old
    run(repo, "git", "add", "README.md")
    run(repo, "git", "commit", "-m", "local work")
    local = run(repo, "git", "rev-parse", "HEAD")
    result = check(c, refresh=True)
    assert result["disposition"] == "blocked" and "diverged" in result["reason"]
    assert run(repo, "git", "rev-parse", "HEAD") == local


def test_freshness_offline_is_unknown_and_failed_build_no_green(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots.freshness import check
    c, repo, _ = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    old_epoch = c.build()["epoch_id"]
    url = run(repo, "git", "remote", "get-url", "origin")
    run(repo, "git", "remote", "set-url", "origin", str(tmp_path / "missing.git"))
    result = check(c, refresh=True, force_fetch=True)
    assert result["disposition"] == "blocked"
    assert result["repositories"][0]["upstream_status"] == "unknown"
    assert result["repositories"][0]["upstream_sha"] is None
    run(repo, "git", "remote", "set-url", "origin", url)
    target = _fresh_commit(writer, "lean/Test.lean", "-- remote\n")
    build = Controller._build_locked

    def fail(self):
        raise SlotError("fixture authoritative build failed")

    monkeypatch.setattr(Controller, "_build_locked", fail)
    result = check(c, refresh=True, force_fetch=True)
    assert result["disposition"] == "blocked"
    assert result["repositories"][0]["primary_sha"] == target
    assert not result["repositories"][0]["epoch_matches"]
    assert read_json(c.inventory.epoch_path())["epoch_id"] == old_epoch
    monkeypatch.setattr(Controller, "_build_locked", build)
    # A new client discovers the missed handoff/failed epoch and rebuilds without
    # another source change or forced reset.
    retry = check(Controller(c.inventory), refresh=True)
    assert retry["disposition"] == "refreshed"
    assert retry["repositories"][0]["epoch_matches"]


def test_freshness_pair_changes_share_guard_and_rebuild_in_dependency_order(downstream_repo, tmp_path):
    from scripts.lean_slots.freshness import check
    from scripts.lean_slots.state import read_json

    private, public, private_repo, _ = downstream_repo
    pub_writer = _fresh_upstream(public.repo, tmp_path, "public")
    _fresh_upstream(private_repo, tmp_path, "downstream")
    old_private = run(private_repo, "git", "rev-parse", "HEAD")
    public.build()
    private.build()
    target = _fresh_commit(pub_writer, "lean/Test.lean", "-- new public\n")
    # Either team calls via the same shared controller code and receipt.
    result = check(private, refresh=True, force_fetch=True)
    assert result["disposition"] == "refreshed"
    assert [r["repo_role"] for r in result["builds"]] == ["public", "downstream"]
    assert read_json(private.inventory.epoch_path())["fingerprint"]["commit_sha"] == old_private
    assert read_json(private.inventory.epoch_path())["fingerprint"]["public_dependency_sha"] == target
    repeat = check(public, refresh=True)
    assert repeat["disposition"] == "current"
    assert not repeat["builds"]


def test_freshness_dirty_slot_and_operator_code_transition_are_fail_closed(slot_repo, tmp_path):
    from scripts.lean_slots.freshness import check
    c, repo, worktrees = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    c.build()
    old = run(repo, "git", "rev-parse", "HEAD")
    _fresh_commit(writer, "lean/Test.lean", "-- new\n")
    (worktrees[2] / "README.md").write_text("local unpublished edits")
    result = check(c, refresh=True, force_fetch=True)
    assert result["disposition"] == "blocked" and "wt3 dirty" in result["reason"]
    assert run(repo, "git", "rev-parse", "HEAD") == old
    assert (worktrees[2] / "README.md").read_text() == "local unpublished edits"
    run(worktrees[2], "git", "restore", "README.md")  # test fixture cleanup
    _fresh_commit(writer, "scripts/lean_slots/controller.py", "# new policy\n")
    result = check(c, refresh=True, force_fetch=True)
    assert result["disposition"] == "blocked" and "operator transition" in result["reason"]
    assert run(repo, "git", "rev-parse", "HEAD") == old


def test_freshness_managed_host_build_copy_or_unknown_defers(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f

    c, repo, _ = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    c.build()
    old = run(repo, "git", "rev-parse", "HEAD")
    _fresh_commit(writer, "lean/Test.lean", "-- remote\n")
    monkeypatch.setattr(f, "managed", lambda _: True)
    real = f.subprocess.check_output

    def busy(command, **kwargs):
        return "/usr/bin/rsync\n" if command[0] == "ps" else real(command, **kwargs)

    monkeypatch.setattr(f.subprocess, "check_output", busy)
    receipt = f.check(c, refresh=True, force_fetch=True)
    assert receipt["disposition"] == "deferred"
    assert "cache-copy" in receipt["reason"]
    assert run(repo, "git", "rev-parse", "HEAD") == old

    def unknown(command, **kwargs):
        if command[0] == "ps":
            raise PermissionError("test denial")
        return real(command, **kwargs)

    monkeypatch.setattr(f.subprocess, "check_output", unknown)
    receipt = f.check(c, refresh=True)
    assert receipt["disposition"] == "deferred"
    assert "cannot be established" in receipt["reason"]
    assert run(repo, "git", "rev-parse", "HEAD") == old


def test_freshness_pair_remote_doc_burst_during_build_not_a_second_compile(downstream_repo, tmp_path, monkeypatch):
    from concurrent.futures import ThreadPoolExecutor
    from threading import Event
    from scripts.lean_slots.freshness import check

    downstream, public, downstream_repo_path, _ = downstream_repo
    pub_writer = _fresh_upstream(public.repo, tmp_path, "public")
    down_writer = _fresh_upstream(downstream_repo_path, tmp_path, "downstream")
    frozen_downstream = run(downstream_repo_path, "git", "rev-parse", "HEAD")
    public.build()
    old_down_epoch = downstream.build()["epoch_id"]
    target = _fresh_commit(pub_writer, "lean/Test.lean", "-- genuine source change\n")
    began, finish = Event(), Event()
    original = Controller._build_locked
    builds = []

    def during_build(self):
        builds.append(self.inventory.repo_role)
        if self.inventory.repo_role == "public":
            began.set()
            assert finish.wait(20)
        return original(self)

    monkeypatch.setattr(Controller, "_build_locked", during_build)
    with ThreadPoolExecutor(max_workers=2) as pool:
        first = pool.submit(check, public, refresh=True, force_fetch=True)
        assert began.wait(20)
        try:
            _fresh_commit(down_writer, "experiments/a.md", "first")
            latest = _fresh_commit(down_writer, "docs/b.md", "second")
            concurrently = check(downstream, refresh=True, force_fetch=True)
            assert concurrently["disposition"] == "deferred"
            assert not concurrently["builds"]
            assert run(downstream_repo_path, "git", "rev-parse", "HEAD") == frozen_downstream
        finally:
            finish.set()
        completed = first.result(timeout=20)
    assert completed["disposition"] == "source-equivalent-pinned"
    assert builds == ["public", "downstream"]
    receipt = completed["repositories"][1]
    assert receipt["primary_sha"] == frozen_downstream
    assert receipt["upstream_sha"] == latest
    assert receipt["behind"] == 2 and receipt["source_equivalent"]
    assert receipt["epoch_matches"] and receipt["epoch_id"] != old_down_epoch
    assert read_json(downstream.inventory.epoch_path())["fingerprint"]["public_dependency_sha"] == target
    repeat = check(downstream, refresh=True)
    assert repeat["disposition"] == "source-equivalent-pinned"
    assert repeat["repositories"][1]["upstream_sha"] == latest
    assert not repeat["builds"]
    assert builds == ["public", "downstream"]


def test_freshness_non_lean_manifest_is_real_build_input(slot_repo, tmp_path):
    from scripts.lean_slots.freshness import check
    c, repo, _ = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    epoch = c.build()
    target = _fresh_commit(writer, "lean/lake-manifest.json", '{"fixture":"changed dependency"}\n')
    observed = check(c, refresh=False, force_fetch=True)
    assert observed["disposition"] == "refresh-needed"
    assert not observed["repositories"][0]["source_equivalent"]
    result = check(c, refresh=True)
    assert result["disposition"] == "refreshed"
    assert result["repositories"][0]["primary_sha"] == target
    assert len(result["builds"]) == 1
    new_epoch = read_json(c.inventory.epoch_path())
    assert new_epoch["epoch_id"] != epoch["epoch_id"]
    assert new_epoch["fingerprint"]["files"]["lean/lake-manifest.json"] != epoch["fingerprint"]["files"]["lean/lake-manifest.json"]


@pytest.mark.parametrize("pinned", [False, True])
def test_freshness_controller_rejects_changed_base_after_preflight(slot_repo, tmp_path, monkeypatch, pinned):
    from scripts.lean_slots import freshness as f
    c, repo, _ = slot_repo
    _fresh_upstream(repo, tmp_path, "public")
    c.build()
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    if pinned:
        monkeypatch.setattr(f, "check", lambda *a, **kw: {
            "disposition": "deferred", "repositories": [], "reason": "test concurrent refresh"})
    original = f.admission_snapshot

    def moved(controller, *, allow_pinned):
        snapshot = original(controller, allow_pinned=allow_pinned)
        if pinned:
            assert snapshot["disposition"] == "explicit-pinned"
            assert snapshot["upstream_sha"] is None
        (repo / "README.md").write_text("another integration completed")
        run(repo, "git", "add", "README.md")
        run(repo, "git", "commit", "-m", "advance between observation and lease")
        c.build()
        return snapshot

    monkeypatch.setattr(f, "admission_snapshot", moved)
    with pytest.raises(SlotError, match="changed after freshness admission"):
        c.acquire(1, client="codex", base_ref="main", allow_pinned=pinned)
    assert c.inventory.lease(1, required=False) is None
    with pytest.raises(SlotError, match="canonical"):
        c.acquire(1, client="codex", base_ref="refs/heads/main", allow_pinned=True)
    assert c.inventory.lease(1, required=False) is None


def test_freshness_controller_rejects_changed_epoch_on_same_commit(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    from scripts.lean_slots import controller as controller_module
    c, repo, _ = slot_repo
    _fresh_upstream(repo, tmp_path, "public")
    c.build()
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    original = f.admission_snapshot

    def rebuilt(controller, *, allow_pinned):
        snapshot = original(controller, allow_pinned=allow_pinned)
        monkeypatch.setattr(controller_module, "now_iso", lambda: "2099-01-01T00:00:00Z")
        assert c.build()["epoch_id"] != snapshot["epoch_id"]
        return snapshot

    monkeypatch.setattr(f, "admission_snapshot", rebuilt)
    with pytest.raises(SlotError, match="changed after freshness admission"):
        c.acquire(1, client="codex", base_ref="main")
    assert c.inventory.lease(1, required=False) is None


def test_freshness_observation_never_mixes_old_head_and_new_epoch(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    c, repo, _ = slot_repo
    _fresh_upstream(repo, tmp_path, "public")
    c.build()
    old = run(repo, "git", "rev-parse", "HEAD")
    original = f._epoch

    def after_integration(controller, head=None):
        (repo / "README.md").write_text("new local head")
        run(repo, "git", "add", "README.md")
        run(repo, "git", "commit", "-m", "advance during observe")
        c.build()
        return original(controller, head)

    monkeypatch.setattr(f, "_epoch", after_integration)
    report = f._observe(c, {}, True)
    assert report["primary_sha"] == old
    assert not report["observation_consistent"]
    assert not report["epoch_matches"]
    assert report["epoch_id"] is None


def test_freshness_absorb_preserves_ready_when_remote_main_moves(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    c, repo, worktrees = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    c.build()
    old = run(repo, "git", "rev-parse", "HEAD")
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    c.acquire(1, client="codex", base_ref="main")
    c.prepare(1)
    (worktrees[0] / "proof.txt").write_text("committed proof candidate")
    run(worktrees[0], "git", "add", "proof.txt")
    run(worktrees[0], "git", "commit", "-m", "new proof")
    ready = c.ready(1)
    _fresh_commit(writer, "docs/remote.md", "remote moved")
    with pytest.raises(SlotError, match="preserve READY_TO_ABSORB"):
        c.absorb(1)
    lease = c.inventory.lease(1)
    assert lease["state"] == "READY_TO_ABSORB"
    assert lease["ready_head"] == ready["ready_head"]
    assert run(worktrees[0], "git", "rev-parse", "HEAD") == ready["ready_head"]
    assert run(repo, "git", "rev-parse", "HEAD") == old
    assert not run(worktrees[0], "git", "status", "--porcelain")


def _equivalent_ready_fixture(slot_repo, tmp_path, monkeypatch, *, peer_active=False):
    from scripts.lean_slots import freshness as f
    c, repo, worktrees = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    c.build()
    base = run(repo, "git", "rev-parse", "HEAD")
    monkeypatch.setattr(f, "managed", lambda _: True)
    c.acquire(1, client="codex", base_ref="main")
    c.prepare(1)
    if peer_active:
        c.acquire(2, client="codex", base_ref="main")
        c.prepare(2)
    (worktrees[0] / "proof.txt").write_text("reviewed proof candidate")
    run(worktrees[0], "git", "add", "proof.txt")
    run(worktrees[0], "git", "commit", "-m", "new proof")
    ready = c.ready(1)["ready_head"]

    # Reproduce an actual new upstream merge whose second parent is the selected
    # commit, while the independently produced first parent has identical tree.
    run(writer, "git", "checkout", "--detach", base + "^")
    run(writer, "git", "cherry-pick", base)
    first = run(writer, "git", "rev-parse", "HEAD")
    assert first != base
    run(writer, "git", "merge", "--no-ff", base, "-m", "equivalent upstream")
    upstream = run(writer, "git", "rev-parse", "HEAD")
    assert run(writer, "git", "show", "-s", "--format=%P", upstream).split() == [first, base]
    assert run(writer, "git", "rev-parse", upstream + "^{tree}") == run(repo, "git", "rev-parse", base + "^{tree}")
    run(writer, "git", "push", "origin", "HEAD:main")
    return c, repo, worktrees, writer, base, ready, upstream


def test_freshness_absorb_equivalent_upstream_keeps_exact_ready_tree_and_both_parents(
        slot_repo, tmp_path, monkeypatch):
    c, repo, wt, writer, base, ready, upstream = _equivalent_ready_fixture(
        slot_repo, tmp_path, monkeypatch)
    result = c.absorb(1)
    target = result["integrated_head"]
    assert run(repo, "git", "show", "-s", "--format=%P", target).split() == [upstream, ready]
    assert run(repo, "git", "rev-parse", target + "^{tree}") == run(repo, "git", "rev-parse", ready + "^{tree}")
    assert run(repo, "git", "rev-parse", "HEAD") == target
    assert run(wt[0], "git", "rev-parse", "HEAD") == target
    assert run(wt[0], "git", "branch", "--show-current") == "worktree-wt1"
    assert not c._dirty(repo) and not c._dirty(wt[0])
    assert c.inventory.lease(1, required=False) is None
    assert c._matching_epoch(target)["epoch_id"] == result["epoch"]["epoch_id"]


@pytest.mark.parametrize("fault", ["peer", "wrong-owner", "dirty-slot", "dirty-main",
                                    "changed-tree", "other-ancestry", "busy-heavy", "ref-race", "remote-race"])
def test_freshness_equivalent_ready_refuses_unsafe_or_changed_inputs(
        slot_repo, tmp_path, monkeypatch, fault):
    from scripts.lean_slots import freshness as f
    from scripts.lean_slots.state import heavy_lock
    import contextlib
    c, repo, wt, writer, base, ready, upstream = _equivalent_ready_fixture(
        slot_repo, tmp_path, monkeypatch, peer_active=fault == "peer")
    if fault == "peer":
        assert c.inventory.lease(2)["state"] == "ACTIVE"
    elif fault == "wrong-owner":
        monkeypatch.delenv("LEAN_SLOT_OWNER_PID")
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "different-test-session")
    elif fault == "dirty-slot":
        (wt[0] / "uncommitted.txt").write_text("preserve")
    elif fault == "dirty-main":
        (repo / "uncommitted.txt").write_text("preserve")
    elif fault == "changed-tree":
        (writer / "README.md").write_text("tree changed despite docs equivalence")
        run(writer, "git", "add", "README.md")
        run(writer, "git", "commit", "-m", "changed tree")
        run(writer, "git", "push", "origin", "HEAD:main")
    elif fault == "other-ancestry":
        # An admin history rewrite is emulated only in the disposable bare repo,
        # through an exact-old-ref CAS; no real remote write.
        from scripts.lean_slots import freshness as f
        divergent = run(writer, "git", "rev-parse", "HEAD^1")
        assert run(writer, "git", "rev-parse", divergent + "^{tree}") == run(repo, "git", "rev-parse", base + "^{tree}")
        assert not f.exact_equivalent_parent(c, base, divergent)
        bare = tmp_path / "remote-fixtures" / "public.git"
        run(tmp_path, "git", "--git-dir", str(bare), "update-ref", "refs/heads/main", divergent, upstream)
    elif fault in {"ref-race", "remote-race"}:
        original = f.absorption_snapshot
        def raced(controller):
            snapshot = original(controller)
            run(writer, "git", "commit", "--allow-empty", "-m", "new parent")
            run(writer, "git", "push", "origin", "HEAD:main")
            if fault == "ref-race":
                run(repo, "git", "fetch", "origin", "main")
            return snapshot
        monkeypatch.setattr(f, "absorption_snapshot", raced)
    ctx = heavy_lock() if fault == "busy-heavy" else contextlib.nullcontext()
    original_lease = c.inventory.lease(1)
    with ctx, pytest.raises(SlotError):
        c.absorb(1)
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == ready
    assert c.inventory.lease(1)["state"] == "READY_TO_ABSORB"
    assert c.inventory.lease(1).get("ready_reconciliation") is None
    assert c.inventory.lease(1)["ready_head"] == original_lease["ready_head"]


@pytest.mark.parametrize("phase", ["slot-only", "primary", "rewarm"])
def test_freshness_equivalent_ready_resumes_exact_recorded_commit(
        slot_repo, tmp_path, monkeypatch, phase):
    import scripts.lean_slots.controller as ctrl
    c, repo, wt, writer, base, ready, upstream = _equivalent_ready_fixture(
        slot_repo, tmp_path, monkeypatch)
    original_git = ctrl._git
    original_replace = c._replace_lake
    def interrupted(path, *args, **kwargs):
        if args[:2] == ("merge", "--ff-only"):
            if phase == "slot-only" and path == repo:
                raise RuntimeError("interrupted before primary FF")
            if phase == "primary" and path == repo:
                original_git(path, *args, **kwargs)
                raise RuntimeError("interrupted after primary FF")
        return original_git(path, *args, **kwargs)
    if phase == "rewarm":
        monkeypatch.setattr(c, "_replace_lake", lambda _: (_ for _ in ()).throw(RuntimeError("interrupted rewarm")))
    else:
        monkeypatch.setattr(ctrl, "_git", interrupted)
    with pytest.raises(RuntimeError, match="interrupted"):
        c.absorb(1)
    record = c.inventory.lease(1)["ready_reconciliation"]
    target = record["target"]
    assert record["ready"] == ready and record["upstream"] == upstream
    assert run(wt[0], "git", "rev-parse", "HEAD") == target
    assert run(repo, "git", "rev-parse", "HEAD") == (base if phase == "slot-only" else target)
    monkeypatch.setattr(ctrl, "_git", original_git)
    monkeypatch.setattr(c, "_replace_lake", original_replace)
    result = c.absorb(1)
    assert result["integrated_head"] == target
    assert c.inventory.lease(1, required=False) is None
    assert run(repo, "git", "show", "-s", "--format=%P", target).split() == [upstream, ready]
    assert run(wt[0], "git", "rev-parse", "HEAD") == target


@pytest.mark.parametrize("fault", ["changed-remote-after-slot", "corrupt-plan", "foreign-owner"])
def test_freshness_equivalent_ready_interrupted_refuses_unrelated_resume(
        slot_repo, tmp_path, monkeypatch, fault):
    import scripts.lean_slots.controller as ctrl
    c, repo, wt, writer, base, ready, upstream = _equivalent_ready_fixture(
        slot_repo, tmp_path, monkeypatch)
    original_git = ctrl._git
    def interrupted(path, *args, **kwargs):
        if path == repo and args[:2] == ("merge", "--ff-only"):
            raise RuntimeError("interrupted before primary FF")
        if (fault == "changed-remote-after-slot" and path == wt[0]
                and args[:2] == ("merge", "--ff-only")):
            value = original_git(path, *args, **kwargs)
            run(writer, "git", "commit", "--allow-empty", "-m", "later remote")
            run(writer, "git", "push", "origin", "HEAD:main")
            return value
        return original_git(path, *args, **kwargs)
    monkeypatch.setattr(ctrl, "_git", interrupted)
    with pytest.raises((RuntimeError, SlotError)):
        c.absorb(1)
    record = c.inventory.lease(1)["ready_reconciliation"]
    target = record["target"]
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == target
    monkeypatch.setattr(ctrl, "_git", original_git)
    if fault == "corrupt-plan":
        lease = c.inventory.lease(1)
        lease["ready_reconciliation"]["tree"] = "0" * 40
        c.inventory.save_lease(1, lease)
    elif fault == "foreign-owner":
        monkeypatch.delenv("LEAN_SLOT_OWNER_PID")
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "different-test-session")
    with pytest.raises(SlotError):
        c.absorb(1)
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == target
    assert c.inventory.lease(1)["state"] == "INTEGRATING"


def test_freshness_equivalent_ready_remote_advance_during_commit_tree_preserves_ready(
        slot_repo, tmp_path, monkeypatch):
    import scripts.lean_slots.controller as ctrl
    c, repo, wt, writer, base, ready, upstream = _equivalent_ready_fixture(
        slot_repo, tmp_path, monkeypatch)
    original_git = ctrl._git
    def race(path, *args, **kwargs):
        value = original_git(path, *args, **kwargs)
        if args and args[0] == "commit-tree":
            run(writer, "git", "commit", "--allow-empty", "-m", "new remote")
            run(writer, "git", "push", "origin", "HEAD:main")
        return value
    monkeypatch.setattr(ctrl, "_git", race)
    with pytest.raises(SlotError, match="actual remote moved"):
        c.absorb(1)
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == ready
    assert c.inventory.lease(1)["state"] == "READY_TO_ABSORB"
    assert c.inventory.lease(1).get("ready_reconciliation") is None


def test_freshness_equivalent_ready_remote_advance_after_plan_refuses_first_ref_move(
        slot_repo, tmp_path, monkeypatch):
    c, repo, wt, writer, base, ready, upstream = _equivalent_ready_fixture(
        slot_repo, tmp_path, monkeypatch)
    original_save = type(c.inventory).save_lease
    def raced(inventory, number, lease):
        original_save(inventory, number, lease)
        if lease.get("ready_reconciliation"):
            run(writer, "git", "commit", "--allow-empty", "-m", "new remote")
            run(writer, "git", "push", "origin", "HEAD:main")
    monkeypatch.setattr(type(c.inventory), "save_lease", raced)
    with pytest.raises(SlotError, match="actual remote moved"):
        c.absorb(1)
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == ready
    assert c.inventory.lease(1)["state"] == "INTEGRATING"
    assert c.inventory.lease(1)["ready_reconciliation"]["ready"] == ready


def _archive_ready_fixture(downstream_repo, tmp_path, monkeypatch, *, proof_path="proof.txt"):
    from scripts.lean_slots import freshness as f
    c, public, repo, wt = downstream_repo
    (repo / "experiments").mkdir()
    (repo / "experiments" / "old.txt").write_text("old archive")
    run(repo, "git", "add", "experiments")
    run(repo, "git", "commit", "-m", "existing experiment archive")
    pub_writer = _fresh_upstream(public.repo, tmp_path, "public")
    writer = _fresh_upstream(repo, tmp_path, "downstream")
    public.build()
    c.build()
    base = run(repo, "git", "rev-parse", "HEAD")
    monkeypatch.setattr(f, "managed", lambda _: True)
    c.acquire(1, client="codex", base_ref="main")
    c.prepare(1)
    target = wt[0] / proof_path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("reviewed proof candidate")
    run(wt[0], "git", "add", proof_path)
    run(wt[0], "git", "commit", "-m", "new proof")
    ready = c.ready(1)["ready_head"]
    return c, public, repo, wt, writer, pub_writer, base, ready


@pytest.mark.parametrize("downstream_repo", ["downstream", "private"], indirect=True)
def test_private_ready_archive_preserves_exact_deltas_and_both_parents(
        downstream_repo, tmp_path, monkeypatch):
    from scripts.lean_slots.freshness import _tree_delta
    c, public, repo, wt, writer, _, base, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch)
    upstream = _fresh_commit(writer, "experiments/new.json", "new archive")
    upstream = _fresh_commit(writer, "experiments/old.txt", "updated archive")
    result = c.absorb(1)
    target = result["integrated_head"]
    assert run(repo, "git", "show", "-s", "--format=%P", target).split() == [upstream, ready]
    assert _tree_delta(repo, ready, target) == _tree_delta(repo, base, upstream)
    assert _tree_delta(repo, upstream, target) == _tree_delta(repo, base, ready)
    assert run(repo, "git", "rev-parse", "HEAD") == target
    assert run(wt[0], "git", "rev-parse", "HEAD") == target
    assert not c._dirty(repo) and not c._dirty(wt[0])
    assert c.inventory.lease(1, required=False) is None
    assert c._matching_epoch(target)["epoch_id"] == result["epoch"]["epoch_id"]


@pytest.mark.parametrize("fault", [
    "outside", "pin", "controller", "same", "prefix", "prefix-reverse", "rename",
    "symlink", "control-file", "dirty-slot", "dirty-main", "wrong-owner", "peer", "heavy",
    "public-source", "public-ref-race", "remote-race", "ref-race", "other-ancestry",
])
@pytest.mark.parametrize("downstream_repo", ["private"], indirect=True)
def test_private_ready_archive_refuses_unsafe_inputs(downstream_repo, tmp_path, monkeypatch, fault):
    from scripts.lean_slots import freshness as f
    from scripts.lean_slots.state import heavy_lock
    import contextlib
    proof = {"same": "experiments/new.txt", "prefix": "experiments/new.txt/inside",
             "prefix-reverse": "experiments/new.txt"}.get(fault, "proof.txt")
    c, public, repo, wt, writer, pub_writer, base, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch, proof_path=proof)
    incoming = {"outside": "docs/notice.md", "pin": "lean/lean-toolchain",
                "controller": "scripts/lean_slots/override.py", "control-file": "experiments/.gitattributes",
                "prefix-reverse": "experiments/new.txt/inside"}.get(fault, "experiments/new.txt")
    race_injected = []
    if fault == "rename":
        run(writer, "git", "mv", "experiments/old.txt", "experiments/renamed.txt")
        run(writer, "git", "commit", "-m", "renamed archive")
        run(writer, "git", "push", "origin", "main")
    elif fault == "symlink":
        (writer / incoming).symlink_to("../lean/lean-toolchain")
        run(writer, "git", "add", incoming)
        run(writer, "git", "commit", "-m", "archive symlink")
        run(writer, "git", "push", "origin", "main")
    else:
        upstream = _fresh_commit(writer, incoming, "incoming")
    if fault == "dirty-slot":
        (wt[0] / "uncommitted.txt").write_text("preserve")
    elif fault == "dirty-main":
        (repo / "uncommitted.txt").write_text("preserve")
    elif fault == "wrong-owner":
        monkeypatch.delenv("LEAN_SLOT_OWNER_PID")
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "different-test-session")
    elif fault == "peer":
        public.acquire(2, client="codex", base_ref="main")
    elif fault == "public-source":
        _fresh_commit(pub_writer, "lean/Test.lean", "-- upstream public source")
    elif fault == "other-ancestry":
        run(writer, "git", "checkout", "--detach", base + "^")
        path = writer / "experiments" / "nonancestor.txt"
        path.parent.mkdir(exist_ok=True)
        path.write_text("not ancestor")
        run(writer, "git", "add", "experiments/nonancestor.txt")
        run(writer, "git", "commit", "-m", "divergent archive")
        divergent = run(writer, "git", "rev-parse", "HEAD")
        bare = tmp_path / "remote-fixtures" / "downstream.git"
        run(writer, "git", "push", "origin", "HEAD:refs/heads/nonancestor-fixture")
        run(tmp_path, "git", "--git-dir", str(bare), "update-ref", "refs/heads/main", divergent, upstream)
    elif fault in {"public-ref-race", "remote-race", "ref-race"}:
        original = f.absorption_snapshot
        def raced(controller):
            snapshot = original(controller)
            if fault == "public-ref-race":
                _fresh_commit(pub_writer, "lean/Test.lean", "-- later public source")
            else:
                _fresh_commit(writer, "experiments/later.txt", "later archive")
                if fault == "ref-race":
                    run(repo, "git", "fetch", "origin", "main")
            race_injected.append(fault)
            return snapshot
        monkeypatch.setattr(f, "absorption_snapshot", raced)
    ctx = heavy_lock() if fault == "heavy" else contextlib.nullcontext()
    race_error = {
        "remote-race": "actual remote moved",
        "public-ref-race": "actual remote moved",
        "ref-race": "primary/upstream moved after observation",
    }
    with ctx, pytest.raises(SlotError, match=race_error.get(fault)):
        c.absorb(1)
    if fault in race_error:
        assert race_injected == [fault]
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == ready
    assert c.inventory.lease(1)["state"] == "READY_TO_ABSORB"
    assert c.inventory.lease(1).get("ready_reconciliation") is None


@pytest.mark.parametrize(("downstream_repo", "phase"), [
    ("downstream", "slot-only"),
    ("private", "slot-only"),
    ("private", "primary"),
    ("private", "rewarm"),
    ("private", "remote-after-slot"),
    ("private", "peer-after-slot"),
    ("private", "corrupt-plan"),
    ("private", "foreign-owner"),
], indirect=["downstream_repo"])
def test_private_ready_archive_resumes_or_refuses_exact_interruption(
        downstream_repo, tmp_path, monkeypatch, phase):
    import scripts.lean_slots.controller as ctrl
    c, public, repo, wt, writer, pub_writer, base, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch)
    upstream = _fresh_commit(writer, "experiments/new.txt", "new archive")
    original_git, original_replace = ctrl._git, c._replace_lake
    def interrupted(path, *args, **kwargs):
        if args[:2] == ("merge", "--ff-only"):
            if path == wt[0] and phase in {"remote-after-slot", "peer-after-slot"}:
                result = original_git(path, *args, **kwargs)
                if phase == "remote-after-slot":
                    _fresh_commit(writer, "experiments/later.txt", "later")
                else:
                    _fresh_commit(pub_writer, "lean/Test.lean", "-- later source")
                return result
            if path == repo:
                if phase == "primary":
                    original_git(path, *args, **kwargs)
                if phase in {"slot-only", "primary", "corrupt-plan", "foreign-owner"}:
                    raise RuntimeError("interrupted")
        return original_git(path, *args, **kwargs)
    if phase == "rewarm":
        monkeypatch.setattr(c, "_replace_lake", lambda _: (_ for _ in ()).throw(RuntimeError("interrupted")))
    else:
        monkeypatch.setattr(ctrl, "_git", interrupted)
    with pytest.raises((RuntimeError, SlotError)):
        c.absorb(1)
    record = c.inventory.lease(1)["ready_reconciliation"]
    target = record["target"]
    assert record["ready"] == ready and record["upstream"] == upstream
    assert record["public_dependency_sha"] == run(public.repo, "git", "rev-parse", "HEAD")
    assert run(wt[0], "git", "rev-parse", "HEAD") == target
    expected_primary = target if phase in {"primary", "rewarm"} else base
    assert run(repo, "git", "rev-parse", "HEAD") == expected_primary
    monkeypatch.setattr(ctrl, "_git", original_git)
    monkeypatch.setattr(c, "_replace_lake", original_replace)
    if phase == "corrupt-plan":
        lease = c.inventory.lease(1)
        lease["ready_reconciliation"]["tree"] = "0" * 40
        c.inventory.save_lease(1, lease)
    elif phase == "foreign-owner":
        monkeypatch.delenv("LEAN_SLOT_OWNER_PID")
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "different-test-session")
    if phase in {"remote-after-slot", "peer-after-slot", "corrupt-plan", "foreign-owner"}:
        with pytest.raises(SlotError):
            c.absorb(1)
        assert run(repo, "git", "rev-parse", "HEAD") == expected_primary
        assert c.inventory.lease(1)["ready_reconciliation"]["target"] == target
    else:
        assert c.absorb(1)["integrated_head"] == target
        assert c.inventory.lease(1, required=False) is None


def test_private_ready_archive_remote_advance_during_plan_preserves_ready(
        downstream_repo, tmp_path, monkeypatch):
    import scripts.lean_slots.controller as ctrl
    c, public, repo, wt, writer, _, base, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch)
    _fresh_commit(writer, "experiments/new.txt", "new archive")
    original = ctrl._git
    def raced(path, *args, **kwargs):
        result = original(path, *args, **kwargs)
        if args and args[0] == "commit-tree":
            _fresh_commit(writer, "experiments/later.txt", "later")
        return result
    monkeypatch.setattr(ctrl, "_git", raced)
    with pytest.raises(SlotError):
        c.absorb(1)
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == ready
    assert c.inventory.lease(1).get("ready_reconciliation") is None


def test_private_ready_ordinary_path_has_no_new_remote_poll(
        downstream_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    c, _, repo, wt, _, _, _, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch)
    original = f._run
    def guard(command, **kwargs):
        assert command[:2] != ["git", "ls-remote"]
        assert command[:2] != ["git", "merge-tree"]
        return original(command, **kwargs)
    monkeypatch.setattr(f, "_run", guard)
    assert c.absorb(1)["integrated_head"] == ready

@pytest.mark.parametrize("role", ["downstream", "public"])
@pytest.mark.parametrize("downstream_repo", ["private"], indirect=True)
def test_private_ready_archive_remote_advance_after_plan_refuses_first_ref_move(
        downstream_repo, tmp_path, monkeypatch, role):
    c, _, repo, wt, writer, pub_writer, base, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch)
    _fresh_commit(writer, "experiments/new.txt", "new archive")
    original = type(c.inventory).save_lease
    def raced(inventory, number, lease):
        original(inventory, number, lease)
        if lease.get("ready_reconciliation"):
            if role == "public":
                _fresh_commit(pub_writer, "lean/Test.lean", "-- later")
            else:
                _fresh_commit(writer, "experiments/later.txt", "later")
    monkeypatch.setattr(type(c.inventory), "save_lease", raced)
    with pytest.raises(SlotError):
        c.absorb(1)
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == ready
    assert c.inventory.lease(1)["state"] == "INTEGRATING"
    assert c.inventory.lease(1)["ready_reconciliation"]["ready"] == ready


def test_private_ready_archive_rejects_merge_tree_missing_exact_delta(
        downstream_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    c, _, repo, wt, writer, _, base, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch)
    _fresh_commit(writer, "experiments/new.txt", "new archive")
    wrong_tree = run(wt[0], "git", "rev-parse", ready + "^{tree}")
    original = f._run
    def corrupt(command, **kwargs):
        if command[:2] == ["git", "merge-tree"]:
            return subprocess.CompletedProcess(command, 0, wrong_tree + "\n", "")
        return original(command, **kwargs)
    monkeypatch.setattr(f, "_run", corrupt)
    with pytest.raises(SlotError, match="preserve both exact deltas"):
        c.absorb(1)
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == ready
    assert c.inventory.lease(1).get("ready_reconciliation") is None


def test_private_ready_archive_preserves_exact_unusual_paths_and_modes(
        downstream_repo, tmp_path, monkeypatch):
    from scripts.lean_slots.freshness import _tree_delta
    c, _, repo, _, writer, _, base, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch)
    path = "experiments/odd\r\nname.txt"
    upstream = _fresh_commit(writer, path, "exact bytes")
    (writer / path).chmod(0o755)
    run(writer, "git", "add", path)
    run(writer, "git", "commit", "-m", "archive mode")
    run(writer, "git", "push", "origin", "main")
    upstream = run(writer, "git", "rev-parse", "HEAD")
    target = c.absorb(1)["integrated_head"]
    delta = _tree_delta(repo, ready, target)
    assert delta == _tree_delta(repo, base, upstream)
    assert delta[path.encode()].split()[1] == b"100755"

@pytest.mark.parametrize(("proof_path", "incoming"), [
    ("experiments/Report.txt", "experiments/report.txt"),
    ("experiments/café.txt", "experiments/café.txt"),
    ("proof.txt", "experiments/OLD.txt"),  # unchanged base alias
    ("experiments/R", "experiments/r/child.txt"),
    ("experiments/Folder/first.txt", "experiments/folder/second.txt"),
    ("proof.txt", "experiments/.GITATTRIBUTES"),
    ("proof.txt", "experiments/Sub/.GitIgnore"),
    ("proof.txt", "experiments/.GITMODULES"),
])
def test_private_ready_archive_refuses_portable_aliases(
        downstream_repo, tmp_path, monkeypatch, proof_path, incoming):
    c, _, repo, wt, writer, _, base, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch, proof_path=proof_path)
    # Insert the exact Git path using an index entry, so the test creates
    # the same tree even if native checkout is case/normalization insensitive.
    blob = run(writer, "git", "rev-parse", "HEAD:experiments/old.txt")
    run(writer, "git", "-c", "core.ignorecase=false", "-c", "core.precomposeunicode=false",
        "update-index", "--add", "--cacheinfo", f"100644,{blob},{incoming}")
    run(writer, "git", "commit", "-m", "exact portable alias test")
    run(writer, "git", "push", "origin", "main")
    with pytest.raises(SlotError, match="portable path collision|experiment-only regular"):
        c.absorb(1)
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == ready
    assert c.inventory.lease(1)["state"] == "READY_TO_ABSORB"
    assert c.inventory.lease(1).get("ready_reconciliation") is None


def test_private_ready_archive_refuses_invalid_utf8_path(
        downstream_repo, tmp_path, monkeypatch):
    c, _, repo, wt, writer, _, base, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch)
    blob = run(writer, "git", "rev-parse", "HEAD:experiments/old.txt")
    subprocess.run([b"git", b"update-index", b"--add", b"--cacheinfo",
                    b"100644," + blob.encode() + b",experiments/invalid-\xff"],
                   cwd=writer, check=True)
    run(writer, "git", "commit", "-m", "invalid UTF-8 test")
    run(writer, "git", "push", "origin", "main")
    # Existing upstream observation fails closed before the rare-path gate.
    with pytest.raises(SlotError, match="upstream main differs or is unknown"):
        c.absorb(1)
    # Independently exercise the full-tree check on the actual Git object.
    from scripts.lean_slots.freshness import _verify_portable_archive_tree
    with pytest.raises(SlotError, match="UTF-8 paths"):
        _verify_portable_archive_tree(writer, run(writer, "git", "rev-parse", "HEAD^{tree}"))
    assert run(repo, "git", "rev-parse", "HEAD") == base
    assert run(wt[0], "git", "rev-parse", "HEAD") == ready
    assert c.inventory.lease(1).get("ready_reconciliation") is None


def test_private_ready_archive_accepts_distinct_unicode_paths(
        downstream_repo, tmp_path, monkeypatch):
    from scripts.lean_slots.freshness import _tree_delta
    c, _, repo, _, writer, _, base, ready = _archive_ready_fixture(
        downstream_repo, tmp_path, monkeypatch, proof_path="experiments/Résumé.txt")
    upstream = _fresh_commit(writer, "experiments/café.txt", "distinct archive")
    target = c.absorb(1)["integrated_head"]
    assert _tree_delta(repo, ready, target) == _tree_delta(repo, base, upstream)
    assert _tree_delta(repo, upstream, target) == _tree_delta(repo, base, ready)


@pytest.mark.parametrize("downstream_repo", ["downstream", "private"], indirect=True)
def test_private_stale_peer_prepare_without_public_lease(downstream_repo, tmp_path, monkeypatch):
    c, public, repo, wt, _, _, old, pin = _stale_peer_fixture(
        downstream_repo, tmp_path, monkeypatch)
    assert c.status()["slots"][0]["paired_dependency_advisory"] == "preparable"
    calls = []
    original = Controller._replace_lake
    def clone(controller, number):
        calls.append((controller.inventory.repo_role, number))
        return original(controller, number)
    monkeypatch.setattr(Controller, "_replace_lake", clone)
    lease = c.acquire(1, client="codex", base_ref="main")
    assert lease["peer_prepare"]["old_head"] == old
    assert lease["repo_role"] == c.inventory.repo_role
    assert run(public.inventory.worktree(1), "git", "rev-parse", "HEAD") == old
    active = c.prepare(1)
    assert active["state"] == "ACTIVE" and "peer_prepare" not in active
    assert run(public.inventory.worktree(1), "git", "rev-parse", "HEAD") == pin
    assert run(public.repo, "git", "rev-parse", "HEAD") == pin
    assert (public.inventory.lean_root(1) / ".lake/build/artifact").read_text() == "built\n"
    assert calls == [("public", 1), (c.inventory.repo_role, 1)]
    c.release(1)
    assert c.status()["slots"][0]["paired_dependency_advisory"] == "pinned"
    calls.clear()
    c.acquire(1, client="codex", base_ref="main")
    c.prepare(1)
    assert calls == [(c.inventory.repo_role, 1)]


@pytest.mark.parametrize("fault", ["dirty", "divergent", "foreign-branch", "foreign-repo",
                                  "missing-cache", "epoch", "owner", "unpublished"])
@pytest.mark.parametrize("downstream_repo", ["private"], indirect=True)
def test_private_stale_peer_refuses_unqualified_acquire(
        downstream_repo, tmp_path, monkeypatch, fault):
    c, public, repo, wt, _, _, old, pin = _stale_peer_fixture(
        downstream_repo, tmp_path, monkeypatch)
    peer = public.inventory.worktree(1)
    if fault == "dirty":
        (peer / "protect.txt").write_text("preserve")
    elif fault == "divergent":
        commit(peer, "protect.txt", "preserve")
    elif fault == "foreign-branch":
        run(peer, "git", "checkout", "-b", "foreign")
    elif fault == "foreign-repo":
        peer.rename(peer.with_name(peer.name + "-preserved"))
        run(tmp_path, "git", "clone", "--branch", "worktree-wt1", str(public.repo), str(peer))
    elif fault == "missing-cache":
        shutil.rmtree(public.repo / "lean/.lake")
    elif fault == "epoch":
        from scripts.lean_slots import freshness
        monkeypatch.setattr(freshness, "_host_idle", lambda _: None)
        monkeypatch.setattr(freshness, "_port_open", lambda *_: False)
        public.inventory.epoch_path().unlink()
        # Ordinary freshness may legitimately rebuild a missing epoch.
        # Force a failed rebuild: admission must not normalize an unqualified peer.
        original = Controller._build_locked
        def fail_build(controller):
            if controller.inventory.repo_role == "public":
                raise SlotError("unqualified public epoch")
            return original(controller)
        monkeypatch.setattr(Controller, "_build_locked", fail_build)
    elif fault == "owner":
        public.acquire(1, client="codex", base_ref="main")
    elif fault == "unpublished":
        commit(public.repo, "new.txt", "unpublished")
        public.build()
        c.build()
    before = run(peer, "git", "rev-parse", "HEAD")
    if fault != "owner":
        assert c.status()["slots"][0]["paired_dependency_advisory"] == "unavailable"
    with pytest.raises(SlotError, match="unqualified public epoch" if fault == "epoch" else None):
        c.acquire(1, client="codex", base_ref="main")
    assert run(peer, "git", "rev-parse", "HEAD") == before
    if fault != "owner":
        assert c.inventory.lease(1, required=False) is None


@pytest.mark.parametrize("fault", ["changed-peer", "dirty-peer", "changed-epoch",
                                  "remote", "clone", "private-clone", "foreign-owner",
                                  "contention", "cancel"])
@pytest.mark.parametrize("downstream_repo", ["private"], indirect=True)
def test_private_stale_peer_prepare_fail_closed(
        downstream_repo, tmp_path, monkeypatch, fault):
    c, public, repo, wt, _, pub_writer, old, pin = _stale_peer_fixture(
        downstream_repo, tmp_path, monkeypatch)
    c.acquire(1, client="codex", base_ref="main")
    peer = public.inventory.worktree(1)
    if fault == "changed-peer":
        run(peer, "git", "merge", "--ff-only", pin)
    elif fault == "dirty-peer":
        (peer / "protect.txt").write_text("preserve")
    elif fault == "changed-epoch":
        path = public.inventory.epoch_path()
        epoch = read_json(path)
        epoch["epoch_id"] = "different-epoch"
        path.write_text(json.dumps(epoch))
    elif fault == "remote":
        _fresh_commit(pub_writer, "new.txt", "later upstream")
    elif fault in {"clone", "private-clone"}:
        original = Controller._replace_lake
        def failed(controller, number):
            if controller.inventory.repo_role == ("public" if fault == "clone" else c.inventory.repo_role):
                raise SlotError("simulated cache-copy failure")
            return original(controller, number)
        monkeypatch.setattr(Controller, "_replace_lake", failed)
    elif fault == "foreign-owner":
        monkeypatch.delenv("LEAN_SLOT_OWNER_PID")
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "foreign")
    elif fault == "contention":
        lock = c.inventory.state_root / "locks/supervisor.lock"
        lock.mkdir(parents=True)
        with pytest.raises(DirectoryLockBusy):
            c.prepare(1)
        assert c.inventory.lease(1)["state"] == "ACQUIRED"
        lock.rmdir()
        assert c.prepare(1)["state"] == "ACTIVE"
        return
    elif fault == "cancel":
        c.release(1)
        assert c.inventory.lease(1, required=False) is None
        assert run(peer, "git", "rev-parse", "HEAD") == old
        return
    with pytest.raises(SlotError):
        c.prepare(1)
    assert c.inventory.lease(1)["state"] == (
        "QUARANTINED" if fault in {"clone", "private-clone"} else "ACQUIRED")
    assert run(peer, "git", "rev-parse", "HEAD") == (
        pin if fault in {"changed-peer", "private-clone"} else old)


@pytest.mark.parametrize("fail", [False, True])
@pytest.mark.parametrize("downstream_repo", ["downstream", "private"], indirect=True)
def test_private_stale_peer_backend_activation_only_private(
        downstream_repo, tmp_path, monkeypatch, fail):
    c, public, repo, wt, _, _, old, pin = _stale_peer_fixture(
        downstream_repo, tmp_path, monkeypatch)
    c.acquire(1, client="codex", base_ref="main")
    monkeypatch.delenv("LEAN_SLOT_SKIP_SUPERVISOR")
    running = set()
    starts = []
    monkeypatch.setattr(Supervisor, "_running",
                        lambda self, kind, n: (self.inventory.repo_role, kind) in running)
    monkeypatch.setattr(Supervisor, "process_state",
                        lambda self, kind, n: "running" if (self.inventory.repo_role, kind) in running else "down")
    monkeypatch.setattr(Supervisor, "_assert_backend_owned_or_stopped", lambda self, n: None)
    monkeypatch.setattr(Supervisor, "_start_proxy_unlocked", lambda self, n: None)
    def start(self, number):
        starts.append(self.inventory.repo_role)
        running.add((self.inventory.repo_role, "backend"))
    monkeypatch.setattr(Supervisor, "_start_backend_unlocked", start)
    monkeypatch.setattr(Supervisor, "_stop_backend_unlocked",
                        lambda self, n: running.discard((self.inventory.repo_role, "backend")))
    def healthy(self, number):
        if fail:
            raise SlotError("private backend probe failed")
    monkeypatch.setattr(Supervisor, "assert_healthy", healthy)
    if fail:
        with pytest.raises(SlotError, match="private backend probe failed"):
            c.prepare(1)
        assert c.inventory.lease(1)["state"] == "QUARANTINED"
        assert not running
    else:
        assert c.prepare(1)["state"] == "ACTIVE"
    assert starts == [c.inventory.repo_role]
    assert run(public.inventory.worktree(1), "git", "rev-parse", "HEAD") == pin


@pytest.mark.parametrize("downstream_repo", ["downstream", "private"], indirect=True)
def test_private_stale_peer_running_backend_not_advisable(
        downstream_repo, tmp_path, monkeypatch):
    c, public, _, _, _, _, old, _ = _stale_peer_fixture(
        downstream_repo, tmp_path, monkeypatch)
    monkeypatch.delenv("LEAN_SLOT_SKIP_SUPERVISOR")
    monkeypatch.setattr(Supervisor, "_assert_backend_owned_or_stopped", lambda self, n: None)
    monkeypatch.setattr(Supervisor, "process_state", lambda self, kind, n: "running")
    assert c.status()["slots"][0]["paired_dependency_advisory"] == "unavailable"
    with pytest.raises(SlotError, match="backend must already be idle"):
        c.acquire(1, client="codex", base_ref="main")
    assert run(public.inventory.worktree(1), "git", "rev-parse", "HEAD") == old
    assert c.inventory.lease(1, required=False) is None


@pytest.mark.parametrize(("downstream_repo", "fault"), [
    ("downstream", "untouched"),
    ("private", "untouched"),
    ("private", "dirty-peer"),
    ("private", "changed-peer"),
    ("private", "preparing"),
    ("private", "quarantined"),
], indirect=["downstream_repo"])
def test_private_stale_peer_dead_owner_reclaim(
        downstream_repo, tmp_path, monkeypatch, fault):
    c, public, _, _, _, _, old, pin = _stale_peer_fixture(
        downstream_repo, tmp_path, monkeypatch)
    owner = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"])
    try:
        monkeypatch.setenv("LEAN_SLOT_OWNER_PID", str(owner.pid))
        lease = c.acquire(1, client="codex", base_ref="main")
        # Existing live-owner rule remains mandatory.
        with pytest.raises(SlotError, match="still alive"):
            c.reclaim(1)
        assert c.inventory.lease(1)["state"] == "ACQUIRED"
    finally:
        owner.terminate()
        owner.wait(timeout=10)
    monkeypatch.setenv("LEAN_SLOT_OWNER_PID", str(os.getpid()))
    peer = public.inventory.worktree(1)
    if fault == "dirty-peer":
        (peer / "protect.txt").write_text("preserved")
    elif fault == "changed-peer":
        run(peer, "git", "merge", "--ff-only", pin)
    elif fault in {"preparing", "quarantined"}:
        lease["state"] = fault.upper()
        c.inventory.save_lease(1, lease)
    if fault == "untouched":
        c.reclaim(1)
        assert c.inventory.lease(1, required=False) is None
        assert run(peer, "git", "rev-parse", "HEAD") == old
    else:
        with pytest.raises(SlotError):
            c.reclaim(1)
        assert c.inventory.lease(1)["state"] == "QUARANTINED"
        assert run(peer, "git", "rev-parse", "HEAD") == (
            pin if fault == "changed-peer" else old)


@pytest.mark.parametrize("downstream_repo", ["downstream", "private"], indirect=True)
def test_private_stale_peer_status_does_not_create_missing_runtime(
        downstream_repo, tmp_path, monkeypatch, capsys):
    from scripts.lean_slots.cli import main
    c, _, _, _, _, _, _, _ = _stale_peer_fixture(
        downstream_repo, tmp_path, monkeypatch)
    root = c.inventory.state_root
    root.rename(root.with_name("preserved-runtime"))
    value = Controller(c.inventory, create_state=False).status()
    assert all(slot["paired_dependency_advisory"] == "unavailable" for slot in value["slots"])
    assert not root.exists()
    assert main(["--inventory", str(c.inventory.source), "status", "--json"]) == 0
    value = json.loads(capsys.readouterr().out)
    assert all(slot["paired_dependency_advisory"] == "unavailable" for slot in value["slots"])
    assert not root.exists()


@pytest.mark.parametrize("fault", ["unknown-role", "primary-role", "missing-pair", "ambiguous"])
def test_paired_roles_reject_invalid_or_ambiguous_inventory(downstream_repo, fault):
    from scripts.lean_slots.freshness import _controllers
    c, public, _, _ = downstream_repo
    raw = dict(c.inventory.raw)
    if fault == "unknown-role":
        raw["repo_role"] = "other"
    elif fault == "primary-role":
        raw["repo_role"] = "public"
    elif fault == "missing-pair":
        raw.pop("paired_dependency")
    else:
        raw["repo_role"] = "private"
        (c.inventory.source.parent / "lean-slots.private.json").write_text(json.dumps(raw))
    if fault != "ambiguous":
        c.inventory.source.write_text(json.dumps(raw))
        changed = Controller(Inventory.load(c.inventory.source), create_state=False)
        with pytest.raises(SlotError):
            _controllers(changed, create_state=False)
    if fault != "missing-pair":
        with pytest.raises(SlotError):
            _controllers(public, create_state=False)
    assert c.inventory.lease(1, required=False) is None


@pytest.mark.parametrize("role", ["downstream", "private"])
def test_actual_registry_preserves_exact_overlay_role(tmp_path, role):
    from scripts.lean_slots.freshness import _controllers
    public, downstream, registry = _actual_paired_wrapper(tmp_path, role)
    c = Controller(Inventory.load(public / "config/lean-slots.public.json"), create_state=False)
    peer = Controller(Inventory.load(downstream / f"config/lean-slots.{role}.json"), create_state=False)
    for current in (c, peer):
        controllers = _controllers(current, create_state=False)
        assert [item.inventory.repo_role for item in controllers] == ["public", role]
        assert controllers[1].inventory.epoch_path().name == f"{role}.json"
    (registry / f"{role}-primary.json").unlink()
    with pytest.raises(SlotError, match="markers"):
        _controllers(c, create_state=False)


@pytest.mark.parametrize("mismatch", ["root", "toolchain", "missing", "backup"])
def test_freshness_actual_wrapper_refuses_mismatched_paired_selection(tmp_path, mismatch):
    public, downstream, registry = _actual_paired_wrapper(tmp_path)
    marker = registry / "downstream-primary.json"
    if mismatch == "root":
        marker.write_text(json.dumps({**read_json(marker), "coordinator": "other"}))
    elif mismatch == "toolchain":
        (downstream / "lean/lean-toolchain").write_text("leanprover/lean4:v4.32.0\n")
    elif mismatch == "backup":
        downstream.rename(downstream.with_name("Backup"))
    else:
        marker.unlink()
    result = subprocess.run([str(public / ".venv/bin/python"), "scripts/slotctl.py", "freshness", "--refresh"],
                            cwd=public, capture_output=True, text=True,
                            env={k: v for k, v in os.environ.items() if not k.startswith("LEAN_SLOT_")})
    assert result.returncode == 2
    assert "coordinator" in result.stderr
    assert "Traceback" not in result.stderr
    assert not (public.parent / ".lean-slots/freshness.json").exists()


def test_freshness_actual_wrapper_generates_single_periodic_job_without_install(tmp_path):
    import plistlib
    public, _, _ = _actual_paired_wrapper(tmp_path)
    result = subprocess.run([str(public / ".venv/bin/python"), "scripts/slotctl.py", "freshness", "--launch-agent"],
                            cwd=public, capture_output=True, text=True,
                            env={k: v for k, v in os.environ.items() if not k.startswith("LEAN_SLOT_")})
    assert result.returncode == 0, result.stderr
    job = plistlib.loads(result.stdout.encode())
    assert job["StartInterval"] == 600 and job["RunAtLoad"]
    assert job["ProgramArguments"][-3:] == ["freshness", "--refresh", "--quiet"]
    assert job["WorkingDirectory"] == str(public.resolve())
    assert not (public.parent / ".lean-slots/freshness.json").exists()


def test_freshness_absorb_rechecks_fetched_target_after_observation(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    c, repo, worktrees = slot_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    c.build()
    old = run(repo, "git", "rev-parse", "HEAD")
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    c.acquire(1, client="codex", base_ref="main")
    c.prepare(1)
    (worktrees[0] / "proof.txt").write_text("candidate")
    run(worktrees[0], "git", "add", "proof.txt")
    run(worktrees[0], "git", "commit", "-m", "new proof")
    ready = c.ready(1)
    original = f.absorption_snapshot

    def changed(controller):
        snapshot = original(controller)
        _fresh_commit(writer, "docs/incoming.md", "incoming")
        run(repo, "git", "fetch", "origin", "main")
        return snapshot

    monkeypatch.setattr(f, "absorption_snapshot", changed)
    with pytest.raises(SlotError, match="moved after observation"):
        c.absorb(1)
    assert c.inventory.lease(1)["state"] == "READY_TO_ABSORB"
    assert c.inventory.lease(1)["ready_head"] == ready["ready_head"]
    assert run(repo, "git", "rev-parse", "HEAD") == old


def test_freshness_offline_retry_coalesces_unknown_not_known(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    c, repo, _ = slot_repo
    _fresh_upstream(repo, tmp_path, "public")
    c.build()
    run(repo, "git", "remote", "set-url", "origin", str(tmp_path / "missing.git"))
    calls = []
    original = f._run

    def counted(command, **kwargs):
        if command[:2] == ["git", "fetch"]:
            calls.append(command)
        return original(command, **kwargs)

    monkeypatch.setattr(f, "_run", counted)
    first = f.check(c, refresh=True, force_fetch=True)
    second = f.check(Controller(c.inventory), refresh=True)
    assert first["disposition"] == second["disposition"] == "blocked"
    assert second["repositories"][0]["upstream_status"] == "unknown"
    assert second["repositories"][0]["upstream_sha"] is None
    assert len(calls) == 1


def test_freshness_private_admission_rechecks_observed_public_ref(downstream_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    downstream, public, downstream_repo_path, _ = downstream_repo
    pub_writer = _fresh_upstream(public.repo, tmp_path, "public")
    _fresh_upstream(downstream_repo_path, tmp_path, "downstream")
    public.build()
    downstream.build()
    old_public = run(public.repo, "git", "rev-parse", "HEAD")
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    original = f.admission_snapshot

    def observed_then_advanced(controller, *, allow_pinned):
        snapshot = original(controller, allow_pinned=allow_pinned)
        assert {r["repo_role"] for r in snapshot["observed_repositories"]} == {"public", "downstream"}
        _fresh_commit(pub_writer, "lean/Test.lean", "-- incoming public input\n")
        run(public.repo, "git", "fetch", "origin", "main")
        assert run(public.repo, "git", "rev-parse", "HEAD") == old_public
        return snapshot

    monkeypatch.setattr(f, "admission_snapshot", observed_then_advanced)
    with pytest.raises(SlotError, match="paired primary/epoch/upstream changed"):
        downstream.acquire(1, client="codex", base_ref="main")
    assert downstream.inventory.lease(1, required=False) is None
    assert run(public.repo, "git", "rev-parse", "HEAD") == old_public


def test_freshness_two_ready_parallel_slots_absorb_ahead_only_then_publish(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    c, repo, worktrees = slot_repo
    _fresh_upstream(repo, tmp_path, "public")
    c.build()
    remote = run(repo, "git", "rev-parse", "origin/main")
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    for number in (1, 2):
        c.acquire(number, client="codex", base_ref="main")
        c.prepare(number)
        file = worktrees[number - 1] / f"proof-{number}.txt"
        file.write_text(f"proof {number}")
        run(worktrees[number - 1], "git", "add", file.name)
        run(worktrees[number - 1], "git", "commit", "-m", f"proof {number}")
        c.ready(number, local_integration=True)
    c.absorb(1)
    assert run(repo, "git", "rev-parse", "origin/main") == remote
    c.absorb(2)
    assert c.inventory.lease(1, required=False) is None
    assert c.inventory.lease(2, required=False) is None
    assert (repo / "proof-1.txt").read_text() == "proof 1"
    assert (repo / "proof-2.txt").read_text() == "proof 2"
    assert run(repo, "git", "rev-parse", "origin/main") == remote
    blocked = f.check(c, refresh=True)
    assert blocked["disposition"] == "blocked"
    assert "await authorized publication" in blocked["reason"]
    with pytest.raises(SlotError, match="await authorized publication"):
        c.acquire(3, client="codex", base_ref="main")
    pinned = c.acquire(3, client="codex", base_ref="main", allow_pinned=True)
    assert pinned["freshness_admission"]["disposition"] == "explicit-pinned"
    assert pinned["freshness_admission"]["upstream_sha"] is None
    c.release(3)
    run(repo, "git", "push", "origin", "main")  # fixture's authorized publication
    admitted = c.acquire(3, client="codex", base_ref="main")
    assert admitted["freshness_admission"]["disposition"] == "current"
    c.release(3)


def test_freshness_current_publication_excludes_other_observation(slot_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    c, repo, _ = slot_repo
    _fresh_upstream(repo, tmp_path, "public")
    c.build()
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    original = f.verify_admission

    def concurrent_observer(controller, snapshot, **kwargs):
        result = f.check(Controller(c.inventory), refresh=False, force_fetch=True)
        assert result["disposition"] == "deferred" and result["repositories"] == []
        return original(controller, snapshot, **kwargs)

    monkeypatch.setattr(f, "verify_admission", concurrent_observer)
    lease = c.acquire(1, client="codex", base_ref="main")
    assert lease["freshness_admission"]["disposition"] == "current"
    c.release(1)


# Cross-checkout heavy admission: real command entrypoints and subprocesses,
# with only the machine lock location redirected into each disposable test.
def _heavy_entry(entry, lock, *args):
    boot = (
        "import sys, runpy; from pathlib import Path; "
        "entry, lock, *args = sys.argv[1:]; "
        "sys.path.insert(0, str(Path(entry).parent)); "
        "from lean_slots import state; state.heavy_lock_path=lambda: Path(lock); "
        "sys.argv=[entry,*args]; runpy.run_path(entry,run_name='__main__')"
    )
    return [sys.executable, "-c", boot, str(entry), str(lock), *map(str, args)]


def _wait_file(path, owner=None):
    import time
    until = time.monotonic() + 10
    while not path.exists():
        if (owner is not None and owner.poll() is not None) or time.monotonic() > until:
            pytest.fail(f"fake heavy command did not reach {path}")
        time.sleep(.02)


def test_machine_heavy_cross_clone_entrypoints_and_ordinary_worker(slot_repo, tmp_path, monkeypatch):
    import shutil
    from scripts.lean_slots.state import heavy_lock_path

    c, repo, worktrees = slot_repo
    scripts = Path(__file__).resolve().parents[1] / "scripts"
    lock = heavy_lock_path()
    c.build()
    prepare(c, 1)
    _fresh_upstream(repo, tmp_path, "normal-worker")
    # Two real independent Git clone and project-state roots, not aliases of
    # the active worker inventory. Give the first build a deterministic barrier.
    starts, release = [], tmp_path / "finish"
    calls = []
    for n in (1, 2):
        root = tmp_path / f"clone-{n}"
        root.mkdir()
        clone = root / "primary"
        run(root, "git", "clone", str(repo), str(clone))
        run(clone, "git", "config", "user.name", "Fixture")
        run(clone, "git", "config", "user.email", "fixture@example.invalid")
        inv = clone / "config/lean-slots.public.json"
        raw = json.loads(inv.read_text())
        start = root / "started"
        starts.append(start)
        code = (
            "from pathlib import Path; import sys,time; "
            "Path(sys.argv[1]).write_text('started'); "
            "end=time.monotonic()+15\n"
            "while not Path(sys.argv[2]).exists() and time.monotonic()<end: time.sleep(.02)\n"
            "sys.exit(0 if Path(sys.argv[2]).exists() else 7)"
        )
        raw["build"]["command"] = [sys.executable, "-c", code, str(start), str(release)]
        inv.write_text(json.dumps(raw))
        # Each process enters through its own clone's copy of the controller.
        shutil.copytree(scripts / "lean_slots", clone / "scripts/lean_slots",
                        ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copyfile(scripts / "slotctl.py", clone / "scripts/slotctl.py")
        run(clone, "git", "add", str(inv), "scripts")
        run(clone, "git", "commit", "-m", "fake build")
        env = dict(os.environ, LEAN_SLOT_STATE_DIR=str(root / "state"),
                   PYTHONDONTWRITEBYTECODE="1")
        calls.append((_heavy_entry(clone / "scripts/slotctl.py", lock, "--inventory", inv, "build"), env, clone))
    cmd, env, clone = calls[0]
    with subprocess.Popen(cmd, env=env, cwd=clone, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True) as owner:
        try:
            _wait_file(starts[0], owner)
            cmd2, env2, clone2 = calls[1]
            denied = subprocess.run(cmd2, env=env2, cwd=clone2, capture_output=True,
                                    text=True, timeout=5)
            assert denied.returncode == 2 and "machine-local heavy Lean operation" in denied.stderr
            assert not starts[1].exists()
            assert not (Path(env2["LEAN_SLOT_STATE_DIR"]) / "epochs/public.json").exists()
            # A current observation, ordinary acquisition, heartbeat and read-
            # only MCP authorization do not wait on cross-clone admission.
            from scripts.lean_slots import freshness
            # Exercise full managed-epoch admission as the existing fixture
            # does, without installing a live workspace marker or supervisor.
            monkeypatch.setattr(freshness, "managed", lambda _: True)
            assert freshness.check(c, refresh=True, force_fetch=True)["disposition"] == "current"
            c.heartbeat(1)
            admitted = c.acquire(2, client="codex", base_ref="main")
            assert admitted["freshness_admission"]["disposition"] == "current"
            LeaseGate(c.inventory, 1).authorize(
                "codex", None, b'{"method":"tools/call","params":{"name":"lean_hover_info"}}')
            before = c.inventory.lease_path(2).read_bytes()
            with pytest.raises(DirectoryLockBusy, match="remains ACQUIRED"):
                c.prepare(2)
            assert c.inventory.lease_path(2).read_bytes() == before
            assert not (worktrees[1] / "lean/.lake").exists()
            commit(worktrees[0], "candidate.txt", "candidate\n")
            c.ready(1)
            ready = c.inventory.lease_path(1).read_bytes()
            head = run(repo, "git", "rev-parse", "HEAD")
            epoch = c.inventory.epoch_path().read_bytes()
            # A live peer prevents local integration before build admission.
            with pytest.raises(SlotError, match="absorb would invalidate wt2"):
                c.absorb(1)
            assert c.inventory.lease_path(2).read_bytes() == before
            assert c.inventory.lease_path(1).read_bytes() == ready
            c.release(2)
            with pytest.raises(DirectoryLockBusy, match="machine-local heavy"):
                c.absorb(1)
            assert c.inventory.lease_path(1).read_bytes() == ready
            assert run(repo, "git", "rev-parse", "HEAD") == head
            assert c.inventory.epoch_path().read_bytes() == epoch
            assert not (repo / "candidate.txt").exists()
            # The raw wrapper and actual extraction entrypoint also fail closed.
            marker = tmp_path / "raw"
            raw = _heavy_entry(scripts / "lean_heavy.py", lock, "--", sys.executable,
                               "-c", f"from pathlib import Path; Path({str(marker)!r}).touch()")
            assert subprocess.run(raw, capture_output=True, timeout=5).returncode == 2
            assert not marker.exists()
            extraction = tmp_path / "extract"
            shutil.copytree(scripts / "lean_slots", extraction / "scripts/lean_slots")
            for name in ("extract_lean_deps.py", "lean_dep_store.py", "harness_lock.py"):
                shutil.copyfile(scripts / name, extraction / "scripts" / name)
            (extraction / "lean").mkdir()
            extract_marker = tmp_path / "lake-ran"
            bin_dir = extraction / "bin"
            bin_dir.mkdir()
            fake = bin_dir / "lake"
            fake.write_text(f"#!/bin/sh\ntouch '{extract_marker}'\nprintf '%s' '[{{\"name\":\"T\",\"module\":\"T\",\"kind\":\"theorem\"}}]'\n")
            fake.chmod(0o755)
            extract_env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ["PATH"])
            extract_cmd = _heavy_entry(extraction / "scripts/extract_lean_deps.py", lock, "--repair")
            denied = subprocess.run(extract_cmd, env=extract_env, capture_output=True,
                                    text=True, timeout=5)
            assert denied.returncode != 0 and "machine-local heavy" in denied.stderr
            assert not extract_marker.exists()
        finally:
            release.touch()
        assert owner.communicate(timeout=10)[0] and owner.returncode == 0
    assert not lock.exists()
    assert subprocess.run(cmd2, env=env2, cwd=clone2, capture_output=True, timeout=5).returncode == 0
    assert starts[1].exists()
    assert subprocess.run(raw, capture_output=True, timeout=5).returncode == 0 and marker.exists()
    done = subprocess.run(extract_cmd, env=extract_env, capture_output=True, text=True, timeout=5)
    assert done.returncode == 0, done.stderr
    assert extract_marker.exists()
    c.absorb(1)  # nested authoritative build uses the already held admission.
    assert (repo / "candidate.txt").exists()
    assert not lock.exists()


@pytest.mark.parametrize("parent_signal", ["SIGTERM", "SIGKILL"])
def test_machine_heavy_crash_foreign_and_signal_fail_closed(tmp_path, monkeypatch, parent_signal):
    from scripts.lean_slots.state import heavy_lock
    scripts = Path(__file__).resolve().parents[1] / "scripts"
    lock = tmp_path / "heavy.lock"
    monkeypatch.setattr("scripts.lean_slots.state.heavy_lock_path", lambda: lock)
    target = tmp_path / "foreign"
    target.mkdir()
    (target / "owner.json").write_text("unchanged")
    lock.symlink_to(target, target_is_directory=True)
    with pytest.raises(SlotError, match="invalid"):
        with heavy_lock():
            pytest.fail("symlink admitted")
    assert lock.is_symlink() and (target / "owner.json").read_text() == "unchanged"
    lock.unlink()
    lock.mkdir()
    os.mkfifo(lock / "owner.json")
    with pytest.raises(DirectoryLockBusy, match="unknown"):
        with heavy_lock():
            pytest.fail("foreign owner FIFO admitted")
    (lock / "owner.json").unlink()
    lock.rmdir()
    # Actual interruption of a foreground child leaves admission even though
    # its parent returns nonzero. No contender may silently reclaim it.
    child = "import os,signal; os.kill(os.getpid(),signal.SIGKILL)"
    raw = _heavy_entry(scripts / "lean_heavy.py", lock, "--", sys.executable, "-c", child)
    assert subprocess.run(raw, capture_output=True, timeout=5).returncode == 2
    metadata = (lock / "owner.json").read_bytes()
    with pytest.raises(DirectoryLockBusy):
        with heavy_lock():
            pytest.fail("crash admission stolen")
    assert (lock / "owner.json").read_bytes() == metadata
    # Test owns both processes and has observed exit, so simulate operator recovery.
    (lock / "owner.json").unlink()
    lock.rmdir()
    with heavy_lock():
        pass
    assert not lock.exists()

    # A conventional translated signal exit is conservative even without a
    # known surviving descendant; it must not be treated like ordinary exit 7.
    translated = _heavy_entry(scripts / "lean_heavy.py", lock, "--", sys.executable,
                              "-c", "raise SystemExit(143)")
    denied = subprocess.run(translated, capture_output=True, text=True, timeout=5)
    assert denied.returncode == 2 and "signal status 143" in denied.stderr
    assert (lock / "owner.json").is_file()
    (lock / "owner.json").unlink()
    lock.rmdir()

    # Kill the actual wrapper, not the child. The child remains alive and
    # keeps doing work until we release the fixture's gate.
    release = tmp_path / "release-child"
    started = tmp_path / "child-pid"
    done = tmp_path / "child-done"
    code = ("import os,sys,time; from pathlib import Path; "
            "Path(sys.argv[1]).write_text(str(os.getpid())); "
            "end=time.monotonic()+10\n"
            "while not Path(sys.argv[2]).exists() and time.monotonic()<end: time.sleep(.02)\n"
            "Path(sys.argv[3]).touch()")
    command = _heavy_entry(scripts / "lean_heavy.py", lock, "--", sys.executable,
                           "-c", code, started, release, done)
    with subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) as parent:
        try:
            _wait_file(started, parent)
            metadata = (lock / "owner.json").read_bytes()
            import signal
            parent.send_signal(getattr(signal, parent_signal))
            assert parent.wait(timeout=5) < 0
            assert not done.exists()
            denied = subprocess.run(raw, capture_output=True, text=True, timeout=5)
            assert denied.returncode == 2 and "machine-local heavy" in denied.stderr
            assert (lock / "owner.json").read_bytes() == metadata
        finally:
            release.touch()
        _wait_file(done)
    # Wait for the sole orphaned child to exit (a zombie is no longer running).
    import time
    until = time.monotonic() + 5
    while True:
        child_status = subprocess.run(["ps", "-o", "stat=", "-p", started.read_text()],
                                      capture_output=True, text=True).stdout.strip()
        if not child_status or child_status.startswith("Z"):
            break
        assert time.monotonic() < until, child_status
        time.sleep(.02)
    (lock / "owner.json").unlink()
    lock.rmdir()


def test_machine_heavy_paired_refresh_busy_then_one_admission(downstream_repo, tmp_path, monkeypatch):
    from scripts.lean_slots.freshness import check
    from scripts.lean_slots.state import heavy_lock, heavy_lock_path

    private, public, private_repo, _ = downstream_repo
    writer = _fresh_upstream(public.repo, tmp_path, "heavy-public")
    _fresh_upstream(private_repo, tmp_path, "heavy-downstream")
    public.build()
    private.build()
    old = run(public.repo, "git", "rev-parse", "HEAD")
    old_epoch = public.inventory.epoch_path().read_bytes()
    _fresh_commit(writer, "lean/Test.lean", "-- new public\n")
    with heavy_lock():
        deferred = check(private, refresh=True, force_fetch=True)
        assert deferred["disposition"] == "deferred" and not deferred["builds"]
        assert run(public.repo, "git", "rev-parse", "HEAD") == old
        assert public.inventory.epoch_path().read_bytes() == old_epoch
    receipts = []
    # Observe real entry count, not just same PID/time metadata (which could
    # be identical after a rapid release/re-acquire).
    from scripts.lean_slots import state
    from contextlib import contextmanager
    actual_lock = state.directory_lock
    admissions = []
    @contextmanager
    def counted(path, **kwargs):
        if path == heavy_lock_path():
            admissions.append(path)
        with actual_lock(path, **kwargs):
            yield
    monkeypatch.setattr(state, "directory_lock", counted)
    build = Controller._build_locked
    def record(controller):
        receipts.append((controller.inventory.repo_role, (heavy_lock_path() / "owner.json").read_bytes()))
        return build(controller)
    monkeypatch.setattr(Controller, "_build_locked", record)
    result = check(private, refresh=True, force_fetch=True)
    assert result["disposition"] == "refreshed"
    assert [role for role, _ in receipts] == ["public", "downstream"]
    assert receipts[0][1] == receipts[1][1]
    assert len(admissions) == 1
    assert not heavy_lock_path().exists()


@pytest.mark.parametrize("entry,status", [
    ("raw", 143), ("build", 143), ("extract", 143), ("raw", 0), ("raw", 7),
])
def test_machine_heavy_leader_exit_with_surviving_grandchild(slot_repo, tmp_path, entry, status):
    """Real translated SIGTERM/ordinary exits must not free the cross-clone lock."""
    import shutil
    import signal
    import time
    from scripts.lean_slots.state import heavy_lock_path

    _, repo, _ = slot_repo
    scripts = Path(__file__).resolve().parents[1] / "scripts"
    lock = heavy_lock_path()
    leader_pid = tmp_path / "leader-pid"
    child_pid = tmp_path / "grandchild-pid"
    exit_leader = tmp_path / "exit-leader"
    release = tmp_path / "release-grandchild"
    done = tmp_path / "grandchild-done"
    started_second = tmp_path / "second-ran"
    child_code = (
        "import os,sys,time; from pathlib import Path; "
        "Path(sys.argv[1]).write_text(str(os.getpid())); "
        "end=time.monotonic()+15\n"
        "while not Path(sys.argv[2]).exists() and time.monotonic()<end: time.sleep(.02)\n"
        "Path(sys.argv[3]).touch()"
    )
    leader = tmp_path / "leader.py"
    leader.write_text(
        "import os, signal, subprocess, sys, time\n"
        "from pathlib import Path\n"
        f"signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))\n"
        f"subprocess.Popen([sys.executable, '-c', {child_code!r}, "
        f"{str(child_pid)!r}, {str(release)!r}, {str(done)!r}])\n"
        f"Path({str(leader_pid)!r}).write_text(str(os.getpid()))\n"
        "end=time.monotonic()+15\n"
        f"while not Path({str(exit_leader)!r}).exists() and time.monotonic()<end: time.sleep(.02)\n"
        f"sys.exit({status})\n"
    )
    envs, clones, invs = [], [], []
    for n in (1, 2):
        root = tmp_path / f"lifetime-clone-{n}"
        root.mkdir()
        clone = root / "primary"
        run(root, "git", "clone", str(repo), str(clone))
        run(clone, "git", "config", "user.name", "Fixture")
        run(clone, "git", "config", "user.email", "fixture@example.invalid")
        inv = clone / "config/lean-slots.public.json"
        raw = json.loads(inv.read_text())
        raw["build"]["command"] = ([sys.executable, str(leader)] if n == 1 else
            [sys.executable, "-c", f"from pathlib import Path; Path({str(started_second)!r}).touch()"])
        inv.write_text(json.dumps(raw))
        shutil.copytree(scripts / "lean_slots", clone / "scripts/lean_slots",
                        ignore=shutil.ignore_patterns("__pycache__"))
        for name in ("slotctl.py", "lean_heavy.py", "extract_lean_deps.py",
                     "lean_dep_store.py", "harness_lock.py"):
            shutil.copyfile(scripts / name, clone / "scripts" / name)
        run(clone, "git", "add", str(inv), "scripts")
        run(clone, "git", "commit", "-m", "fake foreground commands")
        envs.append(dict(os.environ, LEAN_SLOT_STATE_DIR=str(root / "state"),
                         PYTHONDONTWRITEBYTECODE="1"))
        clones.append(clone)
        invs.append(inv)
    first = clones[0] / "scripts"
    if entry == "raw":
        first_cmd = _heavy_entry(first / "lean_heavy.py", lock, "--", sys.executable, leader)
    elif entry == "build":
        first_cmd = _heavy_entry(first / "slotctl.py", lock, "--inventory", invs[0], "build")
    else:
        import shlex
        # Only the disposable fixture supplies a fake lake executable.
        bin_dir = tmp_path / "fake-bin"
        bin_dir.mkdir()
        fake = bin_dir / "lake"
        fake.write_text("#!/bin/sh\nexec " + shlex.join([sys.executable, str(leader)]) + "\n")
        fake.chmod(0o755)
        envs[0]["PATH"] = str(bin_dir) + os.pathsep + envs[0]["PATH"]
        first_cmd = _heavy_entry(first / "extract_lean_deps.py", lock, "--repair")
    second_cmd = _heavy_entry(clones[1] / "scripts/slotctl.py", lock, "--inventory", invs[1], "build")

    with subprocess.Popen(first_cmd, cwd=clones[0], env=envs[0],
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) as owner:
        try:
            _wait_file(leader_pid, owner)
            _wait_file(child_pid, owner)
            if status == 143:
                os.kill(int(leader_pid.read_text()), signal.SIGTERM)
            else:
                exit_leader.touch()
            assert owner.wait(timeout=5) != 0
            assert not done.exists(), "grandchild must still be running when leader exits"
            metadata = (lock / "owner.json").read_bytes()
            denied = subprocess.run(second_cmd, cwd=clones[1], env=envs[1],
                                    capture_output=True, text=True, timeout=5)
            assert denied.returncode == 2 and "machine-local heavy" in denied.stderr
            assert not started_second.exists()
            assert (lock / "owner.json").read_bytes() == metadata
            assert not (Path(envs[0]["LEAN_SLOT_STATE_DIR"]) / "epochs/public.json").exists()
            assert not (clones[0] / "lean/lean_deps_shards/manifest.json").exists()
        finally:
            release.touch()
            exit_leader.touch()
    _wait_file(done)
    until = time.monotonic() + 5
    while True:
        ps = subprocess.run(["ps", "-o", "stat=", "-p", child_pid.read_text()],
                            capture_output=True, text=True).stdout.strip()
        if not ps or ps.startswith("Z"):
            break
        assert time.monotonic() < until, ps
        time.sleep(.02)
    # Test-owned processes are now quiescent; only then simulate operator recovery.
    (lock / "owner.json").unlink()
    lock.rmdir()
    assert subprocess.run(second_cmd, cwd=clones[1], env=envs[1], capture_output=True,
                          timeout=5).returncode == 0
    assert started_second.exists() and not lock.exists()
    ordinary = _heavy_entry(first / "lean_heavy.py", lock, "--", sys.executable, "-c", "raise SystemExit(7)")
    assert subprocess.run(ordinary, cwd=clones[0], env=envs[0], capture_output=True,
                          timeout=5).returncode == 7
    assert not lock.exists()


def test_machine_heavy_timeout_retains_admission(slot_repo):
    from scripts.lean_slots.state import HeavyChildInterrupted, heavy_lock, heavy_lock_path, run_heavy
    lock = heavy_lock_path()
    with pytest.raises(HeavyChildInterrupted, match="timed out"):
        with heavy_lock():
            run_heavy([sys.executable, "-c", "import time; time.sleep(5)"],
                      capture_output=True, timeout=.1)
    assert (lock / "owner.json").is_file()
    with pytest.raises(DirectoryLockBusy):
        with heavy_lock():
            pytest.fail("timed-out command's lock was stolen")
    # The fixture runs a direct single process killed and waited on by the helper.
    (lock / "owner.json").unlink()
    lock.rmdir()


def test_machine_heavy_unobservable_group_and_copy_staging_preserved(slot_repo, monkeypatch):
    from scripts.lean_slots import state
    c, _, worktrees = slot_repo
    lock = state.heavy_lock_path()

    def inaccessible(*args):
        raise PermissionError("unknown group")
    monkeypatch.setattr(state.os, "killpg", inaccessible)
    with pytest.raises(state.HeavyChildInterrupted, match="could not be verified absent"):
        with state.heavy_lock():
            state.run_heavy([sys.executable, "-c", "pass"])
    assert lock.is_dir()
    # Direct command has already exited; simulate verified test recovery.
    (lock / "owner.json").unlink()
    lock.rmdir()

    def interrupted_copy(command, **kwargs):
        stage = Path(command[-1])
        stage.mkdir()
        (stage / "in-flight").touch()
        raise state.HeavyChildInterrupted("copy group alive")
    monkeypatch.setattr("scripts.lean_slots.controller.run_heavy", interrupted_copy)
    with pytest.raises(state.HeavyChildInterrupted, match="copy group alive"):
        with state.heavy_lock():
            c._replace_lake(3)
    assert lock.is_dir()
    assert list((worktrees[2] / "lean").glob(".lake.slotctl.*/in-flight"))
    assert not (worktrees[2] / "lean/.lake").exists()


@pytest.mark.parametrize("wait_for_other_group", [True, False])
def test_machine_heavy_same_session_other_group_contract(tmp_path, wait_for_other_group):
    """Supported foreground join works; setpgid without join is not observable.

    The adverse row intentionally demonstrates the cooperative boundary, using
    only fixture-owned fake processes, never a real Lean command.
    """
    import time
    scripts = Path(__file__).resolve().parents[1] / "scripts"
    lock = tmp_path / "heavy.lock"
    child_data = tmp_path / "child.json"
    leader_data = tmp_path / "leader.json"
    release = tmp_path / "release"
    done = tmp_path / "done"
    contender_ran = tmp_path / "contender"
    child_code = (
        "import os,sys,time,json; from pathlib import Path; "
        "os.setpgid(0,0); "
        "p=Path(sys.argv[1]); t=p.with_suffix('.tmp'); "
        "t.write_text(json.dumps([os.getpid(),os.getpgrp(),os.getsid(0)])); t.replace(p); "
        "end=time.monotonic()+15\n"
        "while not Path(sys.argv[2]).exists() and time.monotonic()<end: time.sleep(.02)\n"
        "Path(sys.argv[3]).touch()"
    )
    leader = tmp_path / "leader.py"
    leader.write_text(
        "import json,os,subprocess,sys,time\nfrom pathlib import Path\n"
        f"child=subprocess.Popen([sys.executable,'-c',{child_code!r},"
        f"{str(child_data)!r},{str(release)!r},{str(done)!r}])\n"
        "end=time.monotonic()+10\n"
        f"while not Path({str(child_data)!r}).exists() and time.monotonic()<end: time.sleep(.02)\n"
        f"p=Path({str(leader_data)!r}); t=p.with_suffix('.tmp'); "
        "t.write_text(json.dumps([os.getpid(),os.getpgrp(),os.getsid(0)])); t.replace(p)\n"
        + ("sys.exit(child.wait())\n" if wait_for_other_group else "sys.exit(0)\n")
    )
    command = _heavy_entry(scripts / "lean_heavy.py", lock, "--", sys.executable, leader)
    contender = _heavy_entry(scripts / "lean_heavy.py", lock, "--", sys.executable, "-c",
                             f"from pathlib import Path; Path({str(contender_ran)!r}).touch()")
    with subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) as owner:
        try:
            _wait_file(child_data)
            _wait_file(leader_data)
            leader_pid, leader_group, leader_session = json.loads(leader_data.read_text())
            child_pid, child_group, child_session = json.loads(child_data.read_text())
            assert leader_pid == leader_group == leader_session
            assert child_pid == child_group != leader_group
            assert child_session == leader_session  # not detached into another session
            assert not done.exists()
            if wait_for_other_group:
                assert owner.poll() is None and lock.is_dir()
                denied = subprocess.run(contender, capture_output=True, text=True, timeout=5)
                assert denied.returncode == 2 and "machine-local heavy" in denied.stderr
                assert not contender_ran.exists()
            else:
                # Unsupported: the leader has exited without joining work in
                # its other group. This proves observing the session is NOT
                # equivalent to observing the runner's original group.
                assert owner.wait(timeout=5) == 0
                assert not lock.exists() and not done.exists()
                assert subprocess.run(contender, capture_output=True, timeout=5).returncode == 0
                assert contender_ran.exists() and not done.exists()
        finally:
            release.touch()
        assert owner.wait(timeout=5) == 0
    _wait_file(done)
    until = time.monotonic() + 5
    while True:
        ps = subprocess.run(["ps", "-o", "stat=", "-p", str(child_pid)],
                            capture_output=True, text=True).stdout.strip()
        if not ps or ps.startswith("Z"):
            break
        assert time.monotonic() < until, ps
        time.sleep(.02)
    assert not lock.exists()
    assert subprocess.run(contender, capture_output=True, timeout=5).returncode == 0
    assert contender_ran.exists()


def test_cold_extractor_regression_streams_exact_bytes_and_defers_busy(tmp_path, monkeypatch):
    """Exercise the actual slow-test launch site without running Lean."""
    import shlex
    from tests import test_extract_lean_deps as cold
    from scripts.lean_slots import state

    lock = tmp_path / "heavy.lock"
    monkeypatch.setattr(state, "heavy_lock_path", lambda: lock)
    primary = tmp_path / "project"
    lean = primary / "lean"
    (lean / "SKEFTHawking").mkdir(parents=True)
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml",
                 "SKEFTHawking/ExtractDeps.lean"):
        (lean / name).write_text("fixture")
    monkeypatch.setattr(cold, "PROJECT_ROOT", primary)
    marker = tmp_path / "launched"
    fake_bin = tmp_path / "fake-bin"
    fake_bin.mkdir()
    fake = fake_bin / "lake"
    code = (
        "import sys,json; from pathlib import Path; root=Path(sys.argv[-2]); "
        f"log=Path({str(marker)!r}); log.open('a').write('ran\\n'); "
        "imm=root/'.lean_immref_cache.json'; rendered=root/'.lean_json_cache.json'; "
        "stderr=sys.stderr; "
        "stderr.write('immref cache 0->\\n') if not imm.exists() else None; "
        "stderr.write('json cache 0->\\n') if not rendered.exists() else None; "
        "imm.touch(); rendered.touch(); "
        "sys.stdout.buffer.write(b'[{\\\"name_deps_project\\\":[\\\"ExpandedInstruction.match_on_same_ctor._@.\\\"]}]\\r\\n')"
    )
    fake.write_text("#!/bin/sh\nexec " + shlex.join([sys.executable, "-c", code]) + ' "$@"\n')
    fake.chmod(0o755)
    monkeypatch.setenv("PATH", str(fake_bin) + os.pathsep + os.environ["PATH"])

    busy = tmp_path / "busy"
    busy.mkdir()
    with state.heavy_lock():
        with pytest.raises(state.DirectoryLockBusy):
            cold.test_persisted_cache_preserves_hygienic_dependencies(busy)
        assert not marker.exists() and not (busy / "cold.json").exists()

    scratch = tmp_path / "fresh"
    scratch.mkdir()
    cold.test_persisted_cache_preserves_hygienic_dependencies(scratch)
    assert marker.read_text().splitlines() == ["ran"] * 3
    for name in ("cold.json", "warm-references.json", "warm-rendered.json"):
        assert (scratch / name).read_bytes().endswith(b"\r\n")
    assert not lock.exists()


def test_small_extract_project_admits_each_command_and_preserves_env(tmp_path, monkeypatch):
    """Run the actual SmallProject.lean front door with a fake Lean executable."""
    import shlex
    from tests import test_extract_lean_deps as small
    from scripts.lean_slots import state

    lock = tmp_path / "heavy.lock"
    monkeypatch.setattr(state, "heavy_lock_path", lambda: lock)
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    fake = bin_dir / "lean"
    marker = tmp_path / "ran"
    code = (
        "import os,sys; from pathlib import Path; "
        f"Path({str(marker)!r}).touch(); "
        "print(os.environ['LEAN_PATH']); print(sys.argv[1]); "
        "sys.exit(7 if 'fail' in sys.argv else 0)"
    )
    fake.write_text("#!/bin/sh\nexec " + shlex.join([sys.executable, "-c", code]) + ' "$@"\n')
    fake.chmod(0o755)
    project = object.__new__(small.SmallProject)
    project.env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ["PATH"],
                       LEAN_PATH=str(tmp_path / "only-this-env"))
    with state.heavy_lock():
        with pytest.raises(state.DirectoryLockBusy):
            project.lean(tmp_path, "extract")
        assert not marker.exists()
    result = project.lean(tmp_path, "extract")
    assert result.stdout.splitlines() == [project.env["LEAN_PATH"], "extract"]
    assert marker.exists() and not lock.exists()
    with pytest.raises(subprocess.CalledProcessError) as exc:
        project.lean(tmp_path, "fail")
    assert exc.value.returncode == 7 and not lock.exists()


# --- Paired on-demand lifecycle: isolated clocks, kernel admission and neutral CLI ---

def test_runtime_idle_clock_counts_continuous_idle_and_short_demands():
    from scripts.lean_slots.runtime import IdleClock

    clock = IdleClock()
    assert not clock.observe(now=0, idle=True, generation=1)
    assert not clock.observe(now=7199, idle=True, generation=1)
    # A command completed entirely between observations.
    assert not clock.observe(now=7200, idle=True, generation=2)
    assert not clock.observe(now=14399, idle=True, generation=2)
    assert clock.observe(now=14400, idle=True, generation=2)
    assert not clock.observe(now=14401, idle=False, generation=2)
    assert not clock.observe(now=14402, idle=True, generation=2)
    assert clock.observe(now=21602, idle=True, generation=2)


def test_runtime_kernel_activity_lock_is_shared_and_crash_releases(tmp_path):
    from scripts.lean_slots.runtime import Runtime, RuntimeBusy

    runtime = Runtime.__new__(Runtime)
    runtime.root = tmp_path / "runtime"
    marker = tmp_path / "child-held"
    script = (
        "import fcntl,os,sys,time\n"
        "fd=os.open(sys.argv[1],os.O_RDWR)\n"
        "fcntl.flock(fd,fcntl.LOCK_SH)\n"
        "open(sys.argv[2],'w').close()\n"
        "time.sleep(60)\n"
    )
    with runtime._lock("activity.lock", shared=True):
        child = subprocess.Popen([sys.executable, "-B", "-c", script,
                                  str(runtime.root / "activity.lock"), str(marker)])
        try:
            import time
            deadline = time.monotonic() + 5
            while not marker.exists() and time.monotonic() < deadline:
                time.sleep(.01)
            assert marker.exists(), "a second shared caller was not admitted"
            with pytest.raises(RuntimeBusy):
                with runtime._lock("activity.lock", nonblocking=True):
                    pytest.fail("exclusive shutdown passed shared activity")
        finally:
            child.kill()
            child.wait(timeout=5)
    inode = (runtime.root / "activity.lock").stat().st_ino
    with runtime._lock("activity.lock", nonblocking=True):
        assert (runtime.root / "activity.lock").stat().st_ino == inode


def test_runtime_generation_tracks_short_commands_and_stop_refuses_pending(tmp_path, monkeypatch):
    from scripts.lean_slots.runtime import Runtime, RuntimeBusy

    runtime = Runtime.__new__(Runtime)
    runtime.root = tmp_path / "runtime"
    wakes = []
    monkeypatch.setattr(runtime, "_ensure_awake_locked", lambda: wakes.append(True))
    monkeypatch.setattr(runtime, "_resolve", lambda: pytest.fail("non-wake command resolved pair"))
    assert runtime._generation() == 0 and not runtime.root.exists()
    with runtime.activity(wake=True):
        assert wakes == [True] and runtime._generation() == 1
        with pytest.raises(RuntimeBusy):
            runtime.stop()
    assert runtime._generation() == 2
    with runtime.activity():
        assert wakes == [True] and runtime._generation() == 3
    assert runtime._generation() == 4


def test_runtime_daemon_self_expires_without_idle_fetch(tmp_path, monkeypatch):
    from scripts.lean_slots import runtime as module

    runtime = module.Runtime.__new__(module.Runtime)
    runtime.root = tmp_path / "runtime"
    runtime.root.mkdir(mode=0o700)
    fake_inventory = SimpleNamespace(repo_role="public")
    runtime.controller = runtime.public = SimpleNamespace(inventory=fake_inventory)
    runtime.controllers = [runtime.public]
    value = {"pid": os.getpid(), "signature": "fixture", "nonce": "fixture",
             "fingerprint": "fixture"}
    atomic_json(runtime.root / "daemon.json", value)
    monkeypatch.setattr(runtime, "_resolve", lambda: None)
    monkeypatch.setattr(runtime, "_alive", lambda _: True)
    monkeypatch.setattr(runtime, "_owns", lambda _: True)
    monkeypatch.setattr(runtime, "_fingerprint", lambda: "fixture")
    monkeypatch.setattr(runtime, "_busy_reason", lambda: None)
    monkeypatch.setattr(runtime, "_leases", lambda: 0)
    monkeypatch.setattr(runtime, "_ensure_quiescent", lambda: None)
    monkeypatch.setattr(runtime, "_assert_current_inventories", lambda: None)
    monkeypatch.setattr(module, "_controllers", lambda *a, **kw: runtime.controllers)
    stopped = []
    monkeypatch.setattr(runtime, "_stop_endpoints", lambda: stopped.append(True))
    now = [0.]
    monkeypatch.setattr(module.time, "monotonic", lambda: now[0])
    monkeypatch.setattr(module.time, "sleep", lambda seconds: now.__setitem__(0, now[0] + seconds))
    monkeypatch.setattr(module, "check", lambda *a, **kw: pytest.fail("idle fetch"))
    runtime.run("fixture")
    assert now[0] == 7200 and stopped == [True]
    assert not (runtime.root / "daemon.json").exists()
    assert not (runtime.root / "ready.json").exists()
    assert (runtime.root / "activity.lock").is_file()


def test_runtime_proxy_interpreters_and_shared_fingerprint(tmp_path, monkeypatch):
    public, downstream, _ = _actual_paired_wrapper(tmp_path)
    monkeypatch.setenv("LEAN_SLOT_STATE_DIR", str(public.parent / ".lean-slots"))
    up = Supervisor(Inventory.load(public / "config/lean-slots.public.json"))
    down = Supervisor(Inventory.load(downstream / "config/lean-slots.downstream.json"))
    assert up.proxy_command(1)[0] == str(public / ".venv/bin/python")
    assert down.proxy_command(1)[0] == str(downstream / ".venv/bin/python")
    old = down._runtime_fingerprint("proxy", 1)
    path = public / "scripts/lean_slots/runtime.py"
    path.write_text(path.read_text() + "\n# changed shared implementation\n")
    assert down._runtime_fingerprint("proxy", 1) != old


def test_runtime_cli_wakes_only_acquire_and_preserves_standalone(slot_repo, monkeypatch):
    from contextlib import contextmanager
    from scripts.lean_slots import cli

    controller, _, _ = slot_repo
    calls = []

    class FixtureRuntime:
        @staticmethod
        def enabled(_):
            return True

        def __init__(self, inventory):
            assert inventory.source == controller.inventory.source

        @contextmanager
        def activity(self, *, wake=False):
            calls.append(("begin", wake))
            try:
                yield
            finally:
                calls.append(("end", wake))

    monkeypatch.setattr(cli, "Runtime", FixtureRuntime)
    monkeypatch.setattr(cli, "_execute", lambda args, *_: calls.append(args.command) or 0)
    args = ["--inventory", str(controller.inventory.source)]
    assert cli.main(args + ["acquire", "--slot", "1", "--client", "codex", "--base-ref", "main"]) == 0
    assert calls == [("begin", True), "acquire", ("end", True)]
    calls.clear()
    assert cli.main(args + ["build"]) == 0
    assert calls == [("begin", False), "build", ("end", False)]
    calls.clear()
    assert cli.main(args + ["status"]) == 0
    assert calls == ["status"]
    calls.clear()
    monkeypatch.setattr(FixtureRuntime, "enabled", lambda _: False)
    assert cli.main(args + ["acquire", "--slot", "1", "--client", "codex", "--base-ref", "main"]) == 0
    assert calls == ["acquire"]


def test_runtime_refuses_corrupt_receipt_for_unrelated_live_pid(tmp_path, monkeypatch):
    from scripts.lean_slots.runtime import Runtime

    runtime = Runtime.__new__(Runtime)
    runtime.public = SimpleNamespace(repo=tmp_path / "selected")
    command = ["/selected/role python", "/selected/slotctl.py", "_runtime", "--nonce", "unrelated"]
    monkeypatch.setattr(runtime, "_daemon_command", lambda _: command)
    date = "Sun Dec 28 12:34:56 2026 "
    assert runtime._owns({"signature": date + " ".join(command), "nonce": "unrelated"})
    assert not runtime._owns({"signature": date + "unrelated-wrapper " + " ".join(command),
                              "nonce": "unrelated"})
    value = {"pid": os.getpid(), "signature": process_start_signature(os.getpid()),
             "nonce": "unrelated", "fingerprint": "fixture"}
    assert value["signature"]
    monkeypatch.setattr(os, "kill", lambda *_: pytest.fail("signal to unrelated PID"))
    with pytest.raises(SlotError, match="unrelated live process"):
        runtime._terminate(value)


def test_runtime_nonwake_preserves_existing_transition_preconditions(tmp_path, monkeypatch):
    from scripts.lean_slots.runtime import Runtime

    public, _, registry = _actual_paired_wrapper(tmp_path)
    monkeypatch.setenv("LEAN_SLOT_STATE_DIR", str(public.parent / ".lean-slots"))
    marker = registry / "downstream-primary.json"
    marker.write_text(json.dumps({**read_json(marker), "coordinator": "other"}))
    runtime = Runtime(Inventory.load(public / "config/lean-slots.public.json"))
    # The existing non-wake command owns its own staged-transition checks.
    with runtime.activity():
        assert runtime._generation() == 1
    assert runtime._generation() == 2
    with pytest.raises(SlotError, match="coordinator"):
        runtime.start()
    assert not (runtime.root / "daemon.json").exists()


def test_runtime_warm_wake_and_cold_harvest_use_distinct_admission(tmp_path, monkeypatch):
    from contextlib import contextmanager
    from scripts.lean_slots import runtime as module

    runtime = module.Runtime.__new__(module.Runtime)
    runtime.root = tmp_path / "runtime"
    runtime.controllers = [SimpleNamespace(inventory="public"), SimpleNamespace(inventory="companion")]
    registry = tmp_path / ".lean-coordinators"
    primary = registry / "selected" / "SK_EFT_Hawking"
    primary.mkdir(parents=True)
    _fixture_commissioned_upgrade_mode(registry)
    runtime.controller = SimpleNamespace(inventory=SimpleNamespace(repo_root=primary, repo_role="public"))
    monkeypatch.setattr(runtime, "_resolve", lambda: None)
    monkeypatch.setattr(runtime, "_assert_current_inventories", lambda: None)
    monkeypatch.setattr(runtime, "_assert_shared_tool_cache", lambda: None)
    monkeypatch.setattr(runtime, "_record", lambda: None)
    monkeypatch.setattr(runtime, "_paired_busy_reason", lambda: None)
    monkeypatch.setattr(runtime, "_assert_known_proxies", lambda: None)
    calls = []
    caches = {"public": True, "companion": False}
    heavy = [False]
    busy = [False]

    @contextmanager
    def admission():
        if busy[0]:
            raise DirectoryLockBusy("fixture heavy admission busy")
        heavy[0] = True
        calls.append("heavy-enter")
        try:
            yield
        finally:
            calls.append("heavy-exit")
            heavy[0] = False

    class FixtureSupervisor:
        def __init__(self, inventory):
            self.role = inventory

        def cached_tool_list(self):
            return [{"name": "lean_hover"}] if caches[self.role] else None

        def process_state(self, kind, n):
            # Public slot one was already known/live; do not roll it back.
            return "running" if self.role == "public" and n == 1 else "down"

        def start(self, *, cached_only=False):
            assert cached_only == caches[self.role]
            assert heavy[0] is not cached_only
            calls.append((self.role, cached_only))
            caches[self.role] = True

        def stop_proxy(self, n):
            calls.append(("rollback", self.role, n))

    monkeypatch.setattr(module, "Supervisor", FixtureSupervisor)
    monkeypatch.setattr(module, "heavy_lock", admission)
    monkeypatch.setattr(runtime, "_spawn_daemon", lambda: calls.append("daemon"))
    runtime._ensure_awake_locked()
    assert calls == [("public", True), "heavy-enter", ("companion", False), "heavy-exit", "daemon"]

    # Both roles warm: unrelated heavy work cannot block a cached wake.
    calls.clear()
    busy[0] = True
    runtime._ensure_awake_locked()
    assert calls == [("public", True), ("companion", True), "daemon"]

    # Cold first role busy: no proxy or daemon mutation.
    calls.clear()
    caches["public"] = False
    with pytest.raises(DirectoryLockBusy):
        runtime._ensure_awake_locked()
    assert not calls

    # A later cold role busy rolls back only prior newly started endpoints.
    caches["public"] = True
    caches["companion"] = False
    with pytest.raises(DirectoryLockBusy):
        runtime._ensure_awake_locked()
    assert calls == [("public", True), ("rollback", "public", 3), ("rollback", "public", 2)]


def test_supervisor_cached_only_never_falls_through_to_harvest(slot_repo, monkeypatch):
    controller, _, _ = slot_repo
    supervisor = Supervisor(controller.inventory)
    monkeypatch.setattr(supervisor, "cached_tool_list", lambda: None)
    monkeypatch.setattr(supervisor, "_start_proxy_unlocked", lambda *_: pytest.fail("warm cache missing but started"))
    monkeypatch.setattr(supervisor, "_harvest_tool_list_unlocked", lambda: pytest.fail("unguarded cold harvest"))
    with pytest.raises(SlotError, match="tool cache changed"):
        supervisor.start(cached_only=True)


def test_runtime_dead_daemon_with_leases_is_not_dormant(tmp_path, monkeypatch):
    from scripts.lean_slots import runtime as module

    runtime = module.Runtime.__new__(module.Runtime)
    runtime.root = tmp_path / "runtime"
    runtime.controllers = []
    monkeypatch.setattr(runtime, "_resolve", lambda: None)
    monkeypatch.setattr(runtime, "_record", lambda: None)
    monkeypatch.setattr(runtime, "_leases", lambda: 1)
    assert runtime.status()["state"] == "orphaned"


def test_runtime_stale_daemon_does_not_mutate_periodic_freshness(tmp_path, monkeypatch):
    from scripts.lean_slots import runtime as module

    runtime = module.Runtime.__new__(module.Runtime)
    runtime.root = tmp_path / "runtime"
    runtime.root.mkdir(mode=0o700)
    fake_inventory = SimpleNamespace(repo_role="public")
    runtime.controller = runtime.public = SimpleNamespace(inventory=fake_inventory)
    runtime.controllers = [runtime.public]
    value = {"pid": os.getpid(), "signature": "fixture", "nonce": "fixture",
             "fingerprint": "fixture"}
    now = [0.]
    monkeypatch.setattr(runtime, "_resolve", lambda: None)
    monkeypatch.setattr(runtime, "_record", lambda: value if now[0] < 615 else None)
    monkeypatch.setattr(runtime, "_alive", lambda _: True)
    monkeypatch.setattr(runtime, "_owns", lambda _: True)
    monkeypatch.setattr(runtime, "_fingerprint", lambda: "fixture" if now[0] < 600 else "changed")
    monkeypatch.setattr(runtime, "_busy_reason", lambda: "active")
    monkeypatch.setattr(runtime, "_leases", lambda: 1)
    monkeypatch.setattr(module, "_controllers", lambda *a, **kw: runtime.controllers)
    monkeypatch.setattr(module.time, "monotonic", lambda: now[0])
    monkeypatch.setattr(module.time, "sleep", lambda seconds: now.__setitem__(0, now[0] + seconds))
    monkeypatch.setattr(module, "check", lambda *a, **kw: pytest.fail("stale daemon mutated freshness"))
    runtime.run("fixture")
    assert now[0] == 615


def test_runtime_public_only_inventory_edit_defers_periodic_refresh(tmp_path, monkeypatch):
    import shutil
    from scripts.lean_slots import runtime as module

    public, downstream, registry = _actual_paired_wrapper(tmp_path)
    shutil.rmtree(downstream)
    (registry / "downstream-primary.json").unlink()
    (registry / "live-checkouts.json").write_text(json.dumps({"checkouts": [
        ".lean-coordinators/*/SK_EFT_Hawking"]}))
    monkeypatch.setenv("LEAN_SLOT_STATE_DIR", str(public.parent / ".lean-slots"))
    source = public / "config/lean-slots.public.json"
    runtime = module.Runtime(Inventory.load(source))
    runtime._resolve()
    assert len(runtime.controllers) == 1
    original = runtime._fingerprint()
    runtime.root.mkdir(mode=0o700, parents=True, exist_ok=True)
    value = {"pid": os.getpid(), "signature": "fixture", "nonce": "fixture",
             "fingerprint": original}
    now = [0.]
    checked = []
    monkeypatch.setattr(runtime, "_record", lambda: value if now[0] < 1215 else None)
    monkeypatch.setattr(runtime, "_alive", lambda _: True)
    monkeypatch.setattr(runtime, "_owns", lambda _: True)
    monkeypatch.setattr(runtime, "_busy_reason", lambda: "active")
    monkeypatch.setattr(runtime, "_leases", lambda: 1)
    monkeypatch.setattr(module.time, "monotonic", lambda: now[0])
    monkeypatch.setattr(module, "check", lambda *a, **kw: checked.append(now[0]) or {
        "builds": [], "disposition": "current"})
    # First scheduled refresh must succeed on unchanged inventory; subsequent
    # refresh is refused even though _controllers returns the same loaded object.
    # Defer the edit until immediately after the first check.
    old_check = module.check
    def check_then_edit(*args, **kwargs):
        result = old_check(*args, **kwargs)
        raw = json.loads(source.read_text())
        raw["server"]["disabled_tools"].append("fixture_changed_tool")
        source.write_text(json.dumps(raw))
        return result
    monkeypatch.setattr(module.time, "sleep", lambda seconds: now.__setitem__(0, now[0] + seconds))
    monkeypatch.setattr(module, "check", check_then_edit)
    runtime.run("fixture")
    assert now[0] == 1215 and checked == [600]
    with pytest.raises(SlotError, match="inventory changed on disk"):
        runtime._fingerprint()
    # A new invocation observes the updated configuration, not the stale one.
    current = module.Runtime(Inventory.load(source))
    current._resolve()
    assert current._fingerprint() != original


def test_runtime_divergent_shared_tool_cache_refuses_only_wake(tmp_path, monkeypatch):
    from scripts.lean_slots import runtime as module

    public, downstream, _ = _actual_paired_wrapper(tmp_path)
    monkeypatch.setenv("LEAN_SLOT_STATE_DIR", str(public.parent / ".lean-slots"))
    source = downstream / "config/lean-slots.downstream.json"
    raw = json.loads(source.read_text())
    raw["server"]["disabled_tools"].append("fixture_divergent_tool")
    source.write_text(json.dumps(raw))
    runtime = module.Runtime(Inventory.load(public / "config/lean-slots.public.json"))
    monkeypatch.setattr(runtime, "_record", lambda: None)
    monkeypatch.setattr(runtime, "_paired_busy_reason", lambda: pytest.fail("wake touched endpoint state"))
    with pytest.raises(SlotError, match="different shared tool-cache keys"):
        runtime.start()
    assert not (runtime.root / "daemon.json").exists()

    # Both diagnosis and the existing safe explicit stop remain available.
    monkeypatch.setattr(runtime, "_leases", lambda: 0)
    monkeypatch.setattr(module, "_port_open", lambda *_: False)
    monkeypatch.setattr(module.Supervisor, "status", lambda _: {"slots": []})
    stopped = []
    monkeypatch.setattr(runtime, "_ensure_quiescent", lambda: None)
    monkeypatch.setattr(runtime, "_stop_endpoints", lambda: stopped.append(True))
    assert runtime.status()["state"] == "dormant"
    assert runtime.stop()["state"] == "dormant"
    assert stopped == [True]

def _equivalent_public_batch(slot_repo, downstream_repo, tmp_path, monkeypatch, *, count=3, fault=None):
    from scripts.lean_slots import freshness as f
    c, repo, wt = slot_repo
    downstream, _, downstream_path, _ = downstream_repo
    writer = _fresh_upstream(repo, tmp_path, "public")
    _fresh_upstream(downstream_path, tmp_path, "downstream")
    c.build()
    downstream.build()
    base = run(repo, "git", "rev-parse", "HEAD")
    run(writer, "git", "commit", "--allow-empty", "-m", "identical-tree parent")
    upstream = run(writer, "git", "rev-parse", "HEAD")
    run(writer, "git", "push", "origin", "main")
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    monkeypatch.delenv("LEAN_SLOT_OWNER_PID")
    for n in range(1, count + 1):
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", f"batch-owner-{n}")
        control = downstream if fault == "private" and n == count else c
        grant = control.acquire(n, client=f"batch-client-{n}", base_ref="main")
        assert grant["freshness_admission"]["disposition"] == "source-equivalent-pinned"
        if fault == "acquired" and n == count:
            continue
        control.prepare(n)
    for n in range(1, count + 1):
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", f"batch-owner-{n}")
        control = downstream if fault == "private" and n == count else c
        if fault in {"active", "acquired"} and n == count:
            continue
        name = f"proof-{n}.txt"
        if fault == "overlap" and n == count:
            name = "proof-1.txt"
        elif fault == "portable-alias" and n == count:
            name = "PROOF-1.TXT"
        elif fault == "prefix" and n == count:
            name = "proof-1.txt/sub"
        elif fault == "generated-overlap":
            name = "lean/generated/imports.lean"
        (control.inventory.worktree(n) / name).parent.mkdir(parents=True, exist_ok=True)
        commit(control.inventory.worktree(n), name, f"reviewed proof {n}")
        if fault == "merge-only" and n == count:
            workspace = control.inventory.worktree(n)
            original_branch = run(workspace, "git", "branch", "--show-current")
            run(workspace, "git", "checkout", "-b", f"side-{n}", base)
            commit(workspace, "side.txt", "side content")
            run(workspace, "git", "checkout", original_branch)
            run(workspace, "git", "merge", "--no-ff", "--no-commit", f"side-{n}")
            (workspace / "merge-only.lean").write_text("merge-only reviewed content")
            run(workspace, "git", "add", "merge-only.lean")
            run(workspace, "git", "commit", "-m", "reviewed merge-only content")
        control.ready(n, local_integration=True)
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "batch-owner-1")
    return c, downstream, repo, wt, writer, base, upstream


@pytest.mark.parametrize("count", [2, 3])
def test_exact_parent_batch_serial_preserves_other_ready_owners(slot_repo, downstream_repo, tmp_path, monkeypatch, count):
    c, downstream, repo, wt, writer, base, upstream = _equivalent_public_batch(
        slot_repo, downstream_repo, tmp_path, monkeypatch, count=count)
    old = {n: (c.inventory.lease_path(n).read_bytes(),
              run(wt[n-1], "git", "rev-parse", "HEAD"),
              (wt[n-1] / "lean/.lake/build/artifact").read_bytes())
           for n in range(1, count+1)}
    result = c.absorb(1)
    target = result["integrated_head"]
    assert run(repo, "git", "show", "-s", "--format=%P", target).split() == [upstream, old[1][1]]
    assert run(repo, "git", "rev-parse", target+"^{tree}") == run(repo, "git", "rev-parse", old[1][1]+"^{tree}")
    for n in range(2, count+1):
        assert c.inventory.lease_path(n).read_bytes() == old[n][0]
        assert run(wt[n-1], "git", "rev-parse", "HEAD") == old[n][1]
        assert (wt[n-1] / "lean/.lake/build/artifact").read_bytes() == old[n][2]
    for n in range(2, count+1):
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", f"batch-owner-{n}")
        c.absorb(n)
    for n in range(1, count+1):
        assert c.inventory.lease(n, required=False) is None
        assert (repo / f"proof-{n}.txt").read_text() == f"reviewed proof {n}"
        assert run(repo, "git", "rev-parse", f"HEAD:proof-{n}.txt") == run(repo, "git", "rev-parse", f"{old[n][1]}:proof-{n}.txt")
    assert run(repo, "git", "merge-base", upstream, "HEAD") == upstream
    assert not c._dirty(repo)
    assert c._matching_epoch(run(repo, "git", "rev-parse", "HEAD"))


@pytest.mark.parametrize("fault", ["active", "acquired", "private", "overlap", "portable-alias", "prefix", "generated-overlap", "merge-only", "dirty", "changed-head", "stale-epoch", "current-peer", "changed-upstream", "bad-owner", "bad-grant"])
def test_exact_parent_batch_rejects_unsafe_peer_without_mutation(slot_repo, downstream_repo, tmp_path, monkeypatch, fault):
    c, downstream, repo, wt, writer, base, upstream = _equivalent_public_batch(
        slot_repo, downstream_repo, tmp_path, monkeypatch, count=2, fault=fault)
    if fault == "dirty":
        (wt[1] / "unreviewed.txt").write_text("preserve")
    elif fault == "changed-head":
        commit(wt[1], "late.txt", "late source")
    elif fault in {"stale-epoch", "bad-owner", "bad-grant", "current-peer", "changed-upstream"}:
        peer = c.inventory.lease(2)
        if fault == "stale-epoch":
            peer["freshness_admission"]["epoch_id"] = "other"
        elif fault == "current-peer":
            peer["freshness_admission"]["disposition"] = "current"
        elif fault == "changed-upstream":
            peer["freshness_admission"]["upstream_sha"] = base
        elif fault == "bad-owner":
            peer["owner_session_hash"] = "invalid"
        else:
            peer["admission"]["grant"] = c.inventory.lease(1)["admission"]["grant"]
        c.inventory.save_lease(2, peer)
    before = {n: c.inventory.lease_path(n).read_bytes() for n in (1,2)}
    with pytest.raises(SlotError):
        c.absorb(1)
    assert run(repo, "git", "rev-parse", "HEAD") == base
    for n, raw in before.items():
        assert c.inventory.lease_path(n).read_bytes() == raw


def test_exact_parent_ready_blocks_new_grant_then_cancel_releases_safe_batch(slot_repo, downstream_repo, tmp_path, monkeypatch):
    from scripts.lean_slots.admission import AdmissionDeferred
    c, _, repo, wt, writer, base, upstream = _equivalent_public_batch(
        slot_repo, downstream_repo, tmp_path, monkeypatch, count=2, fault="acquired")
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "batch-new")
    with pytest.raises(AdmissionDeferred, match="handback pending"):
        c.acquire(3, client="new", base_ref="main")
    assert c.inventory.lease(3, required=False) is None
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "batch-owner-2")
    c.release(2)
    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "batch-owner-1")
    c.absorb(1)
    assert c.inventory.lease(1, required=False) is None
    assert c.inventory.lease(2, required=False) is None
    assert (repo / "proof-1.txt").read_text() == "reviewed proof 1"

@pytest.mark.parametrize("phase", ["slot-only", "primary", "rewarm"])
def test_exact_parent_ready_batch_owner_resume_keeps_peers(slot_repo, downstream_repo, tmp_path, monkeypatch, phase):
    import scripts.lean_slots.controller as ctrl
    c, _, repo, wt, writer, base, upstream = _equivalent_public_batch(
        slot_repo, downstream_repo, tmp_path, monkeypatch, count=3)
    peers = {n: (c.inventory.lease_path(n).read_bytes(),
                 run(wt[n-1], "git", "rev-parse", "HEAD"))
             for n in (2,3)}
    original_git = ctrl._git
    original_replace = c._replace_lake
    def interrupted(path, *args, **kwargs):
        if path == repo and args[:2] == ("merge", "--ff-only"):
            if phase == "slot-only":
                raise RuntimeError("interrupt before primary FF")
            if phase == "primary":
                original_git(path, *args, **kwargs)
                raise RuntimeError("interrupt after primary FF")
        return original_git(path, *args, **kwargs)
    if phase == "rewarm":
        monkeypatch.setattr(c, "_replace_lake", lambda _: (_ for _ in ()).throw(RuntimeError("interrupt rewarm")))
    else:
        monkeypatch.setattr(ctrl, "_git", interrupted)
    with pytest.raises(RuntimeError, match="interrupt"):
        c.absorb(1)
    record = c.inventory.lease(1)["ready_reconciliation"]
    monkeypatch.setattr(ctrl, "_git", original_git)
    monkeypatch.setattr(c, "_replace_lake", original_replace)
    result = c.absorb(1)
    assert result["integrated_head"] == record["target"]
    for n, (raw, head) in peers.items():
        assert c.inventory.lease_path(n).read_bytes() == raw
        assert run(wt[n-1], "git", "rev-parse", "HEAD") == head
        monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", f"batch-owner-{n}")
        c.absorb(n)
        assert (repo / f"proof-{n}.txt").read_text() == f"reviewed proof {n}"
    assert all(c.inventory.lease(n, required=False) is None for n in (1,2,3))


def test_exact_parent_batch_rebase_mutation_stops_before_primary(slot_repo, downstream_repo, tmp_path, monkeypatch):
    import scripts.lean_slots.controller as ctrl
    c, _, repo, wt, writer, base, upstream = _equivalent_public_batch(
        slot_repo, downstream_repo, tmp_path, monkeypatch, count=3)
    first = c.absorb(1)["integrated_head"]
    ready = c.inventory.lease(2)["ready_head"]
    peer3 = c.inventory.lease_path(3).read_bytes()
    original_run = ctrl._run

    def corrupt_rebase(args, **options):
        result = original_run(args, **options)
        if args[:2] == ["git", "rebase"] and not result.returncode:
            (wt[1] / "proof-2.txt").write_text("not reviewed")
            original_run(["git", "add", "proof-2.txt"], cwd=wt[1])
            original_run(["git", "commit", "--amend", "--no-edit"], cwd=wt[1])
        return result

    monkeypatch.setenv("LEAN_SLOT_OWNER_SESSION", "batch-owner-2")
    monkeypatch.setattr(ctrl, "_run", corrupt_rebase)
    with pytest.raises(SlotError, match="tree mismatch"):
        c.absorb(2)
    assert run(repo, "git", "rev-parse", "HEAD") == first
    lease = c.inventory.lease(2)
    assert lease["state"] == "QUARANTINED"
    assert lease["ready_head"] == ready
    assert run(repo, "git", "show", f"{ready}:proof-2.txt") == "reviewed proof 2"
    assert c.inventory.lease_path(3).read_bytes() == peer3


def test_exact_parent_batch_leaves_ordinary_paired_doc_equivalent_rebase(slot_repo, downstream_repo, tmp_path, monkeypatch):
    from scripts.lean_slots import freshness as f
    c, repo, wt = slot_repo
    downstream, _, downstream_repo_path, _ = downstream_repo
    _fresh_upstream(repo, tmp_path, "public")
    writer = _fresh_upstream(downstream_repo_path, tmp_path, "downstream")
    c.build()
    downstream.build()
    base = run(repo, "git", "rev-parse", "HEAD")
    _fresh_commit(writer, "docs/ordinary.md", "downstream doc equivalent")
    monkeypatch.setattr(f, "managed", lambda _: True)
    monkeypatch.setattr(f, "_host_idle", lambda _: None)
    for n in (1, 2):
        receipt = c.acquire(n, client="codex", base_ref="main")["freshness_admission"]
        assert receipt["disposition"] == "source-equivalent-pinned"
        assert receipt["upstream_sha"] == base == receipt["base_sha"]
        c.prepare(n)
        commit(wt[n-1], f"proof-{n}.txt", f"proof {n}")
        if n == 2:
            commit(wt[n-1], "second.txt", "ordinary second commit")
        c.ready(n, local_integration=True)
    c.absorb(1)
    c.absorb(2)
    assert (repo / "proof-1.txt").read_text() == "proof 1"
    assert (repo / "proof-2.txt").read_text() == "proof 2"
    assert (repo / "second.txt").read_text() == "ordinary second commit"
    assert all(c.inventory.lease(n, required=False) is None for n in (1,2))
