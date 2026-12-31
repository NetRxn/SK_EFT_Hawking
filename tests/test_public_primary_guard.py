"""A managed workspace accepts slot commands only from its selected primary."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from scripts.lean_slots.controller import Controller
from scripts.lean_slots.state import Inventory, SlotError, read_json

ROOT = Path(__file__).resolve().parents[1]
PIN = (ROOT / "lean/lean-toolchain").read_text().strip()
OLD = "leanprover/lean4:v4.32.0"
SELECTED = "candidate-test"
SLOT = ("--slot", "2")
MUTATIONS = [
    ("supervisor", "start"),
    ("supervisor", "probe"),
    ("acquire", *SLOT, "--client", "claude", "--base-ref", "main"),
    ("prepare", *SLOT), ("heartbeat", *SLOT), ("ready", *SLOT), ("absorb", *SLOT),
    ("release", *SLOT), ("reclaim", *SLOT), ("_proxy", *SLOT),
    ("handback", *SLOT), ("freshness", "--refresh"), ("lifecycle", "start"),
    ("_runtime", "--nonce", "test"), ("pending",),
    ("config", "render"), ("session", "env", "--client", "claude"),
    ("dispatch", "--packet", "p", "--task", "t", "--launch-root", "r"),
]
INSPECTIONS = [
    ("status",), ("doctor", "--json"), ("supervisor", "status"), ("supervisor", "stop"),
    ("dispatch-check", *SLOT, "--packet", "p"),
]


def checkout(parent: Path, name: str = "SK_EFT_Hawking") -> Path:
    """Copy the real entry point and parser; replace only the controller call."""
    repo = parent / name
    (repo / "scripts").mkdir(parents=True)
    shutil.copyfile(ROOT / "scripts/slotctl.py", repo / "scripts/slotctl.py")
    shutil.copytree(ROOT / "scripts/lean_slots", repo / "scripts/lean_slots",
                    ignore=shutil.ignore_patterns("__pycache__"))
    with (repo / "scripts/lean_slots/cli.py").open("a") as cli:
        cli.write("\n\ndef main(argv=None):\n    print('REACHED CONTROLLER')\n    return 0\n")
    for relative, text in (("lean/lean-toolchain", PIN + "\n"),
                           ("config/lean-slots.public.json", "{}")):
        (repo / relative).parent.mkdir()
        (repo / relative).write_text(text)
    import venv
    venv.EnvBuilder(with_pip=False, symlinks=True).create(repo / ".venv")
    (repo / ".python-version").write_text(f"{sys.version_info.major}.{sys.version_info.minor}")
    return repo


@pytest.fixture()
def managed(tmp_path: Path) -> tuple[Path, Path, Path]:
    registry = tmp_path / "ws/.lean-coordinators"
    ordinary, selected = checkout(tmp_path / "ws"), checkout(registry / SELECTED)
    marker = registry / "public-primary.json"
    marker.write_text(json.dumps({"coordinator": SELECTED, "toolchain": PIN}))
    return ordinary, selected, marker


def invoke(repo: Path, args: tuple[str, ...], *, allowed: bool, env: dict | None = None) -> str:
    done = subprocess.run([str(repo / ".venv/bin/python"), "-B", str(repo / "scripts/slotctl.py"), *args],
                          cwd=repo, env=env or {}, capture_output=True, text=True, timeout=20)
    assert "Traceback" not in done.stderr, done.stderr
    assert "usage:" not in done.stderr, done.stderr
    assert ("REACHED CONTROLLER" in done.stdout) is allowed, done
    assert (done.returncode == 0) is allowed, done
    return done.stderr


@pytest.fixture()
def guard(monkeypatch):
    """Run the real command classifier in process. Native launch is tested below."""
    monkeypatch.syspath_prepend(str(ROOT / "scripts"))
    from scripts import slotctl
    for key in ("LEAN_SLOT_CONFIG", "LEAN_SLOT_STATE_DIR"):
        monkeypatch.delenv(key, raising=False)

    def check(repo, args):
        monkeypatch.setattr(slotctl, "REPO_ROOT", repo)
        monkeypatch.setattr(sys, "argv", ["slotctl.py", *args])
        slotctl.require_primary()

    return check


def test_commands_requiring_selected_primary(managed, guard):
    ordinary, selected, _ = managed
    for args in MUTATIONS:
        guard(selected, args)
        with pytest.raises(ValueError, match=f"refusing {args[0]} "):
            guard(ordinary, args)


def test_inspection_and_shutdown_work_everywhere(managed, guard):
    ordinary, _, marker = managed
    (ordinary / "lean/lean-toolchain").write_text(OLD)
    marker.unlink()
    for args in INSPECTIONS:
        guard(ordinary, args)
    invoke(ordinary, ("supervisor", "stop"), allowed=True)


def test_only_selected_primary_may_build_even_with_matching_version(managed):
    ordinary, selected, _ = managed
    invoke(selected, ("build",), allowed=True)
    wrapper = selected / "scripts/slotctl.py"
    wrong = subprocess.run([sys.executable, "-B", str(wrapper), "status"],
                           capture_output=True, text=True, timeout=10)
    assert wrong.returncode != 0 and ".venv/bin/python" in wrong.stderr
    pin = selected / ".python-version"
    version = pin.read_text()
    pin.unlink()
    assert ".venv/bin/python" in invoke(selected, ("status",), allowed=False)
    pin.write_text(version)
    assert "refusing handback" in invoke(ordinary, ("handback", *SLOT), allowed=False)
    assert "refusing build" in invoke(ordinary, ("build",), allowed=False)
    (ordinary / "lean/lean-toolchain").write_text(OLD)
    assert OLD in invoke(ordinary, ("build",), allowed=False)


def test_selected_primary_on_the_wrong_version_is_refused(managed):
    _, selected, _ = managed
    (selected / "lean/lean-toolchain").write_text(OLD)
    invoke(selected, ("supervisor", "start"), allowed=False)
    assert OLD in invoke(selected, ("build",), allowed=False)


@pytest.mark.parametrize("text", [None, "{", "{}", "null", json.dumps({"coordinator": "..", "toolchain": PIN}),
                                  json.dumps({"coordinator": f"x/{SELECTED}", "toolchain": PIN})])
def test_missing_or_invalid_selection_blocks_every_checkout(managed, text, guard):
    ordinary, selected, marker = managed
    marker.unlink() if text is None else marker.write_text(text)
    for repo in (ordinary, selected):
        for args in (("supervisor", "start"), ("build",)):
            with pytest.raises((OSError, ValueError, KeyError, TypeError)):
                guard(repo, args)


def test_foreign_inventory_and_state_are_refused(managed):
    ordinary, selected, _ = managed
    foreign = str(ordinary / "config/lean-slots.public.json")
    start = ("supervisor", "start")
    invoke(selected, ("--inventory", foreign, *start), allowed=False)
    invoke(selected, start, allowed=False, env={"LEAN_SLOT_CONFIG": foreign})
    invoke(ordinary, ("build",), allowed=False,
           env={"LEAN_SLOT_CONFIG": str(selected / "config/lean-slots.public.json")})
    state = str(selected.parent / ".lean-slots")
    invoke(ordinary, ("build",), allowed=False, env={"LEAN_SLOT_STATE_DIR": state})
    invoke(selected, start, allowed=False, env={"LEAN_SLOT_STATE_DIR": str(ordinary)})


def test_own_inventory_and_state_are_accepted(managed):
    _, selected, _ = managed
    own = str(selected / "config/lean-slots.public.json")
    env = {"LEAN_SLOT_CONFIG": own, "LEAN_SLOT_STATE_DIR": str(selected.parent / ".lean-slots")}
    # The supervisor starts every front door in exactly this form.
    invoke(selected, ("--inventory", own, "_proxy", *SLOT), allowed=True, env=env)
    invoke(selected, ("--inventory", own, "build"), allowed=True, env=env)


def test_another_clone_beside_the_primary_is_refused(managed):
    _, selected, _ = managed
    copy = checkout(selected.parent, "SK_EFT_Hawking-copy")
    invoke(copy, ("supervisor", "start"), allowed=False)
    assert "refusing build" in invoke(copy, ("build",), allowed=False)


def test_dangling_registry_link_does_not_disable_the_guard(tmp_path):
    repo = checkout(tmp_path)
    (tmp_path / ".lean-coordinators").symlink_to(tmp_path / "missing")
    invoke(repo, ("supervisor", "start"), allowed=False)


def test_standalone_checkout_is_unaffected(tmp_path):
    repo = checkout(tmp_path / "alone")
    invoke(repo, ("handback", *SLOT), allowed=True)
    invoke(repo, ("build",), allowed=True)
    invoke(repo, ("status",), allowed=True)


def _explicit_live_workspace_state(workspace: Path, candidate_root: Path) -> str:
    """Classify the real workspace file with equivalent, selected inventory only."""
    from fnmatch import fnmatchcase
    from scripts.lean_slots import claude_config

    workspace = workspace.resolve(strict=True)
    candidate_root = candidate_root.resolve(strict=True)

    def local_file(path: Path) -> Path:
        # Do not follow a selected marker, inventory, or MCP file out of its
        # named location (including symlink aliases within the workspace).
        if path.resolve(strict=True) != path or not path.is_file():
            raise SlotError("explicit workspace file is not at its named location")
        return path

    registry = workspace / ".lean-coordinators"
    marker = read_json(local_file(registry / "public-primary.json"))
    name, pin = marker.get("coordinator"), marker.get("toolchain")
    if (not isinstance(name, str) or name in {"", ".", ".."}
            or Path(name).name != name or not isinstance(pin, str)
            or not pin.startswith("leanprover/lean4:v")):
        raise SlotError("invalid explicit workspace primary marker")
    selected = registry / name / "SK_EFT_Hawking"
    # Bind the already selected public root to the canonical registration.
    patterns = read_json(local_file(registry / "live-checkouts.json")).get("checkouts")
    if not isinstance(patterns, list) or not all(isinstance(p, str) for p in patterns):
        raise SlotError("invalid explicit workspace checkout registration")
    if not any(len(parts) == 3 and parts[0] == ".lean-coordinators"
               and fnmatchcase(name, parts[1]) and parts[2] == "SK_EFT_Hawking"
               for parts in (Path(pattern).parts for pattern in patterns)):
        raise SlotError("explicit workspace public primary is not registered")
    if local_file(selected / "lean/lean-toolchain").read_text().strip() != pin:
        raise SlotError("explicit workspace primary pin does not match its marker")

    relative_inventory = "config/lean-slots.public.json"
    candidate = Inventory.load(local_file(candidate_root / relative_inventory))
    actual = Inventory.load(local_file(selected / relative_inventory))
    if (candidate.repo_role != "public" or actual.repo_role != "public"
            or candidate.repo_root != candidate_root or actual.repo_root != selected
            or candidate.raw != actual.raw):
        raise SlotError("explicit workspace and candidate inventories do not match")

    relative = Path(str(candidate.raw.get("config", {}).get("claude_mcp", ".mcp.json")))
    if relative.is_absolute() or ".." in relative.parts:
        raise SlotError("explicit MCP config must be workspace-relative")
    # The file belongs to the workspace, not the selected coordinator folder.
    live = local_file(workspace / relative)
    try:
        state, _ = claude_config.block_state(json.loads(live.read_text()), candidate)
    except (OSError, ValueError, SlotError):
        # Never include the operator's MCP contents or classifier detail in a failure.
        raise SlotError("explicit workspace MCP configuration could not be classified") from None
    return state


def test_the_live_workspace_mcp_config_classifies_without_raising() -> None:
    """Production-seeded: run the classifier over the operator's real file, if present."""
    from scripts.lean_slots import claude_config

    explicit = os.environ.get("SKEFT_LIVE_WORKSPACE")
    if explicit is not None:
        if not explicit:
            pytest.fail("explicit live workspace context is empty")
        try:
            state = _explicit_live_workspace_state(
                Path(explicit), Path(__file__).resolve().parents[1]
            )
        except (OSError, ValueError, RuntimeError, KeyError, TypeError, AttributeError):
            pytest.fail("explicit live workspace context is missing, invalid or mismatched",
                        pytrace=False)
    else:
        inventory = Inventory.load()
        live = Controller(inventory, create_state=False).claude_mcp_path()
        if not live.exists():
            pytest.skip("no workspace Claude MCP configuration on this host")
        state, _ = claude_config.block_state(json.loads(live.read_text()), inventory)
    assert state in {"current", "not activated", "partial", "drifted"}


@pytest.fixture()
def explicit_workspace(tmp_path):
    from scripts.lean_slots import claude_config

    root = Path(__file__).resolve().parents[1]
    inventory = (root / "config/lean-slots.public.json").read_text()
    candidate = tmp_path / "standalone" / "SK_EFT_Hawking"
    workspace = tmp_path / "live"
    registry = workspace / ".lean-coordinators"
    selected = registry / "selected" / "SK_EFT_Hawking"
    for repo in (candidate, selected):
        (repo / "config").mkdir(parents=True)
        (repo / "config/lean-slots.public.json").write_text(inventory)
    pin = PIN
    (selected / "lean").mkdir()
    (selected / "lean/lean-toolchain").write_text(pin)
    (registry / "public-primary.json").write_text(json.dumps(
        {"coordinator": "selected", "toolchain": pin}
    ))
    (registry / "live-checkouts.json").write_text(json.dumps(
        {"checkouts": [".lean-coordinators/*/SK_EFT_Hawking"]}
    ))
    live = workspace / ".mcp.json"
    inv = Inventory.load(candidate / "config/lean-slots.public.json")
    live.write_text(json.dumps({"mcpServers": claude_config.managed_servers(inv)}))
    # A coordinator's parent is NOT the actual workspace.
    (selected.parent / ".mcp.json").write_text("not JSON")
    return workspace, candidate, selected


def test_explicit_workspace_classification_is_read_only(explicit_workspace, monkeypatch):
    workspace, candidate, selected = explicit_workspace
    state_dir = workspace / "not-a-runtime"
    monkeypatch.setenv("LEAN_SLOT_CONFIG", str(workspace / "absent.json"))
    monkeypatch.setenv("LEAN_SLOT_STATE_DIR", str(state_dir))
    snapshot = {p: p.read_bytes() for p in workspace.rglob("*") if p.is_file()}
    assert _explicit_live_workspace_state(workspace, candidate) == "current"
    assert snapshot == {p: p.read_bytes() for p in workspace.rglob("*") if p.is_file()}
    assert not state_dir.exists()
    # Existing classifier still identifies drift as drift, not a failed lifecycle.
    (workspace / ".mcp.json").write_text('{"mcpServers": {"skeft_wt1": {}}}')
    assert _explicit_live_workspace_state(workspace, candidate) == "partial"


@pytest.mark.parametrize("case", [
    "missing_mcp", "malformed_mcp", "missing_marker", "marker_escape",
    "missing_registration", "unregistered", "wrong_pin", "inventory_mismatch",
    "selected_symlink", "mcp_symlink", "config_escape", "candidate_root",
])
def test_explicit_workspace_refuses_invalid_context(explicit_workspace, case):
    workspace, candidate, selected = explicit_workspace
    registry = selected.parent.parent
    live = workspace / ".mcp.json"
    marker = registry / "public-primary.json"
    registration = registry / "live-checkouts.json"
    inventories = [root / "config/lean-slots.public.json" for root in (candidate, selected)]
    if case == "missing_mcp":
        live.unlink()
    elif case == "malformed_mcp":
        live.write_text('{"mcpServers": []}')
    elif case == "missing_marker":
        marker.unlink()
    elif case == "marker_escape":
        value = json.loads(marker.read_text())
        value["coordinator"] = "../selected"
        marker.write_text(json.dumps(value))
    elif case == "missing_registration":
        registration.unlink()
    elif case == "unregistered":
        registration.write_text('{"checkouts": [".lean-coordinators/*/*"]}')
    elif case == "wrong_pin":
        (selected / "lean/lean-toolchain").write_text("leanprover/lean4:v4.32.0")
    elif case == "inventory_mismatch":
        raw = json.loads(inventories[1].read_text())
        raw["slots"]["1"]["proxy_port"] += 1
        inventories[1].write_text(json.dumps(raw))
    elif case == "selected_symlink":
        moved = selected.with_name("backup")
        selected.rename(moved)
        selected.symlink_to(moved, target_is_directory=True)
    elif case == "mcp_symlink":
        moved = workspace.parent / "external.json"
        live.rename(moved)
        live.symlink_to(moved)
    elif case == "config_escape":
        for path in inventories:
            raw = json.loads(path.read_text())
            raw["config"]["claude_mcp"] = "../outside.json"
            path.write_text(json.dumps(raw))
    elif case == "candidate_root":
        for path in inventories:
            raw = json.loads(path.read_text())
            raw["repo_root"] = "../.."
            path.write_text(json.dumps(raw))
    with pytest.raises((OSError, SlotError)):
        _explicit_live_workspace_state(workspace, candidate)


def test_live_workspace_explicit_missing_fails_instead_of_skipping(explicit_workspace, monkeypatch):
    workspace, candidate, selected = explicit_workspace
    monkeypatch.setenv("SKEFT_LIVE_WORKSPACE", str(workspace / "missing"))
    with pytest.raises(pytest.fail.Exception, match="explicit live workspace"):
        test_the_live_workspace_mcp_config_classifies_without_raising()
    monkeypatch.delenv("SKEFT_LIVE_WORKSPACE")
    monkeypatch.setenv("LEAN_SLOT_CONFIG", str(candidate / "config/lean-slots.public.json"))
    monkeypatch.setenv("LEAN_SLOT_STATE_DIR", str(candidate.parent / "fixture-state"))
    with pytest.raises(pytest.skip.Exception, match="no workspace Claude MCP"):
        test_the_live_workspace_mcp_config_classifies_without_raising()
    assert not (candidate.parent / "fixture-state").exists()
