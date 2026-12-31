"""A managed workspace accepts slot commands only from its selected primary."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
PIN = "leanprover/lean4:v4.36.0"
OLD = "leanprover/lean4:v4.32.0"
SELECTED = "candidate-test"
SLOT = ("--slot", "2")
MUTATIONS = [
    ("supervisor", "start"),
    ("supervisor", "probe"),
    ("acquire", *SLOT, "--client", "claude", "--base-ref", "main"),
    ("prepare", *SLOT), ("heartbeat", *SLOT), ("ready", *SLOT), ("absorb", *SLOT),
    ("release", *SLOT), ("reclaim", *SLOT), ("_proxy", *SLOT),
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


@pytest.mark.parametrize("args", MUTATIONS)
def test_only_the_selected_primary_may_mutate(managed, args):
    ordinary, selected, _ = managed
    invoke(selected, args, allowed=True)
    assert "refusing" in invoke(ordinary, args, allowed=False)


@pytest.mark.parametrize("args", INSPECTIONS)
def test_inspection_and_shutdown_work_everywhere(managed, args):
    ordinary, _, marker = managed
    (ordinary / "lean/lean-toolchain").write_text(OLD)
    marker.unlink()
    invoke(ordinary, args, allowed=True)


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
def test_missing_or_invalid_selection_blocks_every_checkout(managed, text):
    ordinary, selected, marker = managed
    marker.unlink() if text is None else marker.write_text(text)
    for repo in (ordinary, selected):
        for args in (("supervisor", "start"), ("build",)):
            invoke(repo, args, allowed=False)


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


@pytest.mark.parametrize("args", [*MUTATIONS, ("build",)])
def test_standalone_checkout_is_unaffected(tmp_path, args):
    repo = checkout(tmp_path / "alone")
    invoke(repo, args, allowed=True)
    if args == ("build",):
        for inspection in INSPECTIONS:
            invoke(repo, inspection, allowed=True)
