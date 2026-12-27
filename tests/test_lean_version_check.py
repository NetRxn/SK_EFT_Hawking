"""The version check passes on a consistent workspace and names each kind of drift."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/lean_version_check.py"
NEW, OLD = "4.36.0", "4.32.0"
REGISTRY = ".lean-coordinators"
PRIMARY = f"{REGISTRY}/candidate-test/Substrate"


def git(repo: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                   check=True, capture_output=True)


def pin(root: Path, version: str) -> None:
    (root / "lean").mkdir(parents=True, exist_ok=True)
    (root / "lean/lean-toolchain").write_text(f"leanprover/lean4:v{version}\n")


def compiled(root: Path, version: str, name: str = "A.olean") -> None:
    path = root / "lean/.lake/build/lib/lean" / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(b"olean\x02\x01" + version.encode() + b"\0" * 80)


@pytest.fixture()
def workspace(tmp_path: Path) -> Path:
    for relative in ("Substrate", PRIMARY):
        pin(tmp_path / relative, NEW)
        compiled(tmp_path / relative, NEW)
    primary = tmp_path / PRIMARY
    (primary / ".claude/plugins/qa").mkdir(parents=True)
    (primary / ".claude/plugins/qa/rule.md").write_text("current\n")
    git(primary, "init", "-q", "-b", "main")
    git(primary, "add", "lean/lean-toolchain", ".claude")
    git(primary, "commit", "-qm", "base")
    git(primary, "update-ref", "refs/remotes/origin/main", "HEAD")
    (tmp_path / REGISTRY / "public-primary.json").write_text(
        json.dumps({"coordinator": "candidate-test", "toolchain": f"leanprover/lean4:v{NEW}"}))
    (tmp_path / REGISTRY / "live-checkouts.json").write_text(
        json.dumps({"checkouts": ["Substrate", f"{REGISTRY}/*/Substrate"]}))
    return tmp_path


def check(workspace: Path, *args: str, code: int, says: str = "", env: dict | None = None) -> str:
    done = subprocess.run(
        [sys.executable, "-B", str(SCRIPT), "--workspace", str(workspace),
         "--installed-plugins", str(workspace / "installed.json"), *args],
        capture_output=True, text=True, timeout=60, env={**os.environ, **(env or {})})
    assert done.returncode == code and "Traceback" not in done.stderr, done
    assert says in done.stdout, done.stdout
    return done.stdout


def test_consistent_workspace_passes(workspace):
    out = check(workspace, code=0, says=f"Lean {NEW}: 2 live checkouts, 2 compiled files")
    assert "FAIL" not in out and "WARN" not in out
    assert check(workspace, "--quiet", code=0) == ""


def test_checkout_on_an_old_pin_fails(workspace):
    pin(workspace / "Substrate", OLD)
    check(workspace, "--quiet", code=1, says=f"FAIL checkout Substrate pins leanprover/lean4:v{OLD}")


def test_one_old_compiled_file_under_a_current_pin_fails(workspace):
    compiled(workspace / "Substrate", OLD, "Nested/B.olean")
    check(workspace, code=1, says=f"FAIL checkout Substrate has 1 files compiled by Lean {OLD}")


def test_old_package_file_fails(workspace):
    package = workspace / "Substrate/lean/.lake/packages/dep/.lake/build/lib/lean/Dep.olean"
    package.parent.mkdir(parents=True)
    package.write_bytes(b"olean\x02\x01" + OLD.encode() + b"\0" * 80)
    check(workspace, code=1, says=f"compiled by Lean {OLD}")


def test_uncompiled_checkout_fails(workspace):
    shutil.rmtree(workspace / "Substrate/lean/.lake")
    check(workspace, code=1, says="FAIL checkout Substrate has no compiled files")


def test_listed_checkout_that_is_missing_fails(workspace):
    shutil.rmtree(workspace / "Substrate")
    check(workspace, code=1, says="FAIL live-checkouts.json: Substrate matches no Lean checkout")


@pytest.mark.parametrize("name,text", [
    (".mcp.json", '{{"mcpServers": {{"s": {{"args": ["--lean-project-path", "{path}"]}}}}}}'),
    (".codex/config.toml", 'args = ["--lean-project-path", "{path}"]'),
])
def test_configured_server_on_an_old_checkout_fails(workspace, name, text):
    old = workspace / "elsewhere"
    pin(old, OLD)
    (workspace / name).parent.mkdir(exist_ok=True)
    (workspace / name).write_text(text.format(path=old / "lean"))
    check(workspace, code=1, says=f"FAIL {name} starts a server on leanprover/lean4:v{OLD}")


def test_old_lean_process_in_the_workspace_fails(workspace, tmp_path):
    fake = tmp_path / f"toolchains/leanprover--lean4---v{OLD}/bin/lean"
    tools = tmp_path / "tools"
    tools.mkdir()
    (tools / "ps").write_text(f"#!/bin/sh\necho '  42 {fake} --server {workspace}/x'\n")
    (tools / "ps").chmod(0o755)
    check(workspace, code=1, says=f"FAIL process 42 runs Lean {OLD}",
          env={"PATH": f"{tools}:{os.environ['PATH']}"})


def test_candidate_is_judged_by_its_own_pin(workspace):
    gate = workspace / REGISTRY / "gate/Substrate"
    pin(gate, "4.40.0")
    compiled(gate, "4.40.0")
    check(workspace, code=1, says="gate/Substrate pins")
    check(workspace, "--candidate", str(gate), code=0)
    compiled(gate, NEW, "Stale.olean")
    check(workspace, "--candidate", str(gate), code=1, says=f"has 1 files compiled by Lean {NEW}")


def test_primary_record_that_disagrees_with_main_cannot_pass(workspace):
    marker = workspace / REGISTRY / "public-primary.json"
    marker.write_text(marker.read_text().replace(NEW, OLD))
    check(workspace, code=2, says="pins disagree")


@pytest.mark.parametrize("name", ["public-primary.json", "live-checkouts.json"])
def test_missing_workspace_record_cannot_pass(workspace, name):
    (workspace / REGISTRY / name).unlink()
    check(workspace, "--quiet", code=2, says="could not run")


def test_stale_installed_plugin_warns_without_failing(workspace):
    copy = workspace / "cache/qa"
    copy.mkdir(parents=True)
    (copy / "rule.md").write_text("current\n")
    (workspace / "installed.json").write_text(
        json.dumps({"plugins": {"qa@local": [{"installPath": str(copy)}]}}))
    assert "WARN" not in check(workspace, code=0)
    (copy / "rule.md").write_text("old\n")
    check(workspace, code=0, says="WARN plugin qa@local differs from origin/main in Substrate")


def test_standalone_checkout_has_nothing_to_compare(tmp_path):
    script = tmp_path / "alone/scripts/lean_version_check.py"
    script.parent.mkdir(parents=True)
    shutil.copyfile(SCRIPT, script)
    done = subprocess.run([sys.executable, "-B", str(script)], capture_output=True, text=True)
    assert done.returncode == 0 and "no managed workspace" in done.stdout, done
