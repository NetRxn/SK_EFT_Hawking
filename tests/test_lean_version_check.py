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
    packages = workspace / "Substrate/lean/.lake/packages"
    packages.mkdir()
    (packages / ".DS_Store").touch()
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
    package = workspace / "Substrate/lean/.lake/packages/dep/.lake/build/lib/lean/Nested/Dep.olean"
    package.parent.mkdir(parents=True)
    package.write_bytes(b"olean\x02\x01" + OLD.encode() + b"\0" * 80)
    check(workspace, code=1, says=f"compiled by Lean {OLD}")


def test_uncompiled_checkout_fails(workspace):
    shutil.rmtree(workspace / "Substrate/lean/.lake")
    check(workspace, code=1, says="FAIL checkout Substrate has no compiled files")


def test_listed_checkout_that_is_missing_fails(workspace):
    shutil.rmtree(workspace / "Substrate")
    check(workspace, code=1, says="FAIL live-checkouts.json: Substrate matches no checkout")


@pytest.mark.parametrize("name,text", [
    (".mcp.json", '{{"mcpServers": {{"s": {{"args": ["--lean-project-path", "{path}"]}}}}}}'),
    (".codex/config.toml", 'args = ["--lean-project-path", "{path}"]'),
    (".codex/config.toml", "args = ['--lean-project-path={path}']"),
    (".mcp.json", '{{"env": {{"LEAN_PROJECT_PATH": "{path}"}}}}'),
])
def test_configured_server_on_an_old_checkout_fails(workspace, name, text):
    old = workspace / "elsewhere"
    pin(old, OLD)
    (workspace / name).parent.mkdir(exist_ok=True)
    (workspace / name).write_text(text.format(path=old / "lean"))
    check(workspace, code=1, says=f"FAIL {name} starts a server on leanprover/lean4:v{OLD}")


def fake_tools(tmp_path: Path, processes: list[str], lsof: str = "exit 1") -> dict[str, str]:
    """Stand-ins for `ps`, listing pids from 42 up, and for `lsof`."""
    tools = tmp_path / "tools"
    tools.mkdir()
    table = "\n".join(f"  {pid} {command}" for pid, command in enumerate(processes, 42))
    for name, body in (("ps", f"cat <<'EOF'\n{table}\nEOF"), ("lsof", lsof)):
        (tools / name).write_text(f"#!/bin/sh\n{body}\n")
        (tools / name).chmod(0o755)
    return {"PATH": f"{tools}:{os.environ['PATH']}"}


def lean(version: str) -> str:
    return f"/home/x/toolchains/leanprover--lean4---v{version}/bin/lean"


def test_old_lean_process_that_names_the_workspace_fails(workspace):
    env = fake_tools(workspace, [f"{lean(OLD)} --worker {workspace}/x", f"{lean(NEW)} {workspace}/y"])
    out = check(workspace, code=1, says=f"FAIL process 42 runs Lean {OLD}", env=env)
    assert "2 processes" in out and "process 43" not in out


@pytest.mark.parametrize("inside", [True, False])
def test_old_lean_process_without_a_path_is_found_by_its_folder(workspace, inside):
    folder = workspace / "Substrate" if inside else "/elsewhere"
    env = fake_tools(workspace, [f"{lean(OLD)} --server"], f"printf 'p42\\nfcwd\\nn{folder}\\n'")
    check(workspace, code=int(inside), says=f"FAIL process 42 runs Lean {OLD}" if inside else "", env=env)


def test_shell_that_only_mentions_old_lean_is_ignored(workspace):
    pin(workspace / "old", OLD)
    env = fake_tools(workspace, [f"/bin/zsh -c grep x {lean(OLD)} {workspace}/log",
                                 f"/bin/zsh -c lean-lsp-mcp --lean-project-path {workspace}/old/lean"])
    check(workspace, code=0, env=env)


@pytest.mark.parametrize("command", ["/venv/bin/python /venv/bin/lean-lsp-mcp --lean-project-path {}",
                                     "/venv/bin/lean-lsp-mcp --lean-project-path={}"])
def test_server_process_on_an_old_checkout_fails(workspace, command):
    pin(workspace / "old", OLD)
    env = fake_tools(workspace, [command.format(workspace / "old/lean")])
    check(workspace, code=1, says="FAIL server process 42 serves a checkout on", env=env)


@pytest.mark.parametrize("version", [OLD, NEW])
def test_slot_port_is_judged_by_the_checkout_serving_it(workspace, version):
    config = workspace / PRIMARY / "config/lean-slots.public.json"
    config.parent.mkdir()
    config.write_text('{"slots": {"1": {"proxy_port": 8761}}}')
    pin(workspace / "server", version)
    lsof = (f'case "$*" in *-tiTCP:8761*) echo 77;; '
            f"*'-p 77'*) printf 'p77\\nfcwd\\nn{workspace}/server\\n';; *) exit 1;; esac")
    env = fake_tools(workspace, [], lsof)
    out = check(workspace, code=int(version == OLD), env=env)
    assert "1 processes and ports" in out and ("FAIL port 8761" in out) is (version == OLD)


def test_failing_lsof_cannot_pass(workspace):
    env = fake_tools(workspace, [f"{lean(NEW)} --server"], "echo broken >&2; exit 1")
    check(workspace, code=1, says="FAIL processes and ports could not be checked: lsof failed: broken", env=env)
    check(workspace, "--candidate", str(workspace / PRIMARY), code=0, says="WARN processes and ports", env=env)


@pytest.mark.parametrize("folder", ["build/lib/lean/Closed", "packages", "packages/dep/.lake/build/lib/lean"])
def test_unreadable_build_folder_cannot_pass(workspace, folder):
    if os.geteuid() == 0:
        pytest.skip("root can read every folder")
    closed = workspace / "Substrate/lean/.lake" / folder
    closed.mkdir(parents=True)
    closed.chmod(0)
    try:
        check(workspace, code=1, says="FAIL checkout Substrate could not be checked")
        check(workspace, "--candidate", str(workspace / "Substrate"), code=1, says="FAIL checkout Substrate")
        check(workspace, "--candidate", str(workspace / PRIMARY), code=0, says="WARN checkout Substrate")
    finally:
        closed.chmod(0o755)


def test_unstamped_or_nightly_file_fails(workspace):
    (workspace / "Substrate/lean/.lake/build/lib/lean/B.olean").write_bytes(b"")
    compiled(workspace / "Substrate", f"{NEW}-nightly-2026-12-01", "C.olean")
    out = check(workspace, code=1, says="compiled by Lean unknown")
    assert f"compiled by Lean {NEW}-nightly-2026-12-01" in out


def test_candidate_without_a_pin_fails(workspace):
    (workspace / "Substrate/lean/lean-toolchain").unlink()
    check(workspace, "--candidate", str(workspace / "Substrate"), code=1, says="FAIL checkout Substrate pins no pin file")


def test_checkout_that_lost_its_pin_fails(workspace):
    lost = workspace / REGISTRY / "other/Substrate"
    lost.mkdir(parents=True)
    git(lost, "init", "-q")
    compiled(lost, NEW)
    check(workspace, code=1, says="other/Substrate pins no pin file")


def test_newer_pin_fetched_elsewhere_is_reported(workspace):
    other = workspace / "Substrate"
    pin(other, "4.40.0")
    git(other, "init", "-q")
    git(other, "add", "lean/lean-toolchain")
    git(other, "commit", "-qm", "bump")
    git(other, "update-ref", "refs/remotes/origin/main", "HEAD")
    pin(other, NEW)
    check(workspace, code=1, says="has fetched an origin/main on leanprover/lean4:v4.40.0")


def test_pin_comes_from_main_and_not_the_working_file(workspace):
    pin(workspace / PRIMARY, OLD)
    check(workspace, code=1, says=f"FAIL checkout {PRIMARY} pins leanprover/lean4:v{OLD}")


def test_candidate_is_judged_by_its_own_pin(workspace):
    gate = workspace / REGISTRY / "gate/Substrate"
    pin(gate, "4.40.0")
    compiled(gate, "4.40.0")
    check(workspace, code=1, says="gate/Substrate pins")
    env = fake_tools(workspace, [f"{lean('4.40.0')} {gate}/x"])
    out = check(workspace, "--candidate", str(gate), code=0, says="WARN the candidate pins", env=env)
    assert out.count("WARN") == 1
    compiled(gate, NEW, "Stale.olean")
    check(workspace, "--candidate", str(gate), code=1, says=f"has 1 files compiled by Lean {NEW}")


def test_candidate_that_is_not_listed_is_still_checked(workspace):
    gate = workspace / "unlisted"
    pin(gate, NEW)
    compiled(gate, OLD)
    check(workspace, "--candidate", str(gate), code=1, says=f"FAIL checkout unlisted has 1 files compiled by Lean {OLD}")


def test_drift_elsewhere_only_warns_in_a_gate(workspace):
    compiled(workspace / "Substrate", OLD)
    pin(workspace / REGISTRY / "new/Substrate", NEW)  # A clone whose build has not been copied yet.
    marker = workspace / REGISTRY / "public-primary.json"
    marker.write_text(marker.read_text().replace(NEW, "4.40.0"))
    check(workspace, code=1, says="FAIL the pins disagree")
    out = check(workspace, "--candidate", str(workspace / PRIMARY), code=0, says="WARN the pins disagree")
    assert f"WARN checkout Substrate has 1 files compiled by Lean {OLD}" in out
    assert "WARN checkout .lean-coordinators/new/Substrate has no compiled files" in out


def test_primary_record_that_disagrees_with_main_cannot_pass(workspace):
    marker = workspace / REGISTRY / "public-primary.json"
    marker.write_text(marker.read_text().replace(NEW, OLD))
    check(workspace, code=1, says="FAIL the pins disagree")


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


@pytest.mark.parametrize("text", ["{", '{"plugins": {"qa@local": [{}]}}'])
def test_unusable_plugin_list_only_warns(workspace, text):
    (workspace / "installed.json").write_text(text)
    check(workspace, code=0, says="WARN installed plugins could not be compared")


def test_standalone_checkout_has_nothing_to_compare(tmp_path):
    script = tmp_path / "alone/scripts/lean_version_check.py"
    script.parent.mkdir(parents=True)
    shutil.copyfile(SCRIPT, script)
    done = subprocess.run([sys.executable, "-B", str(script)], capture_output=True, text=True)
    assert done.returncode == 0 and "no managed workspace" in done.stdout, done
