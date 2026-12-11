"""End-to-end Git selection, candidate verdicts and working-tree integrity."""
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import verify_scope
import validate
from validation import _config
from validation._registry import CheckResult, CheckSpec, Detail


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, check=True)


@pytest.fixture
def repo(tmp_path, monkeypatch):
    git(tmp_path, "init", "-q", "-b", "main")
    git(tmp_path, "config", "user.name", "Selection test")
    git(tmp_path, "config", "user.email", "test@localhost")
    (tmp_path / "base.md").write_text("base")
    git(tmp_path, "add", "base.md")
    git(tmp_path, "commit", "-qm", "base")
    monkeypatch.setattr(verify_scope, "REPO", tmp_path)
    return tmp_path


def test_local_selection_tracks_both_sides_and_untracked_files(repo):
    (repo / "notebooks").mkdir()
    git(repo, "mv", "base.md", "notebooks/renamed space.ipynb")
    (repo / "tests/e2e").mkdir(parents=True)
    (repo / "tests/e2e/new Ω.py").write_text("")
    paths, _ = verify_scope._changes(None)
    assert set(paths) == {"base.md", "notebooks/renamed space.ipynb", "tests/e2e/new Ω.py"}


def test_staged_edit_reverted_only_in_worktree_is_selected(repo):
    path = repo / "base.md"
    path.write_text("candidate")
    git(repo, "add", "base.md")
    path.write_text("base")
    assert verify_scope._changes(None)[0] == ["base.md"]


def test_clean_branch_and_explicit_mixed_range(repo):
    assert verify_scope._changes(None)[0] == []
    git(repo, "switch", "-qc", "topic")
    git(repo, "rm", "base.md")
    git(repo, "commit", "-qm", "delete")
    assert verify_scope._changes(None)[0] == ["base.md"]
    (repo / "untracked").write_text("test")
    assert verify_scope._changes("main")[0] == ["base.md", "untracked"]


def test_bad_revision_fails_even_with_local_changes(repo):
    (repo / "untracked").touch()
    assert verify_scope.main(["--since", "invalid-revision-269", "--plan"]) != 0


def test_snapshot_compares_already_dirty_file_bytes(repo):
    path = repo / "base.md"
    path.write_text("first change")
    before = verify_scope._tree_state()
    path.write_text("second change")
    assert before != verify_scope._tree_state()


def test_linked_checkout_refuses_authoritative_build(repo, tmp_path_factory, monkeypatch):
    linked = tmp_path_factory.mktemp("checkout") / "linked"
    git(repo, "worktree", "add", "--detach", str(linked))
    monkeypatch.setattr(verify_scope, "REPO", linked)
    with pytest.raises(ValueError, match="primary checkout"):
        verify_scope._require_build_checkout()


@pytest.mark.parametrize("measured,other_pass,floor,expected", [
    (True, True, 2, 0), (False, True, 1, 1), (True, False, 2, 1), (True, True, 3, 1),
])
def test_candidate_preserves_measurement_and_ci_floor(monkeypatch, measured, other_pass, floor, expected):
    results = {"readiness_submission_gate": CheckResult(passed=False, measured=measured,
               details=[Detail("D1", False, "submission pending", submission_only=True)]),
               "other": CheckResult(passed=other_pass)}
    specs = [CheckSpec(name=n, description=n, func=lambda: None) for n in results]
    monkeypatch.setattr(validate, "_CHECKS", specs)
    monkeypatch.setattr(validate, "run_checks", lambda **kwargs: results)
    monkeypatch.setattr(validate._H, "ensure_lean_deps_fresh", lambda: (False, "fixture"))
    monkeypatch.setattr(_config, "CI_MIN_CHECKS_RUN", floor)
    assert validate.main(["--ci", "--candidate", "--json"]) == expected


@pytest.mark.parametrize("results", [{}, {"probe": CheckResult(passed=True, measured=False)}])
def test_required_selected_check_must_measure(monkeypatch, results):
    monkeypatch.setattr(validate, "_CHECKS", [CheckSpec(name="probe", description="probe", func=lambda: None)])
    monkeypatch.setattr(validate, "run_checks", lambda **kwargs: results)
    assert validate.main(["--check", "probe", "--require-measured", "--json"]) == 1

def test_runner_owns_pytest_selection(repo, monkeypatch):
    from types import SimpleNamespace
    seen = []
    original = verify_scope.subprocess.run

    def record_child(command, **kwargs):
        if command[0] == "uv":
            seen.append(kwargs["env"])
            return SimpleNamespace(returncode=0)
        return original(command, **kwargs)

    monkeypatch.setenv("PYTEST_ADDOPTS", "-k one_case")
    monkeypatch.setattr(verify_scope, "_plan", lambda paths, profiles: (
        [("browser", ["uv", "run", "python", "-m", "pytest", "-m", "e2e", "tests/e2e"])], []))
    monkeypatch.setattr(verify_scope.subprocess, "run", record_child)
    assert verify_scope.main(["--profile", "frontend"]) == 0
    assert len(seen) == 1 and "PYTEST_ADDOPTS" not in seen[0]
    assert seen[0]["SKEFT_REQUIRE_BROWSER"] == "1"

def test_candidate_verifies_snapshot_before_readers_and_executes_notebooks():
    commands = [argv for _, argv in verify_scope._merge_plan()]
    build = next(i for i, argv in enumerate(commands) if "scripts/slotctl.py" in argv)
    snapshot = next(i for i, argv in enumerate(commands) if "scripts/extract_lean_deps.py" in argv and "--check" in argv)
    readers = next(i for i, argv in enumerate(commands) if "scripts/validate.py" in argv)
    assert build < snapshot < readers
    assert any("notebook_exec" in argv and "--force-notebooks" in argv for argv in commands)
