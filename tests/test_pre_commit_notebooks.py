"""Exercise the staged notebook hook through real Git indexes and a recording uv."""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest


HOOK = Path(__file__).resolve().parents[1] / "scripts" / "pre-commit-notebooks.sh"


def git(repo, *args, **kwargs):
    return subprocess.run(["git", "-C", repo, *args], check=True, **kwargs)


@pytest.fixture
def repository(tmp_path, monkeypatch):
    repo = tmp_path / "primary"
    git(tmp_path, "init", "-q", "-b", "main", repo)
    git(repo, "config", "user.email", "test@example.org")
    git(repo, "config", "user.name", "Test")
    git(repo, "config", "core.hooksPath", str(repo / ".git/hooks"))
    (repo / "scripts").mkdir()
    shutil.copy2(HOOK, repo / "scripts" / HOOK.name)
    git(repo, "add", "scripts")
    git(repo, "commit", "-qm", "hook fixture")

    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    uv = bin_dir / "uv"
    uv.write_text(
        f"#!{sys.executable}\n"
        "import json, os, sys\n"
        "from pathlib import Path\n"
        "assert sys.argv[1:5] == ['run', 'jupyter', 'nbconvert', '--to']\n"
        "assert '--execute' in sys.argv and '--stdin' in sys.argv and '--stdout' in sys.argv\n"
        "body = sys.stdin.read()\n"
        "with Path(os.environ['CALLS']).open('a') as out:\n"
        "    print(json.dumps([str(Path.cwd()), body]), file=out)\n"
        "if body == 'broken':\n"
        "    print('kernel error from the first execution', file=sys.stderr)\n"
        "    sys.exit(1)\n"
    )
    uv.chmod(0o755)
    monkeypatch.setenv("PATH", str(bin_dir) + os.pathsep + os.environ["PATH"])
    monkeypatch.setenv("CALLS", str(tmp_path / "calls"))
    return repo


def calls(repo):
    log = repo.parent / "calls"
    return [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []


def run_hook(repo):
    return subprocess.run([repo / "scripts" / HOOK.name], cwd=repo, capture_output=True,
                          text=True)


def test_linked_commit_executes_only_renamed_staged_bytes(repository):
    primary = repository
    (primary / "before.ipynb").write_text("index contents")
    git(primary, "add", "before.ipynb")
    git(primary, "commit", "-qm", "original")
    linked = primary.parent / "linked"
    git(primary, "worktree", "add", "-qb", "topic", linked)
    dest = Path("notebook examples") / "moved Ω.ipynb"
    (linked / dest.parent).mkdir()
    git(linked, "mv", "before.ipynb", dest)
    (linked / dest).write_text("unstaged edit")
    # Model the shared pre-commit wrapper walking from its own location
    # back to the primary checkout before invoking the repository hook.
    wrapper = primary / ".git/hooks/pre-commit"
    wrapper.write_text('#!/bin/sh\ncd "$(dirname "$0")/../.." || exit 1\n'
                       'exec ./scripts/pre-commit-notebooks.sh\n')
    wrapper.chmod(0o755)
    git(linked, "commit", "-qm", "rename")
    assert calls(primary) == [[str((linked / dest.parent).resolve()), "index contents"]]
    assert (linked / dest).read_text() == "unstaged edit"


def test_failure_runs_once_and_reports_original_diagnostic(repository):
    repo = repository
    (repo / "a.ipynb").write_text("broken")
    (repo / "b.ipynb").write_text("valid")
    git(repo, "add", ".")
    result = run_hook(repo)
    assert result.returncode != 0
    assert "kernel error from the first execution" in result.stderr
    assert calls(repo) == [[str(repo.resolve()), "broken"], [str(repo.resolve()), "valid"]]


def test_deleted_and_unstaged_notebooks_do_not_execute(repository):
    repo = repository
    (repo / "removed.ipynb").write_text("old")
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "original")
    git(repo, "rm", "-q", "removed.ipynb")
    (repo / "untracked.ipynb").write_text("untracked")
    assert run_hook(repo).returncode == 0
    assert calls(repo) == []


@pytest.mark.slow
def test_staged_python_kernel_imports_this_checkout_and_preserves_user_path(repository, monkeypatch):
    import nbformat

    repo = repository
    foreign = repo.parent / "another checkout"
    for location, marker in [(repo, "selected"), (foreign, "foreign")]:
        (location / "src").mkdir(parents=True)
        (location / "src/__init__.py").write_text(f"marker = {marker!r}")
    (foreign / "user_extension.py").write_text("available = True")
    (repo / "pyproject.toml").write_text('[project]\nname = "hook-test"\nversion = "0.1.0"\n')
    # Use the actual project runner and current Python environment for this
    # kernel. Synchronizing a disposable project's dependencies would change it.
    (repo.parent / "bin/uv").unlink()
    monkeypatch.setenv("UV_NO_SYNC", "1")
    monkeypatch.setenv("UV_OFFLINE", "1")
    monkeypatch.setenv("UV_PROJECT_ENVIRONMENT", sys.prefix)
    monkeypatch.setenv("UV_CACHE_DIR", str(repo.parent / "uv-cache"))
    monkeypatch.setenv("PYTHONPATH", str(foreign), prepend=os.pathsep)
    nested = repo / "notebooks" / "experiment"
    nested.mkdir(parents=True)
    notebook = nbformat.v4.new_notebook(cells=[nbformat.v4.new_code_cell(
        "from pathlib import Path\n"
        "import src, user_extension\n"
        "assert src.marker == 'selected', src.__file__\n"
        "assert user_extension.available\n"
        "Path('executed').write_text(src.marker)"
    )])
    file = nested / "staged.ipynb"
    nbformat.write(notebook, file)
    git(repo, "add", file)
    file.write_text("invalid unstaged bytes")
    result = run_hook(repo)
    assert result.returncode == 0, result.stderr
    assert (nested / "executed").read_text() == "selected"
    assert file.read_text() == "invalid unstaged bytes"
