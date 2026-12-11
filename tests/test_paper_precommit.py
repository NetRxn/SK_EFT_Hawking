"""Exercise paper preflight against the Git index, including partial staging."""

from pathlib import Path
import json
import os
import subprocess
import sys

import pytest


ROOT = Path(__file__).resolve().parents[1]
CHECK = ROOT / "scripts" / "paper_precommit.py"
DRAFT = Path("papers/L1/paper_draft.tex")
METADATA = DRAFT.with_name("bundle_metadata.json")


def git(repo, *args):
    # Do not let a real hook's exported Git variables control the test repository.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    return subprocess.run(
        ["git", "-c", "core.hooksPath=/dev/null", *args],
        cwd=repo, env=env, check=True, capture_output=True,
    )


@pytest.fixture
def repo(tmp_path):
    git(tmp_path, "init", "-q")
    draft = tmp_path / DRAFT
    draft.parent.mkdir(parents=True)
    draft.write_text(
        "\\begin{abstract}\nShort text.\n\\end{abstract}\n"
        "Inherited---debt.\nA clean line.\n", encoding="utf-8",
    )
    (tmp_path / METADATA).write_text(json.dumps({
        "length_target": {
            "abstract_ceiling": {"unit": "words", "ceiling": 3, "source_verified": False},
        },
    }), encoding="utf-8")
    git(tmp_path, "add", ".")
    git(tmp_path, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
        "commit", "-qm", "Baseline")
    return tmp_path


def change(repo, path, old, new):
    target = repo / path
    text = target.read_text(encoding="utf-8")
    assert old in text
    target.write_text(text.replace(old, new), encoding="utf-8")


def run(repo, *flags):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    return subprocess.run([sys.executable, str(CHECK), *flags], cwd=repo,
                          env=env, capture_output=True, text=True, check=False)


def test_unrelated_or_unstaged_does_not_run(repo):
    (repo / "README.md").write_text("Outside scope---not blocked.\n")
    change(repo, DRAFT, "A clean line.", "Unstaged—dash.")
    git(repo, "add", "README.md")
    result = run(repo)
    assert (result.returncode, result.stderr) == (0, "")


@pytest.mark.parametrize("punctuation", ["---", "—"])
def test_staged_prose_blocks_even_if_worktree_was_fixed(repo, punctuation):
    change(repo, DRAFT, "A clean line.", f"New{punctuation}dash.")
    git(repo, "add", str(DRAFT))
    change(repo, DRAFT, f"New{punctuation}dash.", "Correct in the worktree only.")
    result = run(repo)
    assert result.returncode == 1
    assert f"{DRAFT}:5:" in result.stderr
    assert f"{DRAFT}:4:" not in result.stderr
    assert run(repo, "--hook").returncode == 10


def test_comment_and_en_dash_do_not_block(repo):
    change(repo, DRAFT, "A clean line.", "Bose--Einstein. % note---only —")
    git(repo, "add", str(DRAFT))
    result = run(repo)
    assert (result.returncode, result.stderr) == (0, "")


def test_changed_abstract_warns_from_index_and_never_blocks(repo):
    change(repo, DRAFT, "Short text.", "One two three four words.")
    git(repo, "add", str(DRAFT))
    change(repo, DRAFT, "One two three four words.", "Short text.")
    result = run(repo)
    assert result.returncode == 0
    assert "5 words exceeds declared ceiling 3" in result.stderr
    assert "venue ceiling unverified" in result.stderr


def test_edited_ceiling_warns_without_a_tex_edit(repo):
    change(repo, METADATA, '"ceiling": 3', '"ceiling": 1')
    git(repo, "add", str(METADATA))
    result = run(repo)
    assert result.returncode == 0
    assert "2 words exceeds declared ceiling 1" in result.stderr


def test_existing_figure_source_and_unregistered_asset(repo):
    root = repo / "papers/I2/figures"
    root.mkdir(parents=True)
    (root / "i2_fig1_categorical_hierarchy.png").write_bytes(b"fixture, not inspected")
    (root / "new.svg").write_text("<svg/>", encoding="utf-8")
    git(repo, "add", "papers/I2")
    result = run(repo)
    assert result.returncode == 0
    assert "i2_fig1_categorical_hierarchy.png: registered source estimates" in result.stderr
    assert "(< 8 pt)" in result.stderr
    assert "new.svg: no registered Plotly source" in result.stderr


def test_shared_hook_dispatches_to_linked_worktree(repo, tmp_path):
    import shlex

    worktree = tmp_path.parent / "linked"
    git(repo, "worktree", "add", "--detach", str(worktree), "HEAD")
    scripts = worktree / "scripts"
    scripts.mkdir()
    # Use the same Python as the test harness; execute the real probe in the
    # linked cwd even though the shared wrapper starts from the primary.
    (scripts / "paper_precommit.py").write_text(
        f"import os, sys\nos.execv({sys.executable!r}, "
        f"[{sys.executable!r}, {str(CHECK)!r}, *sys.argv[1:]])\n"
    )
    hooks = tmp_path.parent / "hooks"
    hooks.mkdir()
    sync = ROOT / "scripts" / "pre-commit-sync.sh"
    hook = hooks / "pre-commit"
    hook.write_text(f"#!/bin/sh\ncd {shlex.quote(str(repo))}\nexec bash {shlex.quote(str(sync))}\n")
    hook.chmod(0o755)
    change(worktree, DRAFT, "A clean line.", "Linked---staged.")
    git(worktree, "add", str(DRAFT))
    result = subprocess.run([
        "git", "-c", f"core.hooksPath={hooks}", "-c", "user.name=Fixture",
        "-c", "user.email=fixture@example.invalid", "commit", "-qm", "Must block",
    ], cwd=worktree, capture_output=True, text=True, check=False)
    assert result.returncode == 1
    assert f"{DRAFT}:5:" in result.stderr
    assert git(repo, "status", "--porcelain").stdout == b""
