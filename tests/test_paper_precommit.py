"""Exercise paper preflight against the Git index, including partial staging."""

from pathlib import Path
import json
import os
import shutil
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


@pytest.mark.parametrize("punctuation", ["---", "—", r"\textemdash{}"])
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


@pytest.mark.parametrize("line, blocks", [
    (r"Row ending \\% private---comment", False),
    (r"Yield 90\%---a visible dash", True),
    (r"Control word \textemdashes or line break \\textemdash", False),
])
def test_tex_escapes_and_control_word_boundaries(repo, line, blocks):
    change(repo, DRAFT, "A clean line.", line)
    git(repo, "add", str(DRAFT))
    result = run(repo)
    assert result.returncode == int(blocks), result.stderr


def test_system_python_without_project_packages_enforces_staged_rules(repo):
    # Git GUI and linked-worktree users can have only the OS interpreter.
    interpreter = shutil.which("python3", path=os.defpath)
    if not interpreter:
        pytest.skip("No OS Python interpreter on this host")
    change(repo, DRAFT, "Short text.", "One two three four words.")
    change(repo, DRAFT, "A clean line.", "New---prose.")
    git(repo, "add", str(DRAFT))
    env = {k: v for k, v in os.environ.items()
           if k != "PYTHONPATH" and not k.startswith("GIT_")}
    result = subprocess.run([interpreter, "-S", str(CHECK), "--hook"], cwd=repo,
                            env=env, capture_output=True, text=True)
    assert result.returncode == 10, result.stderr
    assert "exceeds declared ceiling" in result.stderr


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


@pytest.mark.parametrize("deleted, warn", [
    ([DRAFT, METADATA], False), ([DRAFT], False), ([METADATA], True),
])
def test_removed_draft_skips_abstract_but_removed_ceiling_warns(repo, deleted, warn):
    git(repo, "rm", *(str(path) for path in deleted))
    result = run(repo)
    assert result.returncode == 0
    if warn:
        assert "abstract ceiling removed" in result.stderr
    else:
        assert not result.stderr


def test_existing_figure_source_and_unregistered_asset(repo):
    root = repo / "papers/I2/figures"
    root.mkdir(parents=True)
    (root / "i2_fig1_gauss_partial_sums.png").write_bytes(b"fixture, not inspected")
    (root / "new.svg").write_text("<svg/>", encoding="utf-8")
    git(repo, "add", "papers/I2")
    result = run(repo)
    assert result.returncode == 0
    # A registered figure is measured, and this one is above the floor.
    assert "i2_fig1_gauss_partial_sums" not in result.stderr
    assert "new.svg: no registered Plotly source" in result.stderr


def test_registered_figure_below_the_text_floor_warns(monkeypatch, capsys):
    monkeypatch.syspath_prepend(str(ROOT / "scripts"))
    import paper_precommit
    from src.core import visualizations

    monkeypatch.setattr(paper_precommit, "git", lambda *args: "")
    monkeypatch.setattr(visualizations, "bundle_figure_typeset_pt", lambda fig: 6.5)
    paper_precommit.check_figures(["papers/I2/figures/i2_fig1_gauss_partial_sums.png"])
    err = capsys.readouterr().err
    assert "i2_fig1_gauss_partial_sums.png: working-tree Plotly source estimates 6.50 pt" in err
    assert "(< 8 pt)" in err


def test_deleted_figure_does_not_measure_a_removed_asset(repo):
    figure = repo / "papers/L1/figures/obsolete.svg"
    figure.parent.mkdir()
    figure.write_text("<svg/>")
    git(repo, "add", ".")
    git(repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
        "commit", "-qm", "Figure")
    git(repo, "rm", str(figure.relative_to(repo)))
    result = run(repo)
    assert (result.returncode, result.stderr) == (0, "")


def test_figure_with_unstaged_generator_reports_unmeasured(repo):
    generator = repo / "src/core/visualizations.py"
    generator.parent.mkdir(parents=True)
    generator.write_text("# indexed version")
    git(repo, "add", ".")
    git(repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
        "commit", "-qm", "Figure generator")
    generator.write_text("# different worktree version")
    figure = repo / "papers/I2/figures/i2_fig1_gauss_partial_sums.png"
    figure.parent.mkdir(parents=True)
    figure.write_bytes(b"fixture")
    git(repo, "add", str(figure.relative_to(repo)))
    result = run(repo)
    assert result.returncode == 0
    assert "unmeasured" in result.stderr and "unstaged" in result.stderr
    assert "estimates" not in result.stderr


@pytest.mark.parametrize("interpreter", ["shared", "local", "system"])
def test_shared_hook_dispatches_to_linked_worktree(repo, tmp_path, interpreter):
    import shlex

    worktree = tmp_path.with_name(tmp_path.name + "-linked")
    git(repo, "worktree", "add", "--detach", str(worktree), "HEAD")
    if interpreter != "system":
        venv = (repo if interpreter == "shared" else worktree) / ".venv"
        (venv / "bin").mkdir(parents=True)
        (venv / "bin/python").symlink_to(sys.executable)
        # An installed environment is outside the change set of this checkout.
        exclude = repo / ".git/info/exclude"
        with exclude.open("a") as f:
            f.write("\n.venv/\n")
    scripts = worktree / "scripts"
    scripts.mkdir()
    shutil.copyfile(CHECK, scripts / "paper_precommit.py")
    (scripts / "validation").symlink_to(ROOT / "scripts/validation", target_is_directory=True)
    hooks = tmp_path.with_name(tmp_path.name + "-hooks")
    hooks.mkdir()
    sync = ROOT / "scripts" / "pre-commit-sync.sh"
    hook = hooks / "pre-commit"
    hook.write_text(f"#!/bin/sh\ncd {shlex.quote(str(repo))}\nexec bash {shlex.quote(str(sync))}\n")
    hook.chmod(0o755)
    change(worktree, DRAFT, "A clean line.", "Linked---staged.")
    git(worktree, "add", str(DRAFT))
    change(worktree, DRAFT, "Linked---staged.", "Unstaged correction.")
    hook_env = {k: v for k, v in os.environ.items()
                if k != "PYTHONPATH" and not k.startswith("GIT_")}
    if interpreter == "system" and shutil.which("python3", path=os.defpath):
        hook_env["PATH"] = os.defpath
    result = subprocess.run([
        "git", "-c", f"core.hooksPath={hooks}", "-c", "user.name=Fixture",
        "-c", "user.email=fixture@example.invalid", "commit", "-qm", "Must block",
    ], cwd=worktree, env=hook_env, capture_output=True, text=True, check=False)
    assert result.returncode == 1
    assert f"{DRAFT}:5:" in result.stderr
    assert git(repo, "status", "--porcelain").stdout == b""
