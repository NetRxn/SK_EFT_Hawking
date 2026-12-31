"""Exercise the policy CLI against the real source in disposable one-plugin installs."""
import shutil
import subprocess
import sys
from datetime import date

import pytest

from scripts import egress_policy as policy


@pytest.fixture
def guard(tmp_path, monkeypatch):
    source = policy._guard_path()
    root = tmp_path.resolve()
    path = root / ".claude/plugins/example/scripts" / source.name
    path.parent.mkdir(parents=True)
    for file in (source, source.with_name("research_egress_denylist.sample.txt")):
        shutil.copy(file, path.parent)
    path.with_name("research_egress_denylist.txt").write_text("test-only-token\n")
    monkeypatch.setattr(policy, "REPO", root)
    return path


def test_check_stdin_and_errors_are_silent(guard):
    cli = policy.REPO / "scripts/egress_policy.py"
    cli.parent.mkdir()
    shutil.copy(policy.__file__, cli)

    def run(kind, text, expected):
        result = subprocess.run([sys.executable, "-I", "-B", str(cli), "check", kind],
                                text=True, input=text, capture_output=True, timeout=5)
        assert result.returncode == expected
        assert result.stdout == result.stderr == ""

    run("search", "public question", 0)
    run("search", "question\n/Users/example/file", 1)
    run("fetch", "https://arxiv.org/abs/example\nsummarize", 0)
    run("fetch", "https://arxiv.org/\nfirst line\ntest-only-token", 1)
    run("fetch", "https://unknown.example.org", 1)
    guard.with_name("research_egress_denylist.txt").write_text("/[bad/\n")
    run("search", "test-only-token", 2)


def test_fail_closed_on_ambiguous_or_missing_plugin(guard):
    other = guard.parents[2] / "another"
    shutil.copytree(guard.parents[1], other)
    assert policy.check("search", "example") == 2
    assert policy.main(["add", "papers.example.org", "--for", "primary source"]) != 0
    guard.unlink()
    (other / "scripts" / guard.name).unlink()
    assert policy.check("search", "example") == 2


def test_malformed_check_input_is_rejected_without_echo(guard, capsys):
    assert policy.check("search", "bad\udcff") == 1
    assert policy.check("search", "\n \t") == 1
    with pytest.raises(SystemExit) as stopped:
        policy.main(["check", "fetch", "test-only-token"])
    assert stopped.value.code == 2
    assert "test-only-token" not in capsys.readouterr().err


@pytest.mark.parametrize("host", ["github.com", "raw.githubusercontent.com"])
def test_url_proposal_grants_one_repository_on_one_host(guard, host):
    old = guard.read_bytes()
    for repo in ("actions/checkout", "github/docs"):
        _, summary = policy.propose(f"https://{host}/{repo}", "prior work", "2026-08-01")
        assert repo in summary
    url = f"https://{host}/Test-Org/Result_1/main/file.lean"
    args = ["add", url, "--for", "prior work"]
    candidate, message = policy.propose(url, "prior work", date.today().isoformat())
    assert f"{host}/Test-Org/Result_1" in message
    assert policy.main([*args, "--dry-run"]) == 0
    assert guard.read_bytes() == old
    assert policy.main(args) == 0
    assert guard.read_bytes() == candidate
    assert policy.check("fetch", url) == 0
    assert policy.check("fetch", url.replace("Result_1", "Result_12")) == 1
    assert policy.check("fetch", url.replace(host, "other." + host)) == 1
    assert policy.main(["add", host, "--path", "/test-org/result_1", "--for", "audit"]) == 0
    assert guard.read_bytes() == candidate


def test_host_grant_preserves_uncommitted_changes_and_mode(guard):
    guard.write_bytes(guard.read_bytes() + b"\n# existing edits\n")
    guard.chmod(0o750)
    assert policy.main(["add", "https://journal.example.edu/articles/1", "--for", "journal",
                        "--date", "2026-08-01"]) == 0
    edited = guard.read_bytes()
    assert b"journal (added 2026-08-01)" in edited and edited.endswith(b"# existing edits\n")
    assert guard.stat().st_mode & 0o777 == 0o750
    assert policy.main(["add", "sub.journal.example.edu", "--for", "journal"]) == 0
    assert guard.read_bytes() == edited


def test_bad_targets_and_rationales_are_never_written(guard):
    original = guard.read_bytes()
    for value in ("https://github.com/orgs/leanprover/repositories",
                  "github.com", "githubusercontent.com", "docker.com", "hub.docker.com",
                  "raw.githubusercontent.com", "gitlab.com", "sub.github.com", "github.com.evil.org",
                  "http://archive.edu", "https://user@archive.edu", "https://archive.edu/x?token",
                  "https://archive.edu/#x", "https://archive.edu:443", "https://github.com/owner",
                  "https://github.com/a/b/../c", "https://github.com/a/b%2fc", "archive.edu\n",
                  "127.0.0.1", "co.uk", "-a.edu", "a-.edu", "☃.com", "test-only-token.edu"):
        with pytest.raises(ValueError):
            policy.propose(value, "prior work", "2026-08-01")
    for prefix in ("/Orgs/leanprover", "/users/name", "", "/", "/a", "/a/b/c", "/../repo", "/a--b/c", "/a/b\n", "/a/b#c", "/a/test-only-token"):
        with pytest.raises(ValueError):
            policy.propose("github.com", "prior work", "2026-08-01", prefix)
    for reason in (" ", "private notes", "test-only-token", "two\nlines", "/Users/example/x", "~/src"):
        with pytest.raises(ValueError):
            policy.propose("journal.example.edu", reason, "2026-08-01")
    assert policy.main(["add", "journal.example.edu", "--for", "journal", "--date", "2026-02-30"]) != 0
    assert guard.read_bytes() == original


def test_refuse_lost_update_and_failed_probe(guard):
    old = guard.read_bytes()
    changed = old + b"\n# local edit\ndef evaluate(ev): return ev['tool_name'] == 'WebFetch' or None\n"
    guard.write_bytes(changed)
    with pytest.raises(ValueError):
        policy._replace(guard, old, b"replacement")
    assert policy.main(["add", "papers.example.edu", "--for", "journal"]) != 0
    assert guard.read_bytes() == changed
