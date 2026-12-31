"""Regression tests for read-only generated artifact parity."""

import json
from pathlib import Path
import subprocess
import sys

import pytest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import verify_generated as check  # noqa: E402
from lean_slots import state  # noqa: E402


@pytest.fixture
def artifacts(tmp_path, monkeypatch):
    monkeypatch.setattr(state, "heavy_lock_path", lambda: tmp_path / "heavy.lock")
    extract = check.extract_lean_deps
    counts = check.update_counts
    lean = tmp_path / "lean"
    source = lean / "SKEFTHawking"
    source.mkdir(parents=True)
    (lean / "SKEFTHawking.lean").write_text("import SKEFTHawking.Example\n")
    (source / "Example.lean").write_text("theorem example : True := trivial\n")
    (source / "ExtractDeps.lean").touch()
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        (lean / name).write_text("candidate configuration")
    compiled = lean / ".lake/build/lib/lean/SKEFTHawking/ExtractDeps.olean"
    compiled.parent.mkdir(parents=True)
    compiled.touch()

    snapshot = lean / "lean_deps.json"
    fingerprint = lean / "lean_deps.json.hash"
    monkeypatch.setattr(extract, "LEAN_DIR", source)
    monkeypatch.setattr(extract, "LEAN_ROOT", lean)
    monkeypatch.setattr(extract, "JSON_PATH", snapshot)
    monkeypatch.setattr(extract, "HASH_PATH", fingerprint)

    rows = [{"name": "example", "module": "SKEFTHawking.Example", "kind": "theorem",
             "type": "True", "name_deps_project": []}]
    snapshot.write_text(extract.serialize_deps(rows))
    fingerprint.write_text(extract.compute_lean_hash())

    atlas_path = tmp_path / "atlas_view.json"
    heatmap_path = tmp_path / "ATLAS_HEATMAP.md"
    monkeypatch.setattr(check.atlas_view, "ATLAS_VIEW_PATH", atlas_path)
    monkeypatch.setattr(check.atlas_heatmap, "HEATMAP_PATH", heatmap_path)
    atlas = check.atlas_view.build_atlas(rows)
    atlas_path.write_text(json.dumps(atlas, indent=2))
    heatmap_path.write_text(check.atlas_heatmap.render(atlas))

    counts_json = tmp_path / "counts.json"
    counts_tex = tmp_path / "counts.tex"
    census = {
        "generated": "2026-12-12T14:51:20.711356",
        "lean_deps_source": "lean/lean_deps.json",
        "lean": {"theorems_total": 1},
        "python": {"pytest_cases": 2},
        "aristotle": {"aristotle_proved": 0},
    }
    counts_json.write_text(json.dumps(census, indent=2, ensure_ascii=False) + "\n")
    counts_tex.write_text(census["generated"] + "\n")
    monkeypatch.setattr(counts, "PROJECT_ROOT", tmp_path)
    monkeypatch.setattr(counts, "LEAN_DEPS", snapshot)
    monkeypatch.setattr(counts, "OUTPUT_JSON", counts_json)
    monkeypatch.setattr(counts, "OUTPUT_TEX", counts_tex)
    monkeypatch.setattr(counts, "collect_pytest_cases", lambda: {"tests/test_example.py": 2})
    monkeypatch.setattr(counts, "count_lean", lambda path, preloaded: {"theorems_total": len(preloaded)})
    monkeypatch.setattr(counts, "count_python", lambda cases: {"pytest_cases": sum(cases.values())})
    monkeypatch.setattr(counts, "count_aristotle", lambda: {"aristotle_proved": 0})

    def render(counts, output, *, deps, cases_by_module):
        assert output != counts_tex
        assert deps == rows
        assert cases_by_module == {"tests/test_example.py": 2}
        output.write_text(counts["generated"] + "\n")

    monkeypatch.setattr(counts, "generate_tex", render)

    def run(command, *, cwd, **kwargs):
        assert cwd == lean
        assert command[:2] == ["lake", "env"]
        scratch = Path(command[-2])
        assert scratch != lean
        assert (scratch / command[-1]).is_file()
        assert (scratch / "lake-manifest.json").is_file()
        return subprocess.CompletedProcess(command, 0, "warning\n" + json.dumps(rows, separators=(",", ":")), "")

    monkeypatch.setattr(check, "run_heavy", run)
    monkeypatch.setattr(check, "_mapping_row_drift", lambda: [])
    return rows


def test_all_sections_pass_without_rewriting_artifacts(tmp_path, artifacts):
    files = {path: path.read_bytes() for path in tmp_path.rglob("*") if path.is_file()}
    assert check.main(["--counts", "--atlas", "--graph"]) == 0
    assert files == {path: path.read_bytes() for path in tmp_path.rglob("*") if path.is_file()}


@pytest.mark.parametrize(("flag", "artifact"), [
    ("--counts", "counts.json"),
    ("--counts", "counts.tex"),
    ("--atlas", "atlas_view.json"),
    ("--atlas", "ATLAS_HEATMAP.md"),
    ("--graph", "lean/lean_deps.json"),
])
def test_drift_fails_at_the_production_comparison(tmp_path, artifacts, capsys, flag, artifact):
    path = tmp_path / artifact
    if flag == "--graph":
        changed = [{**artifacts[0], "name_deps_project": ["forged_edge"]}]
        mutated = check.extract_lean_deps.serialize_deps(changed).encode("utf-8")
    else:
        mutated = b""

        if artifact == "counts.json":
            census = json.loads(path.read_bytes())
            census["python"]["pytest_cases"] += 1
            mutated = (json.dumps(census, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    path.write_bytes(mutated)
    assert check.main([flag]) == 1
    assert path.name in capsys.readouterr().err
    assert path.read_bytes() == mutated


def test_graph_drift_names_declarations_and_fields_but_not_contents(artifacts, monkeypatch, capsys):
    stored = [{**artifacts[0], "name": name, "type": "secret"} for name in ("gone", "kept", *"abcdefghijk")]
    fresh = [{**row, "type": "True", "name_deps_project": ["hidden"]} for row in stored[1:]]
    check.extract_lean_deps.JSON_PATH.write_text(check.extract_lean_deps.serialize_deps(stored))
    monkeypatch.setattr(check, "run_heavy", lambda *args, **kwargs: subprocess.CompletedProcess(
        args, 0, json.dumps(fresh, separators=(",", ":")), ""))
    assert check.main(["--graph"]) == 1
    message = capsys.readouterr().err
    assert "13 declarations differ" in message and "and 3 more" in message
    assert "a (name_deps_project, type)" in message
    assert "secret" not in message and "hidden" not in message


def test_graph_drift_reports_added_and_removed_declarations(artifacts):
    row = artifacts[0]
    renamed = {**row, "name": "renamed"}
    assert check._row_differences([row], [renamed]) == (
        "2 declarations differ: example (no longer extracted); renamed (not stored)")
    assert "example (extra)" in check._row_differences([row], [{**row, "extra": None}])
    assert len(check._row_differences([row], [{**row, "name": "n" * 5000}])) < 500
    assert "order or repetition" in check._row_differences([row, renamed], [renamed, row])


@pytest.mark.parametrize("state", ["stale", "missing", "empty"])
def test_unusable_snapshot_fails_before_collection(tmp_path, monkeypatch, artifacts, state):
    if state == "stale":
        (tmp_path / "lean/SKEFTHawking.lean").write_text("-- changed source\n")
    elif state == "missing":
        check.extract_lean_deps.HASH_PATH.unlink()
    else:
        check.extract_lean_deps.JSON_PATH.write_text("[]\n")

    def unexpected():
        pytest.fail("collection started with an unusable graph input")

    monkeypatch.setattr(check.update_counts, "collect_pytest_cases", unexpected)
    assert check.main(["--counts"]) == 1


def test_collection_failure_propagates(monkeypatch, artifacts, capsys):
    def incomplete():
        raise RuntimeError("pytest collection was incomplete")

    monkeypatch.setattr(check.update_counts, "collect_pytest_cases", incomplete)
    assert check.main(["--counts"]) == 1
    assert "pytest collection was incomplete" in capsys.readouterr().err


def test_staleness_after_collection_fails_before_generation(monkeypatch, artifacts, capsys):
    def collect():
        check.extract_lean_deps.HASH_PATH.write_text("unexpected-new-hash")
        return {"tests/test_example.py": 2}

    def unexpected(*args, **kwargs):
        pytest.fail("counts generation started with an unusable graph input")

    monkeypatch.setattr(check.update_counts, "collect_pytest_cases", collect)
    monkeypatch.setattr(check.update_counts, "count_lean", unexpected)
    assert check.main(["--counts"]) == 1
    assert "stale or missing" in capsys.readouterr().err


def test_graph_fails_if_extraction_fails(monkeypatch, artifacts, capsys):
    monkeypatch.setattr(check, "run_heavy", lambda *args, **kwargs: subprocess.CompletedProcess(
        args, 1, "unavailable candidate build", ""))
    assert check.main(["--graph"]) == 1
    assert "unavailable candidate build" in capsys.readouterr().err


def test_counts_preserves_mapping_row_guard(monkeypatch, artifacts, capsys):
    from validation._registry import Detail
    monkeypatch.setattr(check, "_mapping_row_drift", lambda: [Detail("row", False, "drift")])
    assert check.main(["--counts"]) == 1
    assert "row: drift" in capsys.readouterr().err


def test_graph_busy_neither_launches_nor_touches_snapshot(tmp_path, artifacts, monkeypatch, capsys):
    before = {p: p.read_bytes() for p in tmp_path.rglob("*") if p.is_file()}
    def unexpected(*args, **kwargs):
        pytest.fail("busy graph parity touched scratch or launched extraction")
    monkeypatch.setattr(check, "mkdtemp", unexpected)
    monkeypatch.setattr(check, "run_heavy", unexpected)
    with state.heavy_lock():
        assert check.main(["--graph"]) == 1
        assert "machine-local heavy" in capsys.readouterr().err
    assert before == {p: p.read_bytes() for p in tmp_path.rglob("*") if p.is_file()}


@pytest.mark.parametrize("mode", ["ok", "ordinary_failure", "timeout"])
def test_graph_actual_foreground_admission(tmp_path, artifacts, monkeypatch, capsys, mode):
    import os
    import shlex
    root = check.extract_lean_deps.LEAN_ROOT
    original = check.extract_lean_deps.JSON_PATH.read_bytes()
    fingerprint = check.extract_lean_deps.HASH_PATH.read_bytes()
    marker = tmp_path / "ran"
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    fake = bin_dir / "lake"
    # Signal entry before starting another interpreter. Use one direct child
    # so the timeout exercises the real runner without a surviving descendant.
    command = {
        "timeout": "exec sleep 10",
        "ordinary_failure": "exit 7",
        "ok": "printf '%s\\n' " + shlex.quote(json.dumps(artifacts, separators=(",", ":"))),
    }[mode]
    fake.write_text(f"#!/bin/sh\n: > {shlex.quote(str(marker))} || exit 1\n{command}\n")
    fake.chmod(0o755)
    monkeypatch.setenv("PATH", str(bin_dir) + os.pathsep + os.environ["PATH"])
    scratch = tmp_path / "fresh-scratch"
    def make_scratch(**kwargs):
        scratch.mkdir()
        return str(scratch)
    monkeypatch.setattr(check, "mkdtemp", make_scratch)
    if mode == "timeout":
        def quick(command, **kwargs):
            kwargs["timeout"] = .25
            return state.run_heavy(command, **kwargs)
        monkeypatch.setattr(check, "run_heavy", quick)
    else:
        monkeypatch.setattr(check, "run_heavy", state.run_heavy)
    assert check.main(["--graph"]) == (0 if mode == "ok" else 1)
    assert marker.exists()
    assert check.extract_lean_deps.JSON_PATH.read_bytes() == original
    assert check.extract_lean_deps.HASH_PATH.read_bytes() == fingerprint
    assert root.is_dir()
    lock = state.heavy_lock_path()
    if mode == "timeout":
        assert lock.is_dir() and scratch.is_dir()
        assert "timed out" in capsys.readouterr().err
        # The fake is a direct child killed and waited on by the real runner.
        (lock / "owner.json").unlink()
        lock.rmdir()
    else:
        assert not lock.exists() and not scratch.exists()
