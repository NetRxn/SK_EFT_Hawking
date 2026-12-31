"""Publication counts must describe a complete collection of repository cases."""
import subprocess
import sys

import pytest

from scripts import update_counts as census


@pytest.fixture
def census_project(tmp_path, monkeypatch):
    tests = tmp_path / "tests"
    tests.mkdir()
    (tests / "test_grid.py").write_text(
        "import pytest\n@pytest.mark.parametrize('point', range(3))\n"
        "def test_grid(point): pass\n"
    )
    monkeypatch.setattr(census, "PROJECT_ROOT", tmp_path)
    run = subprocess.run

    # Use this pytest installation in the disposable project.
    def run_pytest(argv, **kwargs):
        assert argv[:3] == ["uv", "run", "python"]
        return run([sys.executable, *argv[3:]], **kwargs)

    monkeypatch.setattr(census.subprocess, "run", run_pytest)
    return tests


def test_scientific_census_counts_parameters_and_ignores_harness_roots(census_project, monkeypatch):
    scripts_tests = census_project.parent / "scripts" / "tests"
    scripts_tests.mkdir(parents=True)
    (scripts_tests / "test_harness.py").write_text("def test_harness(): pass\n")
    monkeypatch.setenv("PYTEST_ADDOPTS", "-k nonexistent")
    assert census.collect_pytest_cases() == {"tests/test_grid.py": 3}


@pytest.mark.parametrize("broken_module,reason", [
    ("raise RuntimeError('broken import')", "pytest collection exited"),
    ("import pytest\npytest.skip('no dependency', allow_module_level=True)",
     "pytest collection was incomplete"),
])
def test_partial_collection_cannot_supply_a_paper_count(census_project, broken_module, reason):
    (census_project / "test_broken.py").write_text(broken_module)
    with pytest.raises(RuntimeError, match=reason):
        census.collect_pytest_cases()


def test_paper_module_macros_use_the_same_collected_population(tmp_path, monkeypatch):
    # This synthetic collection has no D11 substrate. Keep real graph parity in --counts.
    monkeypatch.setattr(census, "_d11_modules_from_closure", lambda: [str(tmp_path / "Absent")])
    cases = {f"tests/{p.name}": 1 for p in census.TESTS_DIR.glob("test_*.py")}
    cases["tests/test_diff_invariance.py"] = 12
    tex = tmp_path / "counts.tex"
    census.generate_tex({"generated": "test"}, tex, deps=[], cases_by_module=cases)
    assert r"\newcommand{\diffInvarianceTests}{12}" in tex.read_text()

    del cases["tests/test_diff_invariance.py"]
    with pytest.raises(RuntimeError, match="No pytest cases collected for.*diffInvariance"):
        census.generate_tex({"generated": "test"}, tex, deps=[], cases_by_module=cases)
