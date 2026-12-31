"""Exercise the plans that real workflow paths produce and the strict browser fixture."""

import ast
import importlib.util
import sys
from pathlib import Path
from unittest.mock import MagicMock

import pytest

from scripts import verification_profiles as profiles


def _selection(paths=(), named=()):
    steps, notices = profiles.plan(paths, named)
    commands = [argv for _, argv in steps]
    checks = [value for argv in commands for index, value in enumerate(argv)
              if index and argv[index - 1] == "--check"]
    assert len(checks) == len(set(checks)), "a validation check ran twice"
    return commands, set(checks), notices


def test_routine_lean_edit_uses_only_source_observers():
    commands, checks, notices = _selection(["lean/SKEFTHawking/Basic.lean"])
    assert checks == {"lean_modules_in_build_graph"}
    assert len(commands) == 2
    assert commands[0][-1] == "tests/test_lean_integrity.py"
    assert any("elaborate proofs" in notice for notice in notices)


@pytest.mark.parametrize("path", ["lean/lakefile.toml", "lean/lean-toolchain",
                                  "lean/lean_deps.json", "lean/SKEFTHawking/ExtractDeps.lean"])
def test_deep_lean_route_builds_before_consuming_the_snapshot(path):
    commands, checks, _ = _selection([path])
    assert commands[0][-2:] == ["scripts/slotctl.py", "build"]
    assert commands[1][-2:] == ["scripts/extract_lean_deps.py", "--check"]
    assert {"lean_zero_sorry", "axiom_closure_allowlist", "chain_backing_targets_resolve"} <= checks


def test_dashboard_direct_project_imports_reach_the_browser():
    # Independent input inventory, including lazy route imports as well as top-level imports.
    tree = ast.parse((profiles.ROOT / "scripts/provenance_dashboard.py").read_text())
    local = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.module:
            modules = [node.module]
        elif isinstance(node, ast.Import):
            modules = [name.name for name in node.names]
        else:
            continue
        for module in modules:
            rel = Path(*module.split(".")).with_suffix(".py")
            for path in (rel, Path("scripts") / rel):
                if (profiles.ROOT / path).is_file():
                    local.add(path.as_posix())
    assert "src/core/provenance_writer.py" in local and "scripts/readiness_gates.py" in local
    for path in local:
        commands, _, _ = _selection([path])
        assert any("tests/e2e" in argv for argv in commands), path


def test_mixed_edit_unions_real_frontend_paper_and_notebook_checks():
    commands, checks, _ = _selection(["scripts/templates/dashboard.html", "papers/D1/paper_draft.tex",
                                      "notebooks/Phase1_Stakeholder.ipynb"])
    assert {"paper_latex_compiles", "prose_theorem_reference_coverage", "chain_backing_targets_resolve",
            "bundle_figure_integrity", "bundle_figure_adequacy", "bundle_structural_coherence", "notebook_exec",
            "viz_consistency", "notebooks"} <= checks
    assert any("tests/e2e" in argv and "tests/test_template_contract.py" in argv for argv in commands)
    assert not any("scripts/slotctl.py" in argv for argv in commands)


@pytest.mark.parametrize("paths,named", [
    (["scripts/pre-commit-sync.sh"], []), (["scripts/paper_precommit.py"], []), ([], ["papers"]),
])
def test_paper_hook_is_exercised_by_its_sources_and_papers_profile(paths, named):
    commands, _, _ = _selection(paths, named)
    tests = [argv for argv in commands if "pytest" in argv]
    assert len(tests) == 1 and "tests/test_paper_precommit.py" in tests[0]
    if not paths:
        tex_commands, tex_checks, _ = _selection(["scripts/validation/_tex.py"])
        assert any("tests/test_paper_precommit.py" in command for command in tex_commands)
        assert "bundle_abstract_length" in tex_checks
    if paths == ["scripts/pre-commit-sync.sh"]:
        assert "tests/test_ci_mode.py::TestCommitGateCheckNamesAreReal" in tests[0]


def test_ratchet_data_runs_its_live_check_and_mutation_guards():
    commands, checks, _ = _selection(["docs/required_open_ceilings.json"])
    assert "bundle_stage13_claim_consistent" in checks
    assert any("tests/test_d5_bundles_readiness.py::TestTheOpenRequiredPopulationRatchets" in argv
               and "tests/test_ratchets_have_zero_headroom.py" in argv for argv in commands)


def test_changed_slow_file_runs_even_when_default_markers_exclude_it():
    commands, _, _ = _selection(["tests/test_extract_lean_deps.py"])
    assert any(argv[-3:] == ["-m", "", "tests/test_extract_lean_deps.py"] for argv in commands)


def test_modules_inside_an_already_selected_directory_run_once():
    commands, _, _ = _selection(["tests/e2e/test_harness_smoke.py", "src/core/provenance_writer.py"])
    tests = [argv for argv in commands if "pytest" in argv]
    assert any("tests/e2e" in argv for argv in tests)
    assert all("tests/e2e/test_harness_smoke.py" not in argv for argv in tests)
    assert any("--ignore=tests/e2e" in argv for argv in tests)


def test_environment_change_forces_notebooks_and_full_discovery():
    commands, checks, _ = _selection(["uv.lock"])
    assert "notebook_exec" in checks
    assert any("notebook_exec" in argv and "--force-notebooks" in argv for argv in commands)
    assert any(argv[-5:] == ["-m", "pytest", "-m", "", "-q"] for argv in commands)
    assert not any("scripts/slotctl.py" in argv for argv in commands)


def test_uncovered_paths_survive_mixed_selection_and_rust_has_its_observer():
    commands, _, notices = _selection(["README.md", "rust/src/lib.rs", "lean/SKEFTHawking/Basic.lean"])
    assert commands
    assert any("README.md" in message for message in notices)
    assert any("--keystone" in message and "--force-reinstall" in message for message in notices)


def test_slot_and_plugin_inputs_select_existing_observers():
    commands, _, _ = _selection(["config/lean-slots.public.json", ".claude/plugins/skeft-qa/README.md"])
    assert any("tests/test_codex_lean_slot_policy.py" in argv and profiles.PLUGIN_TESTS in argv
               for argv in commands)


@pytest.mark.parametrize("profile", profiles.PROFILES)
def test_explicit_workflows_supply_runnable_test_targets(profile):
    commands, _, _ = _selection(named=[profile])
    assert commands
    if profile == "slots":
        [selected] = [cmd for cmd in commands if "pytest" in cmd]
        assert selected[selected.index("pytest") + 1:][:3] == ["-q", "-m", ""]
        assert set(selected[selected.index("") + 1:]) == set(profiles._TESTS["slots"])
    for argv in commands:
        if "pytest" in argv:
            for arg in argv:
                if arg.startswith(("tests/", ".claude/plugins/")):
                    assert (profiles.ROOT / arg.partition("::")[0]).exists(), arg


def _load_browser_fixtures():
    spec = importlib.util.spec_from_file_location(
        "issue269_browser_fixtures", profiles.ROOT / "tests/e2e/conftest.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.mark.parametrize("required", [False, True])
def test_missing_playwright_obeys_browser_requirement(monkeypatch, required):
    monkeypatch.setenv("SKEFT_REQUIRE_BROWSER", str(int(required)))
    monkeypatch.setitem(sys.modules, "playwright.sync_api", None)
    fixtures = _load_browser_fixtures()  # Collection itself must succeed without Playwright.
    with pytest.raises(pytest.fail.Exception if required else pytest.skip.Exception, match="Playwright"):
        next(fixtures._browser.__wrapped__())


@pytest.mark.parametrize("required", [False, True])
def test_missing_chromium_obeys_browser_requirement(monkeypatch, required):
    # A fake package keeps this regression runnable on a host without browser tooling.
    package = MagicMock()
    api = package.sync_api
    monkeypatch.setitem(sys.modules, "playwright", package)
    monkeypatch.setitem(sys.modules, "playwright.sync_api", api)
    api.sync_playwright.return_value.__enter__.return_value.chromium.launch.side_effect = RuntimeError("missing")
    monkeypatch.setenv("SKEFT_REQUIRE_BROWSER", str(int(required)))
    fixtures = _load_browser_fixtures()
    with pytest.raises(pytest.fail.Exception if required else pytest.skip.Exception, match="chromium"):
        next(fixtures._browser.__wrapped__())


def test_deleted_test_checks_collection_without_running_unrelated_tests():
    commands, checks, _ = _selection(["tests/test_removed_issue269.py"])
    assert "counts_fresh" in checks
    assert [argv for argv in commands if "pytest" in argv and "--collect-only" not in argv] == []
    assert any("--collect-only" in argv for argv in commands)


def test_shared_validation_dispatch_exercises_each_kind_of_observer():
    _, checks, _ = _selection(["scripts/validation/_registry.py"])
    assert {"notebook_exec", "paper_latex_compiles", "lean_zero_sorry",
            "bundle_stage13_claim_consistent"} <= checks


def test_browser_collection_without_playwright(tmp_path, monkeypatch):
    import os
    import subprocess

    package = tmp_path / "playwright"
    package.mkdir()
    (package / "__init__.py").write_text("raise ImportError('masked for the collection test')\n")
    monkeypatch.setenv("PYTHONPATH", str(tmp_path) + os.pathsep + os.environ.get("PYTHONPATH", ""))
    monkeypatch.setenv("SKEFT_REQUIRE_BROWSER", "1")
    result = subprocess.run([sys.executable, "-m", "pytest", "-p", "no:cacheprovider",
                             "-q", "--collect-only", "-m", "e2e", "tests/e2e"],
                            cwd=profiles.ROOT, capture_output=True, text=True)
    assert result.returncode == 0, result.stdout + result.stderr
    for test_module in (profiles.ROOT / "tests/e2e").glob("test_*.py"):
        assert f"tests/e2e/{test_module.name}::" in result.stdout


@pytest.mark.parametrize("paths,named", [([], ["notebooks"]), (["data/reference.csv"], [])])
def test_explicit_notebooks_and_data_changes_force_execution(paths, named):
    commands, checks, _ = _selection(paths, named)
    assert "notebook_exec" in checks
    assert any("--force-notebooks" in argv and "notebook_exec" in argv for argv in commands)


def test_lean_slot_operator_guide_routes_to_controller_observers():
    steps, _ = profiles.plan(["docs/dev-loops/LEAN_SLOT_OPERATOR_GUIDE.md"], merge=True)
    commands = [argv for _, argv in steps]
    assert any(set(profiles._ENTRY + profiles._OWNER) <= set(argv) for argv in commands)
    assert not any("tests/test_lean_slots.py" in argv for argv in commands)
    assert not any("scripts/slotctl.py" in argv and "build" in argv for argv in commands)



@pytest.mark.parametrize("merge", [False, True])
def test_heavy_wrapper_routes_to_existing_slot_observers_without_build(merge):
    steps, notices = profiles.plan(["scripts/lean_heavy.py"], merge=merge)
    commands = [argv for _, argv in steps]
    assert any(set(profiles._HEAVY + profiles._OWNER) <= set(argv) for argv in commands)
    assert not any("tests/test_lean_slots.py" in argv or "--counts" in argv for argv in commands)
    assert not any("scripts/slotctl.py" in argv and "build" in argv for argv in commands)
    assert not any("No automatic workflow" in notice for notice in notices)
    # The exception is the specific wrapper, not an unbounded scripts allowlist.
    with pytest.raises(ValueError, match="Explicit review"):
        profiles.plan(["scripts/unclassified_heavy_scratch.py"], merge=True)
    with pytest.raises(ValueError, match="Explicit review"):
        profiles.plan(["scripts/lean_slots/new_protocol.py"], merge=merge)
    steps, _ = profiles.plan(["scripts/lean_slots/controller.py", "scripts/lean_slots/dispatch.py"],
                             merge=merge)
    [pytest_cmd] = [argv for _, argv in steps if "pytest" in argv]
    targets = pytest_cmd[pytest_cmd.index("") + 1:]
    assert len(targets) == len(set(targets))
    assert "tests/test_lean_slot_handback_waves.py" not in pytest_cmd
    assert "tests/test_lean_slots.py" not in pytest_cmd
    assert "tests/test_codex_lean_slot_policy.py" in pytest_cmd
    assert any("preserves_ignored_research" in t for t in pytest_cmd)
    assert any("recovery_at_every_boundary" in t for t in pytest_cmd)
    assert profiles._CYCLE in pytest_cmd
    assert any("separate_processes_real_queue_lock" in t for t in pytest_cmd)
    assert any("rechecks_dependency_pin" in t for t in pytest_cmd)
    assert not any("tests/e2e" in cmd or "scripts/slotctl.py" in cmd for _, cmd in steps)
    fixture = "tests/test_lean_slot_admission.py"
    inputs = [fixture, "scripts/lean_slots/handback.py", "scripts/verify_scope.py"]
    reviewed, limits = profiles.plan(inputs, merge=merge)
    [cases] = [cmd for _, cmd in reviewed if "pytest" in cmd]
    assert "tests/test_verify_scope.py" in cases
    assert any("recovery_at_every_boundary" in t for t in cases)
    assert all("default Python" not in label for label, _ in reviewed)
    assert any("--counts" in cmd for _, cmd in reviewed)
    assert not any("counts_fresh" in cmd for _, cmd in reviewed)
    if not merge:
        mixed, _ = profiles.plan([fixture, "lean/SKEFTHawking/Example.lean"])
        assert any("counts_fresh" in cmd for _, cmd in mixed)
        assert not any("--counts" in cmd for _, cmd in mixed)
    assert (fixture in cases) is merge
    if not merge:
        assert set(profiles._ADMISSION + profiles._RETURN) <= set(cases)
        assert any("--qualify-slot-fixtures" in notice and fixture in notice for notice in limits)
    shared, _ = profiles.plan(["tests/lean_slot_fixtures.py"], merge=merge)
    [cases] = [cmd for _, cmd in shared if "pytest" in cmd]
    assert (set(profiles._CONTROLLER) <= set(cases)) is merge
    assert ("tests/test_lean_slot_handback_waves.py" in cases) is merge
    assert not set(profiles._HOST + profiles._PROVIDER).intersection(cases)
    for path in profiles._HOST + profiles._PROVIDER:
        steps, _ = profiles.plan([path], merge=merge)
        [cases] = [cmd for _, cmd in steps if "pytest" in cmd]
        assert cases[cases.index("") + 1:] == [path]
    for path in ("scripts/lean_slots/controller.py", "scripts/lean_slots/cli.py", "scripts/lean_slots/freshness.py"):
        steps, _ = profiles.plan([path], merge=merge)
        [cases] = [cmd for _, cmd in steps if "pytest" in cmd]
        assert "tests/test_lean_slot_admission_freshness.py" in cases
        assert any(case.endswith("::test_only_typed_lock_receipt_retries") for case in cases)
    assert profiles.slot_fixture_modules(["tests/test_lean_slots.py"]) == {"tests/test_lean_slots.py"}
    if merge:
        inputs = ["AGENTS.md", "scripts/lean_slots/handback.py"]
        mixed, _ = profiles.plan(inputs, merge=True)
        [cases] = [cmd for _, cmd in mixed if "pytest" in cmd]
        assert "tests/test_verify_scope.py" in cases
        assert "tests/test_codex_lean_slot_policy.py" in cases
        assert any("recovery_at_every_boundary" in t for t in cases)
