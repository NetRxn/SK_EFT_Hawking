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
    paths, _, _ = verify_scope._changes(None)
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

def test_full_backstop_verifies_snapshot_before_readers_and_executes_notebooks():
    commands = [argv for _, argv in verify_scope._full_plan()]
    build = next(i for i, argv in enumerate(commands) if "scripts/slotctl.py" in argv)
    snapshot = next(i for i, argv in enumerate(commands) if "scripts/extract_lean_deps.py" in argv and "--check" in argv)
    readers = next(i for i, argv in enumerate(commands) if "scripts/validate.py" in argv)
    assert build < snapshot < readers
    assert any("notebook_exec" in argv and "--force-notebooks" in argv for argv in commands)


def merge_commands(*paths):
    steps, notices = verify_scope._plan(paths, merge=True)
    assert not notices
    commands = [argv for _, argv in steps]
    for argv in commands:
        if "pytest" in argv:
            assert any(arg.startswith(("tests/", "scripts/tests/")) for arg in argv)
    return [arg for argv in commands for arg in argv]


def test_extractor_pr_275_requires_output_parity_and_cache_tests():
    args = merge_commands("docs/counts.json", "docs/counts.tex",
                          "lean/SKEFTHawking/ExtractDeps.lean", "lean/lean_deps.json.hash",
                          "tests/test_extract_lean_deps.py")
    assert {"formula_grounding", "native_decide_regression", "placeholder_not_cited"} <= set(args)
    assert args.index("scripts/slotctl.py") < args.index("scripts/extract_lean_deps.py") < args.index("--graph")
    assert {"--atlas", "--counts", "tests/test_extract_lean_deps.py", "axiom_closure_allowlist",
            "tests/test_extraction_scope_hash.py::TestExtractionScopeHash"} <= set(args)
    assert not any(a.startswith("tests/e2e") or a in {"notebook_exec", "paper_latex_compiles"} for a in args)


def test_generated_metadata_uses_derivation_without_browser_or_paper_compile():
    args = merge_commands("docs/counts.tex", "docs/counts.json", "docs/ATLAS_HEATMAP.md")
    assert {"--counts", "--atlas"} <= set(args)
    assert not any(a.startswith("tests/e2e") or a in {"paper_latex_compiles", "counts_fresh"} for a in args)


@pytest.mark.parametrize("path", ["lean/lean_deps.json", "lean/atlas_view.json"])
def test_graph_delta_adds_targeted_consumers(path):
    args = merge_commands(path)
    assert {"--atlas", "atlas_integrity", "tests/test_web_export_atlas.py",
            "tests/test_graph_dashboard.py", "tests/test_graph_integrity.py"} <= set(args)
    assert ("--graph" in args) == (path == "lean/lean_deps.json")
    assert not any(a.startswith("tests/e2e") for a in args)


@pytest.mark.parametrize("name", ["README.md", "source-manifest.json"])
def test_mertens_provenance_checks_source_bytes(name):
    args = merge_commands(f"docs/references/mertens-cancellation/{name}")
    assert "tests/test_lean_integrity.py" in args
    assert not any(arg.startswith("tests/e2e") for arg in args)


def test_lean_merge_measures_trust_without_browser_or_paper():
    args = merge_commands("lean/SKEFTHawking/Proof.lean", "lean/lean_deps.json",
                          "lean/atlas_view.json", "docs/counts.tex", "docs/counts.json")
    assert {"--graph", "--counts", "--atlas", "native_decide_regression",
            "nogo_substrate_integrity", "--no-memo"} <= set(args)
    assert any(a.endswith("test_population_equals_ceiling[native_decide_regression]") for a in args)
    assert not any(a.startswith("tests/e2e") or a in {"notebook_exec", "paper_latex_compiles"}
                   for a in args)


@pytest.mark.parametrize("producer", ["scripts/atlas_view.py", "lean/SKEFTHawking/ExtractDeps.lean"])
def test_graph_producer_changes_exercise_interactive_views(producer):
    args = merge_commands(producer, "lean/lean_deps.json")
    assert {"tests/e2e/test_graph_tab.py", "tests/e2e/test_lean_tab.py"} <= set(args)


_BASE = """SCIENTIFIC = 42
KERNEL_NOGO_REGISTRY: dict[str, dict] = {'first': {'fork_id': 'first'}}
NATIVE_DECIDE_DECL_CLOSURE_CEILING = 5
"""
_ADDED = _BASE.replace("}}", "}, 'next': {'fork_id': 'next'}}")


def _constants_branch(repo):
    path = repo / "src/core/constants.py"
    path.parent.mkdir(parents=True)
    path.write_text(_BASE)
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "baseline")
    git(repo, "switch", "-qc", "proof")
    return path


_WITNESS_ROW = "{'status': 'anchored', 'witness': 'x', 'claims': 'c', 'proves': 'p'}"
_WITNESS_BASE = _BASE + ("EXISTENTIAL_WITNESS_REGISTRY: dict[str, dict[str, str]] = "
                         "{'first': " + _WITNESS_ROW + ", 'last': " + _WITNESS_ROW + "}\n")
_WITNESS_ADDED = _WITNESS_BASE.replace("EXISTENTIAL_WITNESS_REGISTRY: dict[str, dict[str, str]] = {'first':",
    "EXISTENTIAL_WITNESS_REGISTRY: dict[str, dict[str, str]] = {'new': " + _WITNESS_ROW + ", 'first':")


def _witness_branch(repo):
    path = repo / "src/core/constants.py"
    path.parent.mkdir(parents=True)
    path.write_text(_WITNESS_BASE)
    git(repo, "add", str(path.relative_to(repo)))
    git(repo, "commit", "-qm", "witness baseline")
    git(repo, "switch", "-qc", "witness")
    return path


def test_literal_witness_addition_has_precise_measured_route(repo, capsys):
    path = _witness_branch(repo)
    path.write_text(_WITNESS_ADDED)
    git(repo, "commit", "-qam", "anchored witness")
    assert verify_scope._proof_constants_only(["src/core/constants.py"], "main", "HEAD") == "existential"
    assert verify_scope.main(["--merge-gate", "--since", "main", "--plan"]) == 0
    out = capsys.readouterr().out
    for needed in ("existential_witness_disclosure", "--require-measured", "--no-memo",
                   "TestExistentialWitnessDisclosure", "test_d5_mutation_obligation.py",
                   "test_ratchets_have_zero_headroom.py", "--counts", "--atlas", "atlas_integrity",
                   "native_decide_regression", "formula_grounding", "placeholder_not_cited",
                   "chain_backing_targets_resolve", "tracked_hypothesis_ledger",
                   "tracked_hypotheses_fresh", "architecture_inventory_fresh", "module_census_fresh"):
        assert needed in out
    for unwanted in ("tests/e2e", "notebook_exec", "paper_latex_compiles", "scripts/slotctl.py build"):
        assert unwanted not in out


@pytest.mark.parametrize("new", [
    _WITNESS_ADDED.replace("'first': " + _WITNESS_ROW, "'first': " + _WITNESS_ROW.replace("'x'", "'y'")),
    _WITNESS_ADDED.replace("'first': " + _WITNESS_ROW + ", ", ""),
    _WITNESS_ADDED.replace("'new':", "'first':"),
    _WITNESS_ADDED.replace("'new':", "dynamic_key:"),
    _WITNESS_ADDED.replace("'new': " + _WITNESS_ROW, "'new': make_row()"),
    _WITNESS_ADDED.replace("'new': " + _WITNESS_ROW, "'new': " + _WITNESS_ROW.replace("'witness':", "'status': 'anchored', 'witness':")),
    _WITNESS_ADDED.replace("'new': " + _WITNESS_ROW, "'new': " + _WITNESS_ROW.replace("'anchored'", "'escape'")),
    _WITNESS_ADDED.replace("'first': " + _WITNESS_ROW + ", 'last': " + _WITNESS_ROW,
                           "'last': " + _WITNESS_ROW + ", 'first': " + _WITNESS_ROW),
    _WITNESS_ADDED + "EXISTENTIAL_WITNESS_REGISTRY = {}\n",
    _WITNESS_ADDED + "EXISTENTIAL_WITNESS_REGISTRY.update({})\n",
    _WITNESS_ADDED.replace("SCIENTIFIC = 42", "SCIENTIFIC = 43"),
    _WITNESS_ADDED.replace("= 5", "= 4"),
])
def test_ambiguous_or_mixed_witness_edits_keep_broad_route(repo, capsys, new):
    path = _witness_branch(repo)
    path.write_text(new)
    git(repo, "commit", "-qam", "ambiguous witness change")
    assert verify_scope._proof_constants_only(["src/core/constants.py"], "main", "HEAD") is None
    assert verify_scope.main(["--merge-gate", "--since", "main", "--plan"]) == 0
    out = capsys.readouterr().out
    assert all(value in out for value in ("tests/e2e", "notebook_exec", "paper_latex_compiles"))


def test_witness_staged_append_undone_in_worktree_is_not_narrow(repo):
    path = _witness_branch(repo)
    path.write_text(_WITNESS_ADDED)
    git(repo, "add", str(path.relative_to(repo)))
    path.write_text(_WITNESS_BASE)
    assert verify_scope._proof_constants_only(["src/core/constants.py"], "main") is None


def test_witness_staged_executable_change_hidden_by_worktree_is_not_narrow(repo):
    path = _witness_branch(repo)
    path.write_text(_WITNESS_ADDED.replace("SCIENTIFIC = 42", "SCIENTIFIC = 43"))
    git(repo, "add", str(path.relative_to(repo)))
    path.write_text(_WITNESS_ADDED)
    assert verify_scope._proof_constants_only(["src/core/constants.py"], "main") is None


def test_new_production_witness_consumer_forces_broad_route(repo):
    path = _witness_branch(repo)
    git(repo, "switch", "-q", "main")
    consumer = path.parent / "new_consumer.py"
    consumer.write_text("from src.core.constants import EXISTENTIAL_WITNESS_REGISTRY\n")
    git(repo, "add", str(consumer.relative_to(repo)))
    git(repo, "commit", "-qm", "new consumer")
    git(repo, "switch", "-qc", "consumer-witness")
    path.write_text(_WITNESS_ADDED)
    git(repo, "commit", "-qam", "add witness")
    assert verify_scope._proof_constants_only(["src/core/constants.py"], "main", "HEAD") is None


def test_staged_new_production_witness_consumer_forces_broad_route(repo):
    path = _witness_branch(repo)
    path.write_text(_WITNESS_ADDED)
    consumer = path.parent / "new_consumer.py"
    consumer.write_text("from src.core.constants import EXISTENTIAL_WITNESS_REGISTRY\n")
    git(repo, "add", ".")
    assert verify_scope._proof_constants_only(["src/core/constants.py"], "main") is None


def test_witness_addition_retains_independent_formula_workflows(repo, capsys):
    path = _witness_branch(repo)
    path.write_text(_WITNESS_ADDED)
    (path.parent / "formulas.py").write_text('"""Formula"""\n')
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "metadata plus formula")
    assert verify_scope.main(["--merge-gate", "--since", "main", "--plan"]) == 0
    out = capsys.readouterr().out
    assert all(value in out for value in ("tests/e2e", "notebook_exec", "paper_latex_compiles"))
    assert sum("--check existential_witness_disclosure" in line for line in out.splitlines()) == 1


@pytest.mark.parametrize("new", [_ADDED, _BASE.replace("= 5", "= 4"), _ADDED.replace("= 5", "= 4")])
def test_proof_metadata_keeps_real_consumers(repo, capsys, new):
    path = _constants_branch(repo)
    path.write_text(new)
    git(repo, "commit", "-qam", "proof metadata")
    for flags in ([], ["--merge-gate"]):
        assert verify_scope.main([*flags, "--plan"]) == 0
        out = capsys.readouterr().out
        assert out.index("scripts/verify_generated.py") < out.index("-m pytest")
        assert "--counts" in out and "counts_fresh" not in out
        for target in ("--atlas", "nogo_substrate_integrity", "scripts/gen_kernel_nogos_module.py --check",
                       "tests/test_graph_dashboard.py", "tests/test_graph_integrity.py"):
            assert (target in out) == ("'next'" in new)
        for target in ("test_population_equals_ceiling[native_decide_regression]",
                       "architecture_inventory_fresh"):
            assert target in out
        for target in ("tests/e2e", "paper_latex_compiles", "notebook_exec", "default Python"):
            assert target not in out
    (repo / "scripts/templates").mkdir(parents=True)
    (repo / "scripts/templates/dashboard.html").write_text("changed")
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "mixed")
    assert verify_scope.main(["--merge-gate", "--plan"]) == 0
    out = capsys.readouterr().out
    assert "tests/e2e " in out and "native_decide_regression" in out


@pytest.mark.parametrize("new", [
    _ADDED.replace("42", "43"), _ADDED.replace("= 5", "= 6"),
    _ADDED.replace("'next'", "'first'"), _ADDED.replace("'next'", "compute()"),
    _ADDED.replace("'first'", "'renamed'"), _ADDED.replace("'first': {'fork_id': 'first'}, ", ""),
    _ADDED + "SCIENTIFIC = other()\n", _ADDED + "KERNEL_NOGO_REGISTRY = {}\n",
    _ADDED + "broken(\n", _ADDED.replace("= 5", "= True"),
])
def test_uncertain_or_shared_constants_keep_broad_coverage(repo, capsys, new):
    path = _constants_branch(repo)
    path.write_text(new)
    git(repo, "commit", "-qam", "mixed")
    assert verify_scope.main(["--merge-gate", "--plan"]) == 0
    out = capsys.readouterr().out
    assert all(t in out for t in ("tests/e2e ", "notebook_exec", "paper_latex_compiles"))


_HYP = _BASE + "HYPOTHESIS_REGISTRY: dict[str, dict] = {'h': {'status': 'proposed'}}\n"


@pytest.mark.parametrize("new, narrow", [
    (_HYP.replace("proposed", "discharged"), True),
    (_HYP.replace("proposed", "discharged").replace("42", "43"), False),
    (_HYP.replace("'h'", "'renamed'"), False),
    (_HYP.replace("}}\n", "}, 'new': {'status': 'proposed'}}\n"), False),
    (_HYP.replace("'proposed'", "status()"), False),
    (_HYP + "HYPOTHESIS_REGISTRY = {}\n", False),
    (_HYP + "HYPOTHESIS_REGISTRY = {'h': {'status': 'discharged'}}\n", False),
    (_HYP.replace("'fork_id': 'first'}}", "'fork_id': 'first'}, 'next': {'fork_id': 'next'}}")
     .replace("proposed", "discharged"), True),
])
def test_hypothesis_status_edit_stays_on_the_proof_route(repo, capsys, new, narrow):
    path = _constants_branch(repo)
    git(repo, "switch", "-q", "main")
    path.write_text(_HYP)
    git(repo, "commit", "-qam", "hypotheses")
    git(repo, "switch", "-qC", "proof")
    path.write_text(new)
    git(repo, "commit", "-qam", "edit")
    assert verify_scope.main(["--merge-gate", "--plan"]) == 0
    out = capsys.readouterr().out
    for target in ("tests/e2e", "paper_latex_compiles", "notebook_exec"):
        assert (target in out) != narrow
    for check in ("tracked_hypotheses_fresh", "tracked_hypothesis_ledger", "chain_backing_targets_resolve"):
        assert check in out
    if narrow:
        for target in ("--atlas", "tests/test_substrate_integrity_gates.py", "tests/test_d5_lean_substrate.py",
                       "tests/test_graph_integrity.py", "nogo_substrate_integrity",
                       "scripts/gen_kernel_nogos_module.py --check"):
            assert target in out


def test_reordered_hypotheses_keep_broad_coverage(repo):
    path = _constants_branch(repo)
    first, second = "'h': {'status': 'proposed'}", "'k': {'status': 'proposed'}"
    path.write_text(_BASE + f"HYPOTHESIS_REGISTRY = {{{first}, {second}}}\n")
    git(repo, "commit", "-qam", "two")
    git(repo, "tag", "two")
    path.write_text(_BASE + f"HYPOTHESIS_REGISTRY = {{{second}, {first}}}\n")
    path.write_text(path.read_text().replace("proposed", "discharged", 1))
    git(repo, "commit", "-qam", "reordered")
    assert verify_scope._proof_constants_only(["src/core/constants.py"], "two", "HEAD") is None


def test_rendered_hypotheses_document_selects_its_checks():
    args = merge_commands("docs/PERMANENT_TRACKED_HYPOTHESES.md")
    assert {"tracked_hypotheses_fresh", "tracked_hypothesis_ledger"} <= set(args)
    assert not any(a.startswith("tests/e2e") or a in {"notebook_exec", "paper_latex_compiles"}
                   for a in args)


def test_live_registry_edit_is_recognized(repo):
    """The narrow route must read the production file, not only the fixture's shape."""
    live = (Path(__file__).resolve().parents[1] / "src/core/constants.py").read_text()
    path = _constants_branch(repo)
    git(repo, "switch", "-q", "main")
    path.write_text(live)
    git(repo, "commit", "-qam", "live")
    git(repo, "tag", "live")
    start = live.index("\nHYPOTHESIS_REGISTRY")
    cut = live.index("'status': '", start) + len("'status': '")
    for source, route in ((live[:cut] + "edited " + live[cut:], "hypotheses"),
                          (live + "\nSCIENTIFIC = 1\n", None)):
        path.write_text(source)
        git(repo, "commit", "-qam", "edit")
        assert verify_scope._proof_constants_only(["src/core/constants.py"], "live", "HEAD") == route


def test_proof_metadata_does_not_hide_staged_scientific_change(repo, capsys):
    path = _constants_branch(repo)
    path.write_text(_ADDED.replace("42", "43"))
    git(repo, "add", ".")
    path.write_text(_ADDED)
    assert verify_scope.main(["--plan"]) == 0
    assert "tests/e2e " in capsys.readouterr().out


def test_stale_local_proof_metadata_stops_before_graph_readers(repo, monkeypatch):
    path = _constants_branch(repo)
    path.write_text(_ADDED)
    called = []
    run = subprocess.run

    def reject_parity(command, **kwargs):
        if command[0] == "git":
            return run(command, **kwargs)
        called.append(command)
        return subprocess.CompletedProcess(command, 1)

    monkeypatch.setattr(subprocess, "run", reject_parity)
    assert verify_scope.main([]) == 1
    assert len(called) == 1 and "scripts/verify_generated.py" in called[0]


@pytest.mark.parametrize("source", ["src/core/constants.py", "scripts/validate_helpers.py"])
def test_atlas_registry_and_autogen_edits_recheck_derived_outputs(source):
    args = merge_commands(source)
    assert {"--atlas", "atlas_integrity", "tests/test_d5_graph_atlas.py", "native_decide_regression",
            "formula_grounding", "placeholder_not_cited"} <= set(args)


def test_mixed_delta_unions_consumers_and_avoids_duplicate_browser_runs():
    ui = "scripts/templates/dashboard.html"
    assert "tests/e2e" in merge_commands(ui)
    args = merge_commands(ui, "lean/lean_deps.json", "notebooks/demo.ipynb", "papers/D1/paper.tex")
    assert {"--graph", "tests/e2e", "notebook_exec", "paper_latex_compiles", "atlas_integrity"} <= set(args)
    assert [arg for arg in args if arg.startswith("tests/e2e")] == ["tests/e2e"]


@pytest.mark.parametrize("path", ["mystery", "scripts/unknown.py", "src/new_scope.py", "uv.lock",
                                  "lean/unknown", "tests/conftest.py", "tests/test_removed.py"])
def test_uncovered_path_blocks_an_otherwise_covered_merge(path):
    with pytest.raises(ValueError, match="Explicit review"):
        merge_commands("scripts/verify_scope.py", path)


def commit_policy(repo):
    git(repo, "switch", "-qc", "topic")
    (repo / "AGENTS.md").write_text("policy")
    git(repo, "add", "AGENTS.md")
    git(repo, "commit", "-qm", "policy")


def test_merge_plan_identifies_revisions_and_verifies_policy(repo, capsys):
    assert verify_scope.main(["--merge-gate", "--plan"]) == 2  # empty
    commit_policy(repo)
    assert verify_scope.main(["--merge-gate", "--since", "main", "--plan"]) == 0
    out = capsys.readouterr().out
    for ref in ("main", "HEAD"):
        assert git(repo, "rev-parse", ref).stdout.decode().strip() in out
    assert "tests/test_verify_scope.py" in out and "-p scripts.merge_pytest" in out
    assert "scripts/lean_version_check.py --candidate ." in out
    assert "tests/e2e" not in out
    (repo / "untracked").touch()
    assert verify_scope.main(["--merge-gate", "--plan"]) == 2


def test_merge_rejects_a_base_outside_candidate(repo):
    commit_policy(repo)
    git(repo, "switch", "-q", "main")
    git(repo, "commit", "--allow-empty", "-qm", "advance")
    git(repo, "switch", "-q", "topic")
    assert verify_scope.main(["--merge-gate", "--plan"]) == 2


def test_merge_detects_moving_base(repo, monkeypatch):
    commit_policy(repo)
    original = subprocess.run

    def change_base(command, **kwargs):
        if command[0] == "uv":
            return original(["git", "branch", "-f", "main", "HEAD"], cwd=repo)
        return original(command, **kwargs)

    monkeypatch.setattr(verify_scope.subprocess, "run", change_base)
    assert verify_scope.main(["--merge-gate", "--since", "main"]) == 1


@pytest.mark.parametrize("source,success", [
    ("def test_present(): pass", True),
    ("", False),
    ("import pytest\npytest.skip('missing corpus', allow_module_level=True)", False),
    ("import pytest\ndef test_unmeasured(): pytest.skip('no input')", False),
])
@pytest.mark.parametrize("use_directory", [False, True])
def test_merge_requires_each_selected_target(tmp_path, monkeypatch, source, success, use_directory):
    monkeypatch.setenv("PYTHONPATH", str(Path(__file__).resolve().parents[1]))
    monkeypatch.delenv("PYTEST_ADDOPTS", raising=False)
    (tmp_path / "suite").mkdir()
    (tmp_path / "suite/test_good.py").write_text("def test_good(): pass")
    (tmp_path / "suite/test_subject.py").write_text(source)
    args = ["suite"] if use_directory else ["suite/test_good.py", "suite/test_subject.py"]
    result = subprocess.run([sys.executable, "-m", "pytest", "-q", "-p", "scripts.merge_pytest",
                             *args], cwd=tmp_path, capture_output=True, text=True)
    assert result.returncode == (0 if success else 1), result.stdout + result.stderr
    if not success:
        assert "test_subject.py" in result.stdout and "Unmeasured" in result.stdout


@pytest.mark.parametrize("changed,exclude_pg", [
    ("def extract_nodes(): return [1]\ndef write_graph_to_pg(): pass", True),
    ("def extract_nodes(): return []\ndef write_graph_to_pg(): raise ValueError", False),
    ("def extract_nodes(): return []\nPG_GRAPH_NAME = 'new'", False),
])
def test_graph_writer_is_required_unless_only_extractor_bodies_changed(repo, changed, exclude_pg, capsys):
    path = repo / "scripts/build_graph.py"
    path.parent.mkdir()
    path.write_text("def extract_nodes(): return []\ndef write_graph_to_pg(): pass")
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "base graph")
    git(repo, "switch", "-qc", "topic")
    path.write_text(changed)
    git(repo, "commit", "-qam", "graph change")
    assert verify_scope.main(["--merge-gate", "--plan"]) == 0
    out = capsys.readouterr().out
    assert "tests/test_build_graph.py" in out
    assert ("--deselect=tests/test_build_graph.py::TestPGWrite::" in out) == exclude_pg


@pytest.mark.parametrize("build", [True, False])
def test_version_check_follows_the_build_in_both_gates(repo, monkeypatch, capsys, build):
    commit_policy(repo)
    steps = [("build", ["uv", "run", "python", "scripts/slotctl.py", "build"])] if build else []
    steps += [("other", ["uv", "run", "python", "other.py"])]
    monkeypatch.setattr(verify_scope, "_plan", lambda *_, **__: (list(steps), []))
    monkeypatch.setattr(verify_scope, "_full_plan", lambda: list(steps))
    for gate in ("--merge-gate", "--full-gate"):
        assert verify_scope.main([gate, "--plan"]) == 0
        out = capsys.readouterr().out
        check = out.index("lean_version_check.py --candidate .")
        assert check < out.index("other.py")
        assert not build or out.index("slotctl.py build") < check
