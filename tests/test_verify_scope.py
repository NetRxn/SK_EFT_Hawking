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
            seen.append((tuple(command), kwargs["env"]))
            return SimpleNamespace(returncode=0)
        return original(command, **kwargs)

    monkeypatch.setenv("PYTEST_ADDOPTS", "-k one_case")
    monkeypatch.setattr(verify_scope, "_plan", lambda paths, profiles: (
        [("browser", ["uv", "run", "python", "-m", "pytest", "-m", "e2e", "tests/e2e"])], []))
    monkeypatch.setattr(verify_scope.subprocess, "run", record_child)
    assert verify_scope.main(["--profile", "frontend"]) == 0
    assert len(seen) == 1 and "PYTEST_ADDOPTS" not in seen[0][1]
    assert seen[0][1]["SKEFT_REQUIRE_BROWSER"] == "1"
    assert not any(arg.startswith("--durations") for arg in seen[0][0])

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


@pytest.mark.parametrize("source,before,after", [
    ("src/core/formulas.py", 'def result():\n    """Result"""\n',
     'def result():\n    """Result. Lean: resolution_variance_attained"""\n'),
    ("src/core/constants.py", 'ARISTOTLE_THEOREMS = {}\n',
     'ARISTOTLE_THEOREMS = {"resolution_variance_attained": {}}\n'),
    ("src/core/constants.py", 'EXISTENTIAL_WITNESS_REGISTRY = {}\n',
     'EXISTENTIAL_WITNESS_REGISTRY = {"resolution_variance_attained": {}}\n'),
])
def test_sold_existential_inputs_select_measured_witness_gate(repo, capsys, source, before, after):
    path = repo / source
    path.parent.mkdir(parents=True)
    path.write_text(before)
    git(repo, "add", source)
    git(repo, "commit", "-qm", "existing result inputs")
    path.write_text(after)
    git(repo, "add", source)
    git(repo, "commit", "-qm", "sell or disclose result")
    assert verify_scope.main(["--merge-gate", "--since", "HEAD^", "--plan"]) == 0
    out = capsys.readouterr().out
    selected = [line for line in out.splitlines() if "--check existential_witness_disclosure" in line]
    assert len(selected) == 1
    assert "--require-measured" in selected[0] and "--iteration" in selected[0]
    assert "scripts/slotctl.py build" not in out


def test_existing_witness_route_deduplicates_mixed_lean_formula_inputs():
    args = merge_commands("src/core/formulas.py", "lean/SKEFTHawking/Basic.lean")
    assert args.count("existential_witness_disclosure") == 1


def test_unrelated_operator_guide_does_not_select_sole_witness_gate():
    args = merge_commands("docs/dev-loops/LEAN_SLOT_OPERATOR_GUIDE.md")
    assert "existential_witness_disclosure" not in args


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


@pytest.mark.parametrize("port", ["mertens-cancellation", "lattice-gauge-dobrushin"])
@pytest.mark.parametrize("name", ["README.md", "source-manifest.json"])
def test_port_provenance_checks_source_bytes(port, name):
    args = merge_commands(f"docs/references/{port}/{name}")
    assert "tests/test_lean_integrity.py" in args
    assert not any(arg.startswith("tests/e2e") for arg in args)


def test_dobrushin_source_change_checks_port_provenance():
    source = "lean/SKEFTHawking/MarkovSemigroups/Convergence/Doeblin.lean"
    steps, _ = verify_scope._plan([source])
    args = [arg for _, argv in steps for arg in argv]
    assert "tests/test_lean_integrity.py" in args
    assert not any(arg.startswith("tests/e2e") for arg in args)

    proof_only = merge_commands(source)
    mixed = merge_commands(source,
                           "docs/references/lattice-gauge-dobrushin/README.md",
                           "docs/references/lattice-gauge-dobrushin/source-manifest.json")
    assert mixed == proof_only
    assert {"tests/test_lean_integrity.py", "scripts/slotctl.py", "build",
            "scripts/extract_lean_deps.py", "--check"} <= set(mixed)
    assert not any(arg.startswith("tests/e2e") for arg in mixed)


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


def test_roadmap_selects_the_live_corpus_parser_alongside_proof_checks():
    roadmap = "docs/roadmaps/Phase6n_Roadmap.md"
    observer = "tests/test_parked_items.py"
    assert observer in merge_commands(roadmap)
    args = merge_commands(roadmap, "docs/roadmaps/Phase6AC_Roadmap.md",
                          "lean/SKEFTHawking/Basic.lean")
    assert args.count(observer) == 1
    assert "tests/test_lean_integrity.py" in args


@pytest.mark.parametrize("path", ["mystery", "scripts/unknown.py",
                                  "docs/roadmaps/nested/a.md", "docs/roadmaps/a.json", "src/new_scope.py", "uv.lock",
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
    assert "--durations=25 --durations-min=0.1" in out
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
    command = [sys.executable, "-m", "pytest", "-q", "-p", "scripts.merge_pytest",
               "--durations=25", "--durations-min=0.1", *args]
    result = subprocess.run(command, cwd=tmp_path, capture_output=True, text=True)
    assert result.returncode == (0 if success else 1), result.stdout + result.stderr
    assert "slowest 25 durations" in result.stdout
    if not success:
        assert "test_subject.py" in result.stdout and "Unmeasured" in result.stdout
    else:
        # A named target can expand via parametrized fixtures.
        (tmp_path / "suite/test_subject.py").write_text(
            "import pytest\n@pytest.fixture(params=[1,2])\n"
            "def case(request): return request.param\n"
            "def test_subject(case): assert case in (1,2)\n")
        selected = command[:-len(args)] + ["suite/test_subject.py::test_subject"]
        measured = subprocess.run(selected, cwd=tmp_path, capture_output=True, text=True)
        assert measured.returncode == 0 and "2 passed" in measured.stdout
        partial = subprocess.run([*selected, "--deselect=" + selected[-1] + "[2]"],
                                 cwd=tmp_path, capture_output=True, text=True)
        assert partial.returncode == 1 and "Unmeasured" in partial.stdout
        (tmp_path / "suite/test_subject.py").write_text(
            "import pytest\n@pytest.mark.parametrize('n', [1, 2])\n"
            "def test_subject(n):\n    if n == 2: pytest.skip('not measured')\n")
        skipped = subprocess.run(selected, cwd=tmp_path, capture_output=True, text=True)
        assert skipped.returncode == 1 and "Unmeasured" in skipped.stdout
        # Timing must not mask a genuine failure even if all targets collect.
        (tmp_path / "suite/test_subject.py").write_text("def test_subject(): assert False")
        failed = subprocess.run(command, cwd=tmp_path, capture_output=True, text=True)
        assert failed.returncode == 1, failed.stdout + failed.stderr
        assert "failed" in failed.stdout and "slowest 25 durations" in failed.stdout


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


@pytest.mark.parametrize("gate", ["--merge-gate", "--full-gate"])
def test_explicit_workspace_context_only_reaches_version_and_pytest(repo, monkeypatch, gate):
    from types import SimpleNamespace

    commit_policy(repo)
    workspace = repo.parent / f"{repo.name}-live workspace"
    workspace.mkdir()
    steps = [
        ("pytest", ["uv", "run", "python", "-m", "pytest", "-q", "tests/test_lean_slots.py"]),
        ("validation", ["uv", "run", "python", "scripts/validate.py", "--check", "probe"]),
    ]
    monkeypatch.setattr(verify_scope, "_plan", lambda *_, **__: (list(steps), []))
    monkeypatch.setattr(verify_scope, "_full_plan", lambda: list(steps))
    monkeypatch.setenv("SKEFT_LIVE_WORKSPACE", "/stale-context")
    monkeypatch.setenv("LEAN_SLOT_CONFIG", "/existing-config")
    monkeypatch.setenv("LEAN_SLOT_STATE_DIR", "/existing-state")
    monkeypatch.setenv("PYTEST_ADDOPTS", "-k one_case")
    original = subprocess.run
    seen = []

    def record(command, **kwargs):
        if command[0] == "uv":
            seen.append((tuple(command), kwargs["env"]))
            return SimpleNamespace(returncode=0)
        return original(command, **kwargs)

    monkeypatch.setattr(verify_scope.subprocess, "run", record)
    for explicit in (True, False):
        seen.clear()
        args = [gate, "--workspace", str(workspace)] if explicit else [gate]
        assert verify_scope.main(args) == 0
        version, pytest_command, validation = seen
        assert ("--workspace" in version[0]) is explicit
        if explicit:
            assert version[0][-2:] == ("--workspace", str(workspace.resolve()))
            assert pytest_command[1]["SKEFT_LIVE_WORKSPACE"] == str(workspace.resolve())
        else:
            assert "SKEFT_LIVE_WORKSPACE" not in pytest_command[1]
        assert "SKEFT_LIVE_WORKSPACE" not in version[1]
        assert "SKEFT_LIVE_WORKSPACE" not in validation[1]
        assert "PYTEST_ADDOPTS" not in pytest_command[1]
        assert ("scripts.merge_pytest" in pytest_command[0]) is (gate == "--merge-gate")
        timing = ("--durations=25", "--durations-min=0.1")
        expected = tuple(steps[0][1])
        if gate == "--merge-gate":
            expected += ("-p", "scripts.merge_pytest", *timing)
        assert pytest_command[0] == expected
        assert "--require-measured" in validation[0]
        for _, env in seen:
            assert env["LEAN_SLOT_CONFIG"] == "/existing-config"
            assert env["LEAN_SLOT_STATE_DIR"] == "/existing-state"
        # The parent context itself is not modified.
        assert verify_scope.os.environ["SKEFT_LIVE_WORKSPACE"] == "/stale-context"


def test_workspace_flag_requires_live_consumer_and_existing_directory(tmp_path, capsys, monkeypatch):
    from types import SimpleNamespace

    context = ["--workspace", str(tmp_path)]
    assert verify_scope.main(["--profile", "python", *context, "--plan"]) == 2
    assert "--workspace requires" in capsys.readouterr().err
    assert verify_scope.main(["--full-gate", "--workspace", str(tmp_path / "absent"), "--plan"]) == 2
    assert verify_scope.main(["--full-gate", "--workspace", __file__, "--plan"]) == 2
    slots = ["--profile", "slots"]
    assert verify_scope.main([*slots, "--profile", "python", *context, "--plan"]) == 2
    assert verify_scope.main([*slots, "--plan"]) == 0
    assert "No explicit live workspace" in capsys.readouterr().out

    seen = []
    def record(command, *, cwd, env):
        seen.append((command, env.get("SKEFT_LIVE_WORKSPACE")))
        return SimpleNamespace(returncode=0)
    monkeypatch.setattr(verify_scope, "_tree_state", lambda: {})
    monkeypatch.setattr(verify_scope.subprocess, "run", record)
    assert verify_scope.main([*slots, *context]) == 0
    [(command, supplied)] = seen
    assert "tests/test_lean_slot_handback_waves.py" in command
    assert "scripts.merge_pytest" in command and supplied == str(tmp_path.resolve())

    seen.clear()
    paths = ["scripts/lean_slots/controller.py"]
    monkeypatch.setattr(verify_scope, "_changes", lambda _: (paths, "working tree", "HEAD"))
    assert verify_scope.main(context) == 2 and not seen
    paths[:] = ["tests/test_public_primary_guard.py"]
    assert verify_scope.main(context) == 0
    assert [(ctx, "scripts.merge_pytest" in cmd) for cmd, ctx in seen if "pytest" in cmd] == [
        (str(tmp_path.resolve()), True)]
    assert all(ctx is None for cmd, ctx in seen if "pytest" not in cmd)
    seen.clear()
    monkeypatch.setattr(verify_scope, "_merge_scope", lambda _: (
        ("main", "base", "head"), ["tests/lean_slot_fixtures.py"]))
    monkeypatch.setattr(verify_scope, "_tree_state", lambda: {"head": "head", "changed_files": {}})
    monkeypatch.setattr(verify_scope, "_commit", lambda _: "base")
    opt_in = "--qualify-slot-fixtures"
    assert verify_scope.main([opt_in, "--plan"]) == 2
    assert verify_scope.main(["--merge-gate", "--plan"]) == 0
    plan = capsys.readouterr().out
    assert opt_in in plan and "tests/test_lean_slot_admission_freshness.py" in plan
    assert verify_scope.main(["--merge-gate"]) == 2
    assert opt_in in capsys.readouterr().err and not seen
    assert verify_scope.main(["--merge-gate", opt_in]) == 0
    [cases] = [cmd for cmd, _ in seen if "pytest" in cmd]
    assert "scripts.merge_pytest" in cases and "tests/test_lean_slot_admission_cli.py" in cases
