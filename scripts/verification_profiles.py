"""Select local verification commands from workflow inputs without collecting pytest."""

from __future__ import annotations

from fnmatch import fnmatchcase
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROFILES = ("lean", "lean-deep", "papers", "notebooks", "frontend", "ratchets", "python", "plugin")
PLUGIN_TESTS = ".claude/plugins/skeft-qa/tests"

# These are change triggers. A path can activate multiple workflows. Source consumers
# shared by the dashboard, notebooks and papers deliberately appear on multiple routes.
_INPUTS = {
    "lean-deep": (
        "scripts/extract_lean_deps.py", "scripts/validation/checks/lean_*.py",
        "lean/SKEFTHawking/ExtractDeps.lean", "lean/SKEFTHawking/AxiomAudit.lean",
    ),
    "frontend": (
        "scripts/templates/*", "scripts/provenance_dashboard.py", "scripts/dashboard_*.py",
        "scripts/datastar_*.py", "scripts/build_graph.py", "scripts/extract_lean_deps.py",
        "scripts/graph_integrity.py", "scripts/qi_register.py", "scripts/readiness_gates.py",
        "scripts/sentence_findings.py", "scripts/sentence_state.py", "scripts/verification_state.py",
        "src/core/citations.py", "src/core/constants.py", "src/core/formulas.py",
        "src/core/provenance.py", "src/core/provenance_writer.py", "tests/e2e/*",
        "tests/test_dashboard_*.py", "tests/test_bundles_dashboard.py",
        "tests/test_graph_dashboard.py", "tests/test_template_contract.py",
    ),
    "notebooks": (
        "notebooks/*", "data/*", "src/*.py", "scripts/pre-commit-notebooks.sh",
        "scripts/validation/checks/notebooks.py", "tests/test_d5_notebooks.py",
    ),
    "papers": (
        "papers/*", "figures/*", "scripts/paper_tables/*", "scripts/*bundle*.py",
        "scripts/render_paper_tables.py", "scripts/review_figures.py", "scripts/audit_paper_lean_refs.py",
        "scripts/validation/_tex.py", "scripts/validation/checks/papers_prose.py",
        "scripts/validation/checks/prose_lean_refs.py",
        "scripts/validation/checks/citations.py", "scripts/validation/checks/bundles_readiness.py",
        "docs/counts.tex", "docs/PAPER_DRAFT_MAPPING.md", "docs/source_acquisition_overlay.json",
        "docs/primary_sources_state.json", "src/core/formulas.py",
        "src/core/constants.py", "src/core/citations.py", "src/core/visualizations.py",
    ),
    "paper-hook": ("scripts/paper_precommit.py", "scripts/pre-commit-sync.sh"),
    "ratchets": (
        "papers/AutomatedReviews/*", "docs/review_finding_supersessions.json",
        "docs/required_open_ceilings.json", "scripts/validation/*",
        "scripts/validate.py", "scripts/qi_register.py", "scripts/readiness_gates.py",
        "scripts/bundle_readiness.py", "src/core/constants.py", "tests/*ratchet*.py",
        "tests/test_d5_mutation_obligation.py",
    ),
    "plugin": (".claude/plugins/*", ".claude-plugin/*", "tests/test_plugin*.py"),
    "slots": (
        "scripts/slotctl.py", "scripts/lean_slots/*", "scripts/setup_lean_worktree_slots.sh",
        "config/lean-slots*.json", ".codex/*", "AGENTS.md", "tests/test_lean_slots.py",
        "tests/test_codex_lean_slot_policy.py",
    ),
    "architecture": ("docs/architecture/*", "docs/adrs/*"),
}

_TESTS = {
    "lean": ("tests/test_lean_integrity.py",),
    "lean-deep": ("tests/test_extract_lean_deps.py", "tests/test_validate_lean_deps_snapshot.py"),
    "papers": ("tests/test_d5_papers_prose.py", "tests/test_d5_prose_lean_refs.py",
               "tests/test_d5_citations.py", "tests/test_bundle_consistency.py",
               "tests/test_paper_precommit.py"),
    "paper-hook": ("tests/test_paper_precommit.py",),
    "notebooks": ("tests/test_d5_notebooks.py",),
    "frontend": ("tests/e2e", "tests/test_template_contract.py", "tests/test_bundles_dashboard.py",
                 "tests/test_graph_dashboard.py", "tests/test_dashboard_flow.py",
                 "tests/test_dashboard_attention.py", "tests/test_dashboard_loops.py",
                 "tests/test_dashboard_graph_cache.py"),
    "ratchets": ("tests/test_ratchets_have_zero_headroom.py", "tests/test_d5_mutation_obligation.py",
                 "tests/test_flags_ratchet_seam.py", "tests/test_native_decide_ratchet.py",
                 "tests/test_d5_bundles_readiness.py::TestTheOpenRequiredPopulationRatchets"),
    "plugin": (PLUGIN_TESTS, "tests/test_plugin_lifecycle.py", "tests/test_plugin_prompt_code_refs.py"),
    "slots": ("tests/test_lean_slots.py", "tests/test_codex_lean_slot_policy.py"),
    "architecture": ("tests/test_architecture_claims.py", "tests/test_architecture_inventory.py"),
}
_CHECKS = {
    "lean": ("lean_modules_in_build_graph",),
    "lean-deep": ("lean_zero_sorry", "axiom_closure_allowlist", "vacuous_statement_audit",
                  "existential_witness_disclosure", "chain_backing_targets_resolve", "counts_fresh"),
    "papers": ("paper_latex_compiles", "prose_theorem_reference_coverage", "bundle_cross_references_resolve", "bundle_prose_em_dash_free",
               "bundle_figure_integrity", "bundle_figure_adequacy", "bundle_structural_coherence",
               "bundle_reader_facing_voice", "bundle_todo_free_before_green", "review_verify_is_one_command",
               "seed_residue_absent", "bundle_lean_module_coverage", "bundle_abstract_length",
               "apex_theorem_claims_grounded", "apex_claims_not_vacuous", "spelled_out_census_figures",
               "chain_backing_targets_resolve", "counts_fresh"),
    "notebooks": ("notebooks", "notebook_exec", "viz_consistency", "notebook_markdown_retracted_claims",
                  "notebook_stored_outputs_current"),
    "ratchets": ("bundle_stage13_claim_consistent",),
    "architecture": ("architecture_inventory_fresh",),
    "plugin": ("architecture_inventory_fresh",),
}
_ENVIRONMENT = {"pyproject.toml", "uv.lock", ".python-version"}


def plan(paths, profiles=()):
    """Return deduplicated (label, argv) steps and the verification limits."""
    active = set(profiles)
    unknown_profiles = active.difference(PROFILES)
    if unknown_profiles:
        raise ValueError(f"Unknown verification profiles: {', '.join(sorted(unknown_profiles))}")
    tests, checks = set(), set()
    notices = []
    full_python = check_collection = False
    force_notebooks = "notebooks" in active
    for path in sorted(set(paths)):
        matched = {name for name, patterns in _INPUTS.items()
                   if any(fnmatchcase(path, pattern) for pattern in patterns)}
        if path in _ENVIRONMENT:
            active.update(("python", "notebooks", "frontend", "plugin", "papers", "ratchets"))
            # Python environment changes invalidate the notebook execution cache's premise.
            full_python = force_notebooks = True
        elif path.startswith("lean/"):
            if ((path.startswith("lean/SKEFTHawking/") or path == "lean/SKEFTHawking.lean")
                    and path.endswith(".lean") and "lean-deep" not in matched):
                matched.add("lean")
            else:
                matched.add("lean-deep")
            if path.startswith(("lean/NavierStokes/", "lean/NavierStokes.lean")):
                notices.append("NavierStokes is a separate Lake library. Its target requires its own build.")
        elif path.startswith(("tests/", "scripts/tests/", PLUGIN_TESTS + "/")):
            test_file = Path(path)
            if test_file.name.startswith("test_") and test_file.suffix == ".py" and (ROOT / path).is_file():
                tests.add(path)
            elif test_file.name.startswith("test_") and test_file.suffix == ".py":
                # Deleted or renamed: its previous node IDs are no longer runnable.
                # Check discovery; an execution of every unrelated test adds no evidence here.
                check_collection = True
            elif not path.startswith(("tests/e2e/", PLUGIN_TESTS + "/")):
                # A shared fixture or a removed module can affect consumers anywhere.
                full_python = True
            if path.startswith("tests/"):
                checks.add("counts_fresh")
        elif path.startswith(("src/", "scripts/")):
            if path.endswith((".py", ".sh")):
                checks.update(("architecture_inventory_fresh", "module_census_fresh", "counts_fresh"))
            matching_test = f"tests/test_{Path(path).stem}.py"
            if path.endswith(".py") and (ROOT / matching_test).is_file():
                tests.add(matching_test)
            if path == "scripts/pre-commit-sync.sh":
                tests.update(("tests/test_ci_mode.py::TestCommitGateCheckNamesAreReal",
                              "tests/test_validate_lean_deps_snapshot.py",
                              "tests/test_architecture_inventory.py"))
            # Shared validation and graph infrastructure have many independent consumers.
            if path.startswith("scripts/validation/checks/"):
                owner_tests = f"tests/test_d5_{Path(path).stem}.py"
                if (ROOT / owner_tests).is_file():
                    tests.add(owner_tests)
            if path in {"scripts/validate.py", "scripts/validate_helpers.py",
                        "scripts/validation/_registry.py", "scripts/validation/_config.py",
                        "scripts/validation/_memo.py"}:
                matched.update(("papers", "notebooks", "ratchets", "lean"))
                checks.update(_CHECKS["lean-deep"])
            if path.startswith("src/") or not matched or path in {
                "scripts/build_graph.py", "scripts/validate.py", "scripts/extract_lean_deps.py",
                "scripts/validate_helpers.py", "scripts/validation/_registry.py",
                "scripts/validation/_config.py", "scripts/validation/_memo.py",
            }:
                matched.add("python")
        elif path.startswith("data/"):
            force_notebooks = True
        elif path.startswith("notebooks/"):
            checks.update(("module_census_fresh", "counts_fresh"))
        elif path.startswith("docs/counts."):
            checks.update(("counts_fresh", "theorem_census_agrees"))
        elif path == "docs/MODULE_CENSUS.md":
            checks.add("module_census_fresh")
        elif path == "docs/ATLAS_HEATMAP.md":
            checks.add("theorem_census_agrees")
        elif path.startswith("rust/"):
            notices.append("Rust extension changes require a candidate rebuild with "
                           "`PYO3_USE_ABI3_FORWARD_COMPATIBILITY=1 uv pip install -e rust/ "
                           "--force-reinstall --no-deps`, then "
                           "`uv run python scripts/verify_rhmc_correctness.py --keystone`.")
        elif not matched:
            notices.append(f"No automatic workflow for {path}.")
        active.update(matched)

    if "lean-deep" in active:
        active.add("lean")
    for name in active:
        tests.update(_TESTS.get(name, ()))
        checks.update(_CHECKS.get(name, ()))

    # A directory or file target already includes any individual child case.
    targets = sorted(t for t in tests if not any(
        t.startswith(parent + "/") or t.startswith(parent + "::") for parent in tests if parent != t))
    uv_python = ["uv", "run", "python"]
    steps = []
    if "lean-deep" in active:
        steps.append(("authoritative Lean build", [*uv_python, "scripts/slotctl.py", "build"]))
        steps.append(("candidate Lean extraction", [*uv_python, "scripts/extract_lean_deps.py", "--check"]))
    if full_python:
        steps.append(("all pytest workflows, including browser and slow tests",
                      [*uv_python, "-m", "pytest", "-m", "", "-q"]))
    else:
        if check_collection:
            steps.append(("pytest discovery after a removed test", [*uv_python, "-m", "pytest",
                                                                  "--collect-only", "-q", "-m", ""]))
        if "python" in active:
            # Run explicitly selected files (including their slow cases) exactly once.
            # Deselect an individual node without dropping its default-marked siblings.
            exclusions = [f"--deselect={t}" if "::" in t else f"--ignore={t}" for t in targets]
            steps.append(("default Python and plugin suite",
                          [*uv_python, "-m", "pytest", "-q", *exclusions]))
        if targets:
            names = ", ".join(sorted(active - {"python"}))
            label = f"selected tests ({names})" if names else "changed tests"
            steps.append((label, [*uv_python, "-m", "pytest", "-q", "-m", "", *targets]))
    if checks:
        # Keep the normal paper compilation cache and notebook content cache for iteration.
        # The chain and axiom checks require a fresh verdict from their real inputs.
        fresh = {"counts_fresh", "chain_backing_targets_resolve", "axiom_closure_allowlist",
                 "vacuous_statement_audit", "existential_witness_disclosure", "lean_zero_sorry"}
        ordinary = checks - fresh
        for selected, flags in ((ordinary, []), (checks & fresh, ["--no-memo"])):
            if not selected:
                continue
            args = [arg for check in sorted(selected) for arg in ("--check", check)]
            if force_notebooks and "notebook_exec" in selected:
                flags.append("--force-notebooks")
            steps.append((", ".join(sorted(selected)), [*uv_python, "scripts/validate.py", *args, *flags]))
    if "lean" in active and "lean-deep" not in active:
        notices.append("Lean source checks do not elaborate proofs. Use diagnostics in the matching "
                       "prepared editor or leased slot; use the deep Lean workflow for build evidence.")
    notices.append("The full merge-candidate and wave gates require separate verification.")
    return steps, notices
