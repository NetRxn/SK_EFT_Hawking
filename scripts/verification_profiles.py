"""Select local verification commands from workflow inputs without collecting pytest."""

from __future__ import annotations

from fnmatch import fnmatchcase
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROFILES = ("lean", "lean-deep", "papers", "notebooks", "frontend", "ratchets", "python", "plugin", "slots")
PLUGIN_TESTS = ".claude/plugins/skeft-qa/tests"

# These are change triggers. A path can activate multiple workflows. Source consumers
# shared by the dashboard, notebooks and papers deliberately appear on multiple routes.
_INPUTS = {
    "lean": (
        "docs/references/mertens-cancellation/README.md",
        "docs/references/mertens-cancellation/source-manifest.json",
        "docs/references/lattice-gauge-dobrushin/README.md",
        "docs/references/lattice-gauge-dobrushin/source-manifest.json",
    ),
    "lean-deep": (
        "scripts/extract_lean_deps.py", "scripts/validation/checks/lean_*.py",
        "lean/SKEFTHawking/ExtractDeps.lean", "lean/SKEFTHawking/AxiomAudit.lean",
    ),
    "frontend": (
        "scripts/templates/*", "scripts/provenance_dashboard.py", "scripts/dashboard_*.py",
        "scripts/datastar_*.py", "scripts/build_graph.py", "scripts/extract_lean_deps.py",
        "scripts/lean_dep_store.py",
        "scripts/graph_integrity.py", "scripts/paper_artifacts.py", "scripts/qi_register.py", "scripts/readiness_gates.py",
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
        "docs/PAPER_DRAFT_MAPPING.md", "docs/source_acquisition_overlay.json",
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
        "scripts/slotctl.py", "scripts/lean_heavy.py", "scripts/lean_slots/*",
        "scripts/setup_lean_worktree_slots.sh",
        "tests/lean_slot_fixtures.py", "config/lean-slots*.json", ".codex/*", "AGENTS.md", "tests/test_lean_slot*.py",
        "tests/test_codex_lean_slot_policy.py", "tests/test_public_primary_guard.py",
        "scripts/lean_version_check.py", "tests/test_lean_version_check.py",
        "docs/dev-loops/LEAN_SLOT_OPERATOR_GUIDE.md", "docs/dev-loops/HARNESS_GUIDE.md",
    ),
    "architecture": ("docs/architecture/*", "docs/adrs/*"),
}

# The explicit profile is the union. Only controller tests import shared fixtures.
_SHARED = "tests/lean_slot_fixtures.py"
_PUBLICATION = "tests/test_lean_slot_admission_freshness.py"
_CONTROLLER = (
    "tests/test_lean_slots.py", "tests/test_lean_slots_upgrade_gate.py",
    "tests/test_lean_slot_admission.py", "tests/test_lean_slot_admission_cli.py",
    _PUBLICATION, "tests/test_lean_slot_handback.py", "tests/test_lean_slot_handback_waves.py",
)
_HOST = ("tests/test_public_primary_guard.py", "tests/test_lean_version_check.py")
_PROVIDER = ("tests/test_codex_lean_slot_policy.py",)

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
    "slots": (*_CONTROLLER, *_HOST, *_PROVIDER),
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


_POLICY = {
    "AGENTS.md", "CLAUDE.md", "docs/WAVE_EXECUTION_PIPELINE.md",
    "docs/adrs/ADR-018-workflow-test-selection.md", "scripts/verify_scope.py",
    "scripts/verification_profiles.py", "scripts/verify_generated.py", "scripts/merge_pytest.py",
    "scripts/tests/test_verify_generated.py", "tests/test_verify_scope.py",
    "tests/test_verification_profiles.py",
}
_GRAPH_DATA = {"lean/lean_deps.json", "lean/atlas_view.json", "docs/ATLAS_HEATMAP.md"}
_GRAPH_CODE = {"scripts/atlas_view.py", "scripts/atlas_heatmap.py", "scripts/export_web_atlas.py",
               "scripts/graph_integrity.py", "scripts/build_graph.py", "src/core/constants.py",
               "scripts/validate_helpers.py", "scripts/validation/checks/graph_atlas.py"}
_GRAPH_READONLY_CLIS = {"scripts/audit_hypothesis_dependents.py", "scripts/count_theorem_reuse.py"}
_GRAPH_CONSUMERS = {
    "tests/test_graph_integrity.py", "tests/test_atlas_view.py",
    "tests/test_graph_dashboard.py", "tests/test_web_export_atlas.py", "tests/test_d5_graph_atlas.py",
}
_GRAPH_BROWSER = {"tests/e2e/test_graph_tab.py", "tests/e2e/test_lean_tab.py"}
_TRUST_RATCHET = ("tests/test_ratchets_have_zero_headroom.py::TestRatchetsHaveZeroHeadroom"
                  "::test_population_equals_ceiling[native_decide_regression]")
_COUNTS = {"docs/counts.json", "docs/counts.tex", "scripts/update_counts.py"}
_EXTRACTOR = {"scripts/extract_lean_deps.py", "scripts/lean_dep_store.py", "lean/SKEFTHawking/ExtractDeps.lean",
              "lean/SKEFTHawking/AxiomClosure.lean"}


# Keep --profile slots intact. These are mandatory targets for known changes,
# including slow cases. Use representative real transactions across each boundary.
SLOT_TESTS = frozenset(_TESTS["slots"])
_SLOT = "tests/test_lean_slots.py::test_"
_QUEUE = "tests/test_lean_slot_admission.py::test_"
_OWNER = ("tests/test_lean_slots_upgrade_gate.py",
          _SLOT + "a_different_session_cannot_drive_another_sessions_lease")
_RETRY = _QUEUE + "only_typed_lock_receipt_retries"
_CYCLE = "tests/test_lean_slot_admission_cli.py::test_cli_wait_holds_activity_and_preserves_fixed_acquire"
_ADMISSION = (_CYCLE, _QUEUE + "maximal_compatible_matching", _QUEUE + "continuous_competition_favors_last_unserved_team",
              _QUEUE + "canceled_live_generation_does_not_block", _QUEUE + "flock_hardlink_fails_closed",
              _QUEUE + "neutral_separate_processes_real_queue_lock",
              _QUEUE + "flexible_skip_preserves_ticket_and_rematches_other_waiters",
              "tests/test_lean_slot_admission_cli.py::test_cli_rejects_invalid_wait_without_waking",
              _RETRY)
_PREPARE = (_SLOT + "prepare_preserves_ignored_research_on_path_collision",
            _SLOT + "distinct_owner_prepare_contention_keeps_clean_lease_retryable")
_PIN = (_SLOT + "active_downstream_gate_rechecks_dependency_pin",
        _SLOT + "actual_registry_preserves_exact_overlay_role",
        _SLOT + "freshness_controller_rejects_changed_epoch_on_same_commit")
_RETURN = (_CYCLE, "tests/test_lean_slot_handback.py::test_recovery_at_every_boundary[worktrees-reclaim]",
           _SLOT + "absorb_refuses_a_head_changed_after_ready")
_BACKEND = (_SLOT + "handback_rolls_back_on_counterpart_start_failure",
            _SLOT + "runtime_dead_daemon_with_leases_is_not_dormant",
            _SLOT + "runtime_kernel_activity_lock_is_shared_and_crash_releases")
_ENTRY = ("tests/test_public_primary_guard.py::test_selected_primary_on_the_wrong_version_is_refused",
          "tests/test_lean_version_check.py::test_checkout_on_an_old_pin_fails",
          "tests/test_codex_lean_slot_policy.py::test_controller_guidance_uses_managed_environment_and_resolved_pins",
          "tests/test_codex_lean_slot_policy.py::test_unsupported_python_explains_recovery_before_controller_imports")
_DISPATCH = ("tests/test_codex_lean_slot_policy.py",
             _SLOT + "checked_codex_dispatch_opt_in_write_uses_slot_cwd")
_HEAVY = (_SLOT + "machine_heavy_crash_foreign_and_signal_fail_closed",)
_SLOT_ROUTES = {
    "scripts/lean_slots/admission.py": _ADMISSION,
    "scripts/lean_slots/claude_config.py": (_SLOT + "activate_rollback_reactivate_preserves_the_original_snapshot",),
    "scripts/lean_slots/cli.py": _ENTRY + _ADMISSION + _RETURN + (_PUBLICATION,),
    "scripts/lean_slots/controller.py": _ADMISSION + _PREPARE + _PIN + _RETURN + (_PUBLICATION,),
    "scripts/lean_slots/dispatch.py": _DISPATCH,
    "scripts/lean_slots/freshness.py": _PIN + _PREPARE + (_PUBLICATION, _RETRY),
    "scripts/lean_slots/handback.py": _RETURN + _PREPARE,
    "scripts/lean_slots/host_limits.py": (_SLOT + "a_knob_below_its_declared_minimum_fails_with_a_runnable_remedy",),
    "scripts/lean_slots/proxy.py": (_SLOT + "the_offline_reply_never_covers_tool_dispatch",
                                    _SLOT + "lean_build_is_denied_even_with_active_lease", *_PIN),
    "scripts/lean_slots/runtime.py": _BACKEND,
    "scripts/lean_slots/state.py": _PIN + _BACKEND + _HEAVY + _RETURN,
    "scripts/lean_slots/supervisor.py": _BACKEND,
    "scripts/lean_slots/upgrade_gate.py": _ADMISSION + _RETURN,
    "scripts/lean_heavy.py": _HEAVY,
    "scripts/slotctl.py": _ENTRY + (
        _CYCLE, "tests/test_public_primary_guard.py::test_standalone_checkout_is_unaffected",
        "tests/test_public_primary_guard.py::test_commands_requiring_selected_primary",
        "tests/test_public_primary_guard.py::test_inspection_and_shutdown_work_everywhere",
        "tests/test_public_primary_guard.py::test_only_selected_primary_may_build_even_with_matching_version"),
    "scripts/lean_version_check.py": _ENTRY + (
        "tests/test_lean_version_check.py::test_one_old_compiled_file_under_a_current_pin_fails",
        "tests/test_lean_version_check.py::test_candidate_is_judged_by_its_own_pin",
        "tests/test_lean_version_check.py::test_failing_lsof_cannot_pass",
        "tests/test_lean_version_check.py::test_standalone_checkout_has_nothing_to_compare"),
    "scripts/setup_lean_worktree_slots.sh": _ENTRY + _PREPARE,
    "config/lean-slots.public.json": _PIN + ("tests/test_codex_lean_slot_policy.py",),
    "AGENTS.md": _ENTRY,
    "docs/dev-loops/LEAN_SLOT_OPERATOR_GUIDE.md": _ENTRY,
    "docs/dev-loops/HARNESS_GUIDE.md": _ENTRY,
    ".codex/config.template.toml": _DISPATCH,
    ".codex/hooks/pre_tool_use_policy.py": _DISPATCH,
    **{f".codex/agents/lean-wt{n}-worker.toml": _DISPATCH for n in range(1, 4)},
}

# Keep iteration bounded for modules with large matrices or shared fixtures.
_SLOT_FIXTURES = {
    "tests/test_lean_slots.py": _PREPARE + _PIN + _RETURN,
    "tests/test_lean_slot_admission.py": _ADMISSION,
    _SHARED: _ADMISSION + _PREPARE + _PIN + _RETURN,
    "tests/test_lean_slot_handback.py": _RETURN,
    "tests/test_lean_slot_handback_waves.py": _RETURN + _ADMISSION,
}


def slot_fixture_modules(paths):
    """Merge requires whole affected modules, including unchanged consumers."""
    if _SHARED in paths:
        return set(_CONTROLLER)
    return set(_SLOT_FIXTURES).intersection(paths)


def plan(paths, profiles=(), *, merge=False, proof_constants=None):
    """Return deduplicated (label, argv) steps and the verification limits."""
    active = set(profiles)
    unknown_profiles = active.difference(PROFILES)
    if unknown_profiles:
        raise ValueError(f"Unknown verification profiles: {', '.join(sorted(unknown_profiles))}")
    tests, checks = set(), set()
    notices = []
    full_python = check_collection = False
    force_notebooks = "notebooks" in active
    # Treat the exact tracked storage members as the original logical graph.
    graph_members = {"lean/lean_deps_shards/manifest.json"} | {
        f"lean/lean_deps_shards/{b}.jsonl" for b in "0123456789abcdef"
    }
    paths = {"lean/lean_deps.json" if path in graph_members else path for path in paths}
    fixtures = slot_fixture_modules(paths)
    if fixtures:
        if merge:
            tests.update(fixtures)
        else:
            notices.append("Representative controller cases only. Merge requires --qualify-slot-fixtures "
                           "to run all cases in " + ", ".join(sorted(fixtures)))
    review = []
    controls = []
    reasons = set()
    if proof_constants not in ("ceiling", "registry", "hypotheses") or "src/core/constants.py" not in paths:
        proof_constants = None
    graph_code = paths & _GRAPH_CODE
    if proof_constants:
        graph_code.discard("src/core/constants.py")
        reasons.add("compiler trust ceiling")
        tests.update((_TRUST_RATCHET, "tests/test_native_decide_ratchet.py",
                      "tests/test_substrate_integrity_gates.py::test_native_decide_metric_in_counts_and_under_ceiling"))
        checks.update(("native_decide_regression",
                       "architecture_inventory_fresh", "module_census_fresh", "counts_fresh"))
    if proof_constants in ("registry", "hypotheses"):
        reasons.add("proof registry")
        tests.update(_GRAPH_CONSUMERS)
        tests.add("tests/test_d5_lean_statements.py::TestNogoSubstrateIntegrity")
        checks.update(("nogo_substrate_integrity", "atlas_integrity", "theorem_census_agrees"))
        controls.append(("generated no-go declarations",
                         ["uv", "run", "python", "scripts/gen_kernel_nogos_module.py", "--check"]))
    if proof_constants == "hypotheses":
        reasons.add("tracked hypotheses")
        tests.update(("tests/test_d5_lean_substrate.py", "tests/test_substrate_integrity_gates.py"))
        checks.update(("tracked_hypothesis_ledger", "tracked_hypotheses_fresh"))
    if paths & _POLICY:
        reasons.add("verification policy")
        tests.update(("tests/test_verify_scope.py", "tests/test_verification_profiles.py",
                      "scripts/tests/test_verify_generated.py", "tests/test_collection_census.py"))
    if merge:
        if graph_code or paths & (_GRAPH_DATA - {"docs/ATLAS_HEATMAP.md"}):
            reasons.add("graph and atlas consumers")
            tests.update(_GRAPH_CONSUMERS)
            checks.update(("atlas_integrity", "theorem_census_agrees"))
        # Regenerated proofs exercise the data readers. Changes to the graph
        # producers and UI still exercise the interactive views.
        if graph_code or (paths & _EXTRACTOR and paths & _GRAPH_DATA):
            tests.update(_GRAPH_BROWSER)
        if paths & _COUNTS:
            reasons.add("published counts")
            tests.update(("tests/test_collection_census.py", "tests/test_theorem_census_agrees.py"))
        if "scripts/research/torus_maxwell_energy.py" in paths:
            controls.append(("Maxwell energy identities", ["uv", "run", "python",
                                                          "scripts/research/torus_maxwell_energy.py"]))
    for path in sorted(paths):
        if proof_constants and path == "src/core/constants.py":
            continue
        matched = {name for name, patterns in _INPUTS.items()
                   if any(fnmatchcase(path, pattern) for pattern in patterns)}
        if merge:
            # Infrastructure and shared fixtures have no trustworthy narrow fallback.
            # Do not turn an unknown path into either a pass or an all-tests command.
            if path in _ENVIRONMENT or path.startswith(("rust/", "lean/NavierStokes")):
                review.append(path)
                continue
            if (path.startswith(("tests/", "scripts/tests/", PLUGIN_TESTS + "/"))
                    and not (ROOT / path).is_file()):
                review.append(path)
                continue
            if path.startswith("src/") and matched == {"notebooks"} and not (
                ROOT / f"tests/test_{Path(path).stem}.py"
            ).is_file():
                review.append(path)
                continue
            if path == "docs/PERMANENT_TRACKED_HYPOTHESES.md":
                checks.update(("tracked_hypothesis_ledger", "tracked_hypotheses_fresh"))
                continue
            if path in _GRAPH_READONLY_CLIS:
                tests.add("scripts/tests/test_lean_dep_store.py")
                checks.update(("architecture_inventory_fresh", "module_census_fresh"))
                continue
            if path in _COUNTS:
                checks.update(("counts_fresh", "theorem_census_agrees"))
                if path.startswith("scripts/"):
                    checks.update(("architecture_inventory_fresh", "module_census_fresh"))
                continue
            if path in _GRAPH_DATA - {"lean/lean_deps.json"}:
                continue
            if path in _EXTRACTOR:
                active.add("lean-deep")
                tests.add("tests/test_extraction_scope_hash.py::TestExtractionScopeHash")
                if path == "scripts/lean_dep_store.py":
                    active.add("frontend")
                    tests.add("scripts/tests/test_lean_dep_store.py")
                if path.startswith("scripts/"):
                    checks.update(("architecture_inventory_fresh", "module_census_fresh"))
                continue
            if path.startswith("lean/") and not (
                path in {"lean/lean_deps.json", "lean/lean_deps.json.hash", "lean/SKEFTHawking.lean",
                         "lean/lakefile.toml", "lean/lean-toolchain", "lean/lake-manifest.json"}
                or (path.startswith("lean/SKEFTHawking/") and path.endswith(".lean"))
            ):
                review.append(path)
                continue
        if path in _POLICY:
            if path == "AGENTS.md":
                tests.add("tests/test_codex_lean_slot_policy.py")
            if path.startswith("scripts/"):
                checks.update(("architecture_inventory_fresh", "module_census_fresh"))
            if path.startswith("tests/"):
                checks.add("counts_fresh")
            if path.startswith("docs/adrs/"):
                active.add("architecture")
            if "slots" not in matched:
                continue
        if "slots" in matched:
            reasons.add("controller")
            active.update(matched - {"slots"})
            if (path in SLOT_TESTS or path == _SHARED) and (ROOT / path).is_file():
                if path in _CONTROLLER or path == _SHARED:
                    tests.update(_OWNER)
                tests.update(_SLOT_FIXTURES.get(path, (path,)))
                checks.add("counts_fresh")
            elif path in _SLOT_ROUTES and (ROOT / path).is_file():
                tests.update(_OWNER)
                tests.update(_SLOT_ROUTES[path])
                if path.startswith("scripts/"):
                    checks.update(("architecture_inventory_fresh", "module_census_fresh"))
            else:
                raise ValueError(f"Explicit review required for unknown controller input {path}")
            continue
        if path in _ENVIRONMENT:
            active.update(("python", "notebooks", "frontend", "plugin", "papers", "ratchets"))
            # Python environment changes invalidate the notebook execution cache's premise.
            full_python = force_notebooks = True
        elif path.startswith("lean/"):
            if ((path.startswith("lean/SKEFTHawking/") or path == "lean/SKEFTHawking.lean")
                    and path.endswith(".lean") and "lean-deep" not in matched):
                matched.add("lean-deep" if merge else "lean")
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
                elif merge and matched == {"ratchets"}:
                    review.append(path)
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
                if not merge:
                    matched.add("python")
                elif (not matched and path not in _GRAPH_CODE and
                      path != "scripts/research/torus_maxwell_energy.py" and
                      not (path.endswith(".py") and (ROOT / matching_test).is_file())):
                    review.append(path)
        elif path.startswith("data/"):
            force_notebooks = True
        elif path.startswith("notebooks/"):
            checks.update(("module_census_fresh", "counts_fresh"))
        elif path in _COUNTS:
            checks.update(("counts_fresh", "theorem_census_agrees"))
        elif Path(path).parent == Path("docs/roadmaps") and path.endswith(".md"):
            # Match the non-recursive corpus read by parked_items.collect.
            tests.add("tests/test_parked_items.py")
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
            if merge:
                review.append(path)
            else:
                notices.append(f"No automatic workflow for {path}.")
        active.update(matched)

    if merge and (review or full_python):
        reason = ", ".join(sorted(set(review))) if review else "shared test infrastructure"
        raise ValueError(f"Explicit review required for {reason}. Identify affected checks before merging.")
    if "lean-deep" in active:
        active.add("lean")
    if merge:
        if "lean-deep" in active:
            tests.add(_TRUST_RATCHET)
            checks.add("nogo_substrate_integrity")
        # Preserve the deterministic soundness checks also used by pre-commit on main.
        if "lean-deep" in active or paths & {"src/core/formulas.py", "src/core/constants.py",
                                             "scripts/validation/_config.py", "scripts/validate_helpers.py"}:
            checks.update(("formula_grounding", "native_decide_regression", "placeholder_not_cited",
                           "existential_witness_disclosure"))
        if "papers" in active:
            checks.add("placeholder_not_cited")
        if "src/core/constants.py" in paths:
            checks.update(("tracked_hypothesis_ledger", "tracked_hypotheses_fresh",
                           "chain_backing_targets_resolve"))
    for name in active:
        selected = _TESTS.get(name, ())
        if merge and name == "lean-deep" and not paths & _EXTRACTOR:
            # The cold/warm extractor regression is for the producer, not each proof edit.
            selected = ("tests/test_validate_lean_deps_snapshot.py",)
        tests.update(selected)
        checks.update(_CHECKS.get(name, ()))

    # A directory or file target already includes any individual child case.
    targets = sorted(t for t in tests if not any(
        t.startswith(parent + "/") or t.startswith(parent + "::") for parent in tests if parent != t))
    uv_python = ["uv", "run", "python"]
    steps = []
    if "lean-deep" in active:
        steps.append(("authoritative Lean build", [*uv_python, "scripts/slotctl.py", "build"]))
        steps.append(("candidate Lean extraction", [*uv_python, "scripts/extract_lean_deps.py", "--check"]))
    # A checkout timestamp can trigger an unrelated regeneration. Measure
    # the collected census directly for controller fixtures on a stable graph.
    fixture_counts = (fixtures and active <= {"architecture"} and not graph_code
                      and not paths & _GRAPH_DATA)
    if merge or proof_constants or paths & _COUNTS or fixture_counts:
        parity = []
        if merge and "lean-deep" in active:
            parity.append("--graph")
        if graph_code or paths & _GRAPH_DATA or "lean-deep" in active or proof_constants in ("registry", "hypotheses"):
            parity.append("--atlas")
        if "counts_fresh" in checks or paths & _COUNTS:
            parity.append("--counts")
            checks.discard("counts_fresh")  # Parity includes the mapping row and never auto-repairs.
        if parity:
            steps.append(("generated output parity", [*uv_python, "scripts/verify_generated.py", *parity]))
    steps.extend(controls)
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
            names = ", ".join(sorted((active - {"python"}) | reasons))
            label = f"selected tests ({names})" if names else "changed tests"
            steps.append((label, [*uv_python, "-m", "pytest", "-q", "-m", "", *targets]))
    if checks:
        # Keep the normal paper compilation cache and notebook content cache for iteration.
        # The chain and axiom checks require a fresh verdict from their real inputs.
        fresh = {"counts_fresh", "chain_backing_targets_resolve", "axiom_closure_allowlist",
                 "nogo_substrate_integrity",
                 "vacuous_statement_audit", "existential_witness_disclosure", "lean_zero_sorry"}
        ordinary = checks - fresh
        for selected, flags in ((ordinary, []), (checks & fresh, ["--no-memo"])):
            if not selected:
                continue
            args = [arg for check in sorted(selected) for arg in ("--check", check)]
            if force_notebooks and "notebook_exec" in selected:
                flags.append("--force-notebooks")
            steps.append((", ".join(sorted(selected)), [*uv_python, "scripts/validate.py", *args, *flags]))
    if not merge and "lean" in active and "lean-deep" not in active:
        notices.append("Lean source checks do not elaborate proofs. Use diagnostics in the matching "
                       "prepared editor or leased slot; use the deep Lean workflow for build evidence.")
    if not merge:
        notices.append("Merge selection and wave approval are separate from local feedback.")
    return steps, notices
