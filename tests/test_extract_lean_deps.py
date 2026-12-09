"""Tests for scripts/extract_lean_deps.py — Lean declaration extraction wrapper.

Marked `slow`: `load_lean_deps()` invokes `lake env lean --run
SKEFTHawking/ExtractDeps.lean` whenever the cached hash is stale,
which is a 5-10 minute walk over the full Lean environment. Default
pytest skips this module; run with `-m slow` to include.
"""

import filecmp
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

pytestmark = pytest.mark.slow

PROJECT_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROJECT_ROOT))
sys.path.insert(0, str(PROJECT_ROOT / "scripts"))

from scripts.extract_lean_deps import load_lean_deps, compute_lean_hash


def test_persisted_cache_preserves_hygienic_dependencies(tmp_path):
    """Exercise the saved references without letting rendered JSON hide a lost edge."""
    lean_root = PROJECT_ROOT / "lean"
    extractor = Path("SKEFTHawking/ExtractDeps.lean")
    (tmp_path / extractor.parent).mkdir()
    for relative in (extractor, Path("lean-toolchain"), Path("lake-manifest.json")):
        shutil.copyfile(lean_root / relative, tmp_path / relative)

    def extract(filename):
        output = tmp_path / filename
        with output.open("wb") as stream:
            result = subprocess.run(
                ["lake", "env", sys.executable, "-c",
                 "import os, sys; os.chdir(sys.argv[1]); os.execvp('lean', ['lean', '--run', sys.argv[2]])",
                 str(tmp_path), str(extractor)],
                cwd=lean_root, stdout=stream, stderr=subprocess.PIPE, text=True,
                timeout=1800, check=False,
            )
        if result.returncode != 0:
            with output.open(errors="replace") as diagnostics:
                pytest.fail(f"{result.stderr}\n{diagnostics.read(8000)}")
        return output, result.stderr

    cold, cold_status = extract("cold.json")
    assert "immref cache 0->" in cold_status
    with cold.open() as stream:
        assert any(
            "ExpandedInstruction.match_on_same_ctor._@." in name
            for row in json.load(stream)
            for name in row["name_deps_project"]
        ), "The real derived hygienic edge must be present in the test environment"

    (tmp_path / ".lean_json_cache.json").unlink()
    warm, warm_status = extract("warm-references.json")
    assert "immref cache 0->" not in warm_status
    assert "mathlib leaf cache 0->" not in warm_status
    assert "typestr cache 0->" not in warm_status
    assert "json cache 0->" in warm_status
    assert filecmp.cmp(cold, warm, shallow=False)

    fully_warm, fully_warm_status = extract("warm-rendered.json")
    assert "json cache 0->" not in fully_warm_status
    assert filecmp.cmp(cold, fully_warm, shallow=False)


class TestComputeLeanHash:
    """Tests for staleness hash computation."""

    def test_hash_is_hex_string(self):
        h = compute_lean_hash()
        assert isinstance(h, str)
        assert len(h) == 16
        assert all(c in '0123456789abcdef' for c in h)

    def test_hash_deterministic(self):
        assert compute_lean_hash() == compute_lean_hash()


class TestLoadLeanDeps:
    """Tests for loading lean_deps.json (requires prior extraction)."""

    @pytest.fixture(scope="class")
    def deps(self):
        json_path = PROJECT_ROOT / "lean" / "lean_deps.json"
        if not json_path.exists():
            pytest.skip("lean/lean_deps.json not found — run extraction first")
        return load_lean_deps()

    def test_returns_list(self, deps):
        assert isinstance(deps, list)
        assert len(deps) > 1000

    def test_has_required_fields(self, deps):
        required = {'name', 'kind', 'module', 'type', 'axiom_deps_project', 'axiom_deps_core', 'structure_fields'}
        for d in deps[:10]:
            assert required.issubset(d.keys()), f"Missing fields in {d.get('name', '?')}: {required - set(d.keys())}"

    # ⚠️ REMOVED 2026-08-09: `test_axiom_classification` filtered
    # `[d for d in deps if d['kind'] == 'axiom']` and then asserted each result had
    # `kind == 'axiom'`. It recomputed the predicate it pinned and could not fail.

    def test_has_theorems(self, deps):
        theorems = [d for d in deps if d['kind'] == 'theorem']
        assert len(theorems) > 800

    def test_has_structures_with_fields(self, deps):
        structs = [d for d in deps if d['kind'] == 'structure']
        assert len(structs) > 50
        has_fields = any(len(s.get('structure_fields', [])) > 0 for s in structs)
        assert has_fields, "At least one structure should have fields"

    def test_has_definitions(self, deps):
        defs = [d for d in deps if d['kind'] == 'def']
        assert len(defs) > 100

    def test_has_instances(self, deps):
        instances = [d for d in deps if d['kind'] == 'instance']
        assert len(instances) > 10

    def test_axiom_deps_are_lists(self, deps):
        for d in deps[:50]:
            assert isinstance(d['axiom_deps_project'], list)
            assert isinstance(d['axiom_deps_core'], list)
