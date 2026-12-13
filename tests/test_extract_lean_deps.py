"""Tests for scripts/extract_lean_deps.py — Lean declaration extraction wrapper.

Marked `slow`: `load_lean_deps()` invokes `lake env lean --run
SKEFTHawking/ExtractDeps.lean` whenever the cached hash is stale,
which is a 5-10 minute walk over the full Lean environment. Default
pytest skips this module; run with `-m slow` to include.
"""

import filecmp
import json
import os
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
from scripts import lean_dep_store as store


def test_persisted_cache_preserves_hygienic_dependencies(tmp_path):
    """Exercise the saved references without letting rendered JSON hide a lost edge."""
    lean_root = PROJECT_ROOT / "lean"
    extractor = Path("SKEFTHawking/ExtractDeps.lean")
    (tmp_path / extractor.parent).mkdir()
    for relative in (extractor, Path("lean-toolchain"), Path("lake-manifest.json"),
                     Path("lakefile.toml")):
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


@pytest.mark.parametrize("swap", ["producer", "same-pin-json-row"])
def test_persisted_cache_rejects_cross_producer_rows(tmp_path, swap):
    """Run the real extractor against a small compiled project with two traversal controls."""
    lean_root = PROJECT_ROOT / "lean"
    source = tmp_path / "SKEFTHawking"
    source.mkdir()
    extract_rel = Path("SKEFTHawking/ExtractDeps.lean")
    helper_rel = Path("SKEFTHawking/AxiomClosure.lean")
    for name in (extract_rel, helper_rel, "lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        shutil.copyfile(lean_root / name, tmp_path / name)
    # The first edge changes its axiom closure. The second is a pure edge change.
    root = tmp_path / "SKEFTHawking.lean"
    module = (
        "axiom cacheAxiom : True\n"
        "theorem cacheViaAxiom : True := cacheAxiom\n"
        "theorem cachePlain : True := True.intro\n"
        "theorem cacheSpare : True := True.intro\n"
        "theorem cacheViaPlain : True := cachePlain\n"
    )
    root.write_text(module)
    env = dict(os.environ, LEAN_PATH=str(tmp_path))
    # Isolate from the repository's .olean search path while using the same pinned Lean.
    def lean(cwd, *args):
        return subprocess.run(
            ["lean", *map(str, args)], cwd=cwd, env=env, check=True,
            capture_output=True, text=True, timeout=120,
        )

    def compile_module(relative):
        lean(tmp_path, "-o", Path(relative).with_suffix(".olean"), relative)

    caches = (
        ".lean_immref_cache.json", ".lean_mathlib_closure_cache.json",
        ".lean_typestr_cache.json", ".lean_json_cache.json",
    )

    def extract(cwd):
        run = lean(cwd, "--run", extract_rel)
        rows = {row["name"]: row for row in json.loads(run.stdout)}
        pin_fields = [json.loads((cwd / name).read_text()) for name in caches]
        assert len({(row["version"], row["pin"]) for row in pin_fields}) == 1
        return run, rows, pin_fields[0]["pin"]

    def cold_dir(name):
        directory = tmp_path / name
        (directory / "SKEFTHawking").mkdir(parents=True)
        for relative in (extract_rel, "lean-toolchain", "lake-manifest.json", "lakefile.toml"):
            shutil.copyfile(tmp_path / relative, directory / relative)
        return directory

    compile_module(root.name)
    compile_module(helper_rel)
    compile_module(extract_rel)
    first, rows, old_pin = extract(tmp_path)
    assert "cacheAxiom" in rows["cacheViaAxiom"]["axiom_deps_project"]
    assert "cachePlain" in rows["cacheViaPlain"]["name_deps_project"]
    assert not rows["cacheViaPlain"]["axiom_deps_project"]
    old_render = json.loads((tmp_path / caches[-1]).read_text())
    same, _, _ = extract(tmp_path)
    assert same.stdout == first.stdout and "immref cache 0->" not in same.stderr

    original = (tmp_path / helper_rel).read_text()
    prefix = "| some (.thmInfo v)    => ((v.type.getUsedConstantsAsSet.union v.value.getUsedConstantsAsSet).toArray, false)"
    assert original.count(prefix) == 1
    revised = (
        "| some (.thmInfo v) =>\n"
        "    let refs := (v.type.getUsedConstantsAsSet.union v.value.getUsedConstantsAsSet).toArray\n"
        "    (refs.filter (fun n => n != `cacheAxiom && n != `cachePlain), false)"
    )
    (tmp_path / helper_rel).write_text(original.replace(prefix, revised))
    compile_module(helper_rel)
    compile_module(extract_rel)
    different, rows, new_pin = extract(tmp_path)
    assert old_pin != new_pin
    assert all(f"{cache} cache 0->" in different.stderr
               for cache in ("immref", "mathlib leaf", "typestr", "json"))
    assert "cacheAxiom" not in rows["cacheViaAxiom"]["axiom_deps_project"]
    assert "cachePlain" not in rows["cacheViaPlain"]["name_deps_project"]
    assert not rows["cacheViaPlain"]["axiom_deps_project"]
    if swap == "same-pin-json-row":
        # Simulate an obsolete rendered row with the same producer identity.
        # The pure-edge case must miss the row key even with unchanged axioms.
        old_render["pin"] = new_pin
        (tmp_path / caches[-1]).write_text(json.dumps(old_render))
        different, _, _ = extract(tmp_path)
        assert "json cache 0->" not in different.stderr
    independent, _, _ = extract(cold_dir("independent"))
    assert different.stdout == independent.stdout

    # An ordinary proof edit still updates just the affected rows under the same pin.
    root.write_text(module.replace(":= cachePlain", ":= cacheSpare"))
    compile_module(root.name)
    compile_module(extract_rel)
    changed, rows, edited_pin = extract(tmp_path)
    assert edited_pin == new_pin
    assert rows["cacheViaPlain"]["name_deps_project"] == ["cacheSpare"]
    independent, _, _ = extract(cold_dir("edited"))
    assert changed.stdout == independent.stdout

    # A missing producer input admits neither reads nor writes of persisted rows.
    missing = cold_dir("missing")
    (missing / "lake-manifest.json").unlink()
    for name in caches:
        shutil.copyfile(tmp_path / name, missing / name)
    before = [(missing / name).read_bytes() for name in caches]
    without_pin = lean(missing, "--run", extract_rel)
    assert without_pin.stdout == changed.stdout
    assert all(f"{cache} cache 0->" in without_pin.stderr
               for cache in ("immref", "mathlib leaf", "typestr", "json"))
    assert before == [(missing / name).read_bytes() for name in caches]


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
        if not store.present(json_path):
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
