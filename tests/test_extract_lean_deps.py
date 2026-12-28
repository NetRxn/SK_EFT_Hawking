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
import sys
from pathlib import Path

import pytest

pytestmark = pytest.mark.slow

PROJECT_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROJECT_ROOT))
sys.path.insert(0, str(PROJECT_ROOT / "scripts"))

from scripts.extract_lean_deps import load_lean_deps, compute_lean_hash
from scripts import lean_dep_store as store
from scripts.lean_slots.state import heavy_lock, run_heavy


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
        with heavy_lock(), output.open("wb") as stream:
            result = run_heavy(
                ["lake", "env", sys.executable, "-c",
                 "import os, sys; os.chdir(sys.argv[1]); os.execvp('lean', ['lean', '--run', sys.argv[2]])",
                 str(tmp_path), str(extractor)],
                cwd=lean_root, stdout_file=stream, capture_output=True, timeout=1800,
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
    assert "json cache 0->" in warm_status
    assert filecmp.cmp(cold, warm, shallow=False)

    fully_warm, fully_warm_status = extract("warm-rendered.json")
    assert "json cache 0->" not in fully_warm_status
    assert filecmp.cmp(cold, fully_warm, shallow=False)


CACHES = (
    ".lean_immref_cache.json", ".lean_mathlib_closure_cache.json", ".lean_json_cache.json",
)
EXTRACTOR = Path("SKEFTHawking/ExtractDeps.lean")
TRAVERSAL = Path("SKEFTHawking/AxiomClosure.lean")
CONFIGURATION = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")


class SmallProject:
    """The real extractor over one small module, isolated from the repository's .olean path."""

    def __init__(self, path):
        self.path = path
        (path / "SKEFTHawking").mkdir()
        for name in (EXTRACTOR, TRAVERSAL, *CONFIGURATION):
            shutil.copyfile(PROJECT_ROOT / "lean" / name, path / name)
        self.env = dict(os.environ, LEAN_PATH=str(path))
        self.compile(TRAVERSAL)

    def lean(self, cwd, *args):
        with heavy_lock():
            result = run_heavy(
                ["lean", *map(str, args)], cwd=cwd, env=self.env,
                capture_output=True, timeout=120,
            )
        result.check_returncode()
        return result

    def compile(self, relative):
        self.lean(self.path, "-o", Path(relative).with_suffix(".olean"), relative)

    def build(self, module):
        (self.path / "SKEFTHawking.lean").write_text(module)
        self.compile("SKEFTHawking.lean")
        self.compile(EXTRACTOR)

    def extract(self, cwd=None):
        cwd = cwd or self.path
        run = self.lean(cwd, "--run", EXTRACTOR)
        rows = {row["name"]: row for row in json.loads(run.stdout)}
        saved = [json.loads((cwd / name).read_text()) for name in CACHES]
        assert len({(row["version"], row["pin"]) for row in saved}) == 1
        return run, rows, saved[0]["pin"]

    def cold_dir(self, name):
        directory = self.path / name
        (directory / "SKEFTHawking").mkdir(parents=True)
        for relative in (EXTRACTOR, *CONFIGURATION):
            shutil.copyfile(self.path / relative, directory / relative)
        return directory


@pytest.mark.parametrize("swap", ["producer", "same-pin-json-row"])
def test_persisted_cache_rejects_cross_producer_rows(tmp_path, swap):
    """Run the real extractor against a small compiled project with two traversal controls."""
    project = SmallProject(tmp_path)
    # The first edge changes its axiom closure. The second is a pure edge change.
    module = (
        "axiom cacheAxiom : True\n"
        "theorem cacheViaAxiom : True := cacheAxiom\n"
        "theorem cachePlain : True := True.intro\n"
        "theorem cacheSpare : True := True.intro\n"
        "theorem cacheViaPlain : True := cachePlain\n"
    )
    project.build(module)
    first, rows, old_pin = project.extract()
    assert "cacheAxiom" in rows["cacheViaAxiom"]["axiom_deps_project"]
    assert "cachePlain" in rows["cacheViaPlain"]["name_deps_project"]
    assert not rows["cacheViaPlain"]["axiom_deps_project"]
    old_render = json.loads((tmp_path / CACHES[-1]).read_text())
    same, _, _ = project.extract()
    assert same.stdout == first.stdout and "immref cache 0->" not in same.stderr

    original = (tmp_path / TRAVERSAL).read_text()
    prefix = "| some (.thmInfo v)    => ((v.type.getUsedConstantsAsSet.union v.value.getUsedConstantsAsSet).toArray, false)"
    assert original.count(prefix) == 1
    revised = (
        "| some (.thmInfo v) =>\n"
        "    let refs := (v.type.getUsedConstantsAsSet.union v.value.getUsedConstantsAsSet).toArray\n"
        "    (refs.filter (fun n => n != `cacheAxiom && n != `cachePlain), false)"
    )
    (tmp_path / TRAVERSAL).write_text(original.replace(prefix, revised))
    project.compile(TRAVERSAL)
    project.compile(EXTRACTOR)
    different, rows, new_pin = project.extract()
    assert old_pin != new_pin
    assert all(f"{cache} cache 0->" in different.stderr
               for cache in ("immref", "mathlib leaf", "json"))
    assert "cacheAxiom" not in rows["cacheViaAxiom"]["axiom_deps_project"]
    assert "cachePlain" not in rows["cacheViaPlain"]["name_deps_project"]
    assert not rows["cacheViaPlain"]["axiom_deps_project"]
    if swap == "same-pin-json-row":
        # Simulate an obsolete rendered row with the same producer identity.
        # The pure-edge case must miss the row key even with unchanged axioms.
        old_render["pin"] = new_pin
        (tmp_path / CACHES[-1]).write_text(json.dumps(old_render))
        different, _, _ = project.extract()
        assert "json cache 0->" not in different.stderr
    independent, _, _ = project.extract(project.cold_dir("independent"))
    assert different.stdout == independent.stdout

    # An ordinary proof edit still updates just the affected rows under the same pin.
    project.build(module.replace(":= cachePlain", ":= cacheSpare"))
    changed, rows, edited_pin = project.extract()
    assert edited_pin == new_pin
    assert rows["cacheViaPlain"]["name_deps_project"] == ["cacheSpare"]
    independent, _, _ = project.extract(project.cold_dir("edited"))
    assert changed.stdout == independent.stdout

    # A missing producer input admits neither reads nor writes of persisted rows.
    missing = project.cold_dir("missing")
    (missing / "lake-manifest.json").unlink()
    for name in CACHES:
        shutil.copyfile(tmp_path / name, missing / name)
    before = [(missing / name).read_bytes() for name in CACHES]
    without_pin = project.lean(missing, "--run", EXTRACTOR)
    assert without_pin.stdout == changed.stdout
    assert all(f"{cache} cache 0->" in without_pin.stderr
               for cache in ("immref", "mathlib leaf", "json"))
    assert before == [(missing / name).read_bytes() for name in CACHES]


def test_cached_records_follow_everything_they_display(tmp_path):
    """Edits that keep a declaration's name, and often its `Expr.hash`, must still reach its record."""
    # (record, field of the record that must change, text before, text after)
    edits = [
        ("Datum", "structure_fields", "real : Old → Nat", "real : New → Nat"),
        ("Parent", "structure_fields", "size : Nat", "size : Old"),
        ("Klass", "structure_fields", "op : α → Old", "op : α → New"),
        ("Box", "structure_fields", "structure Box", "class Box"),
        ("ownName", "type", "ownName (x : Nat) : x = x", "ownName (y : Nat) : y = y"),
        ("ownKind", "type", "ownKind (x : Nat)", "ownKind {x : Nat}"),
        ("applied", "type", "def apply (a : Nat) (b", "def apply {a : Nat} (b"),
        ("unfolded", "type", "def Op := (a : Nat) → Nat", "def Op := {a : Nat} → Nat"),
        ("dotted", "type", "def Point.twice", "@[pp_nodot] def Point.twice"),
        ("Colour", "name_deps_project", "| red", "| red | green"),
        ("retagged", "kind", "theorem retagged", "def retagged"),
        # `marker` moves from the statement to the proof. The displayed type stays the same.
        ("moved", "value_deps_project", "@hide marker = 0 := have _ := 0; Eq.refl (0 : Nat)",
         "@hide 0 = 0 := have _ := marker; Eq.refl (0 : Nat)"),
    ]
    module = """
def Old := Nat
def New := Nat
structure Parent where
  size : Nat
structure Datum extends Parent where
  real : Old → Nat
class Klass (α : Type) where
  op : α → Old
structure Box where
  item : Nat
theorem ownName (x : Nat) : x = x := rfl
theorem ownKind (x : Nat) : x = x := rfl
def apply (a : Nat) (b : Nat) : Nat := a + b
theorem applied : @apply 1 2 = 3 := rfl
def Op := (a : Nat) → Nat
axiom op : Op
theorem unfolded : @op 1 = @op 1 := rfl
structure Point where
  x : Nat
def Point.twice (p : Point) : Nat := p.x + p.x
theorem dotted (p : Point) : p.twice = p.twice := rfl
inductive Colour : Type where
  | red
theorem retagged : True := trivial
def marker : Nat := 0
def hide {_a : Nat} : Nat := 0
theorem moved : @hide marker = 0 := have _ := 0; Eq.refl (0 : Nat)
theorem unchanged : True := trivial
"""
    project = SmallProject(tmp_path)
    project.build(module)
    _, before, pin = project.extract()

    # Mark one cached record. The mark reaches the output only if that record is reused.
    cache = tmp_path / CACHES[-1]
    saved = json.loads(cache.read_text())
    marked = [row for row in saved["entries"] if row[0] == ["unchanged"]]
    assert len(marked) == 1
    original = marked[0][2]
    marked[0][2] = original.replace('"kind":"theorem"', '"kind":"reused"')
    assert marked[0][2] != original
    cache.write_text(json.dumps(saved))

    for _, _, old, new in edits:
        assert module.count(old) == 1, old
        module = module.replace(old, new)
    project.build(module)
    _, warm, edited_pin = project.extract()
    assert edited_pin == pin
    assert warm["unchanged"].pop("kind") == "reused"

    _, cold, _ = project.extract(project.cold_dir("cold"))
    assert cold["unchanged"].pop("kind") == "theorem"
    for name, field, *_ in edits:
        assert cold[name][field] != before[name][field], f"the edit no longer changes {name}.{field}"
    stale = [(name, field) for name, row in cold.items() for field in row
             if warm.get(name, {}).get(field) != row[field]]
    assert not stale
    assert list(warm) == list(cold)
    assert cold["moved"]["type"] == before["moved"]["type"]
    assert cold["moved"]["name_deps_project"] == before["moved"]["name_deps_project"]


def test_new_axiom_in_an_imported_repository_library_is_reported(tmp_path):
    """Only pinned packages may keep a cached axiom closure. NavierStokes is source in this repo."""
    project = SmallProject(tmp_path)
    library = tmp_path / "NavierStokes.lean"
    module = "import NavierStokes\ntheorem dependent : True := base\n"

    library.write_text("theorem base : True := trivial\n")
    project.compile(library.name)
    project.build(module)
    _, before, pin = project.extract()
    assert before["dependent"]["axiom_deps_core"] == []

    library.write_text("axiom added : True\ntheorem base : True := added\n")
    project.compile(library.name)
    project.build(module)
    _, warm, edited_pin = project.extract()
    assert edited_pin == pin
    assert warm["dependent"]["axiom_deps_core"] == ["added"]
    _, cold, _ = project.extract(project.cold_dir("cold"))
    assert warm == cold


def test_package_name_redeclared_in_the_repository_drops_the_cached_closure(tmp_path):
    project = SmallProject(tmp_path)
    package = tmp_path / "Package.lean"
    package.write_text("theorem base : True := trivial\n")
    project.compile(package.name)
    project.build("import Package\ntheorem dependent : True := base\n")
    _, before, pin = project.extract()
    assert before["dependent"]["axiom_deps_project"] == []

    project.build("axiom added : True\ntheorem base : True := added\n"
                  "theorem dependent : True := base\n")
    _, warm, edited_pin = project.extract()
    assert edited_pin == pin
    assert warm["dependent"]["axiom_deps_project"] == ["added"]
    _, cold, _ = project.extract(project.cold_dir("cold"))
    assert warm == cold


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
