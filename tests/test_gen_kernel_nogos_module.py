"""Regression controls for the exact module association in KernelNoGos."""
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import gen_kernel_nogos_module as gen  # noqa: E402

THEOREM = "SKEFTHawking.Z.Thing.symm"
MODULE = "SKEFTHawking.Z"


def _fixture(tmp_path, monkeypatch):
    lean = tmp_path / "lean"
    source = lean / "SKEFTHawking"
    source.mkdir(parents=True)
    # The real declaration is qualified, not a standalone short-name line.
    (source / "Z.lean").write_text("theorem Thing.symm : True := trivial\n")
    monkeypatch.setattr(gen, "ROOT", tmp_path)
    monkeypatch.setattr(gen, "LEAN", lean)
    monkeypatch.setattr(gen, "OUT", source / "KernelNoGos.lean")
    monkeypatch.setattr(gen, "KERNEL_NOGO_REGISTRY",
                        {"fork": {"backing_theorems": [THEOREM]}})
    monkeypatch.setattr(gen, "KERNEL_NOGO_BACKING_MODULES", ((THEOREM, MODULE),))
    return source


def test_exact_import_and_cli_duplicate_tail_mutation(tmp_path, monkeypatch):
    source = _fixture(tmp_path, monkeypatch)
    assert gen.main([]) == 0
    baseline = gen.OUT.read_text()
    assert f"import {MODULE}\n" in baseline
    assert f"alias nogo_symm := {THEOREM}\n" in baseline
    # This would have replaced the original source with an earlier sorted hit.
    (source / "A.lean").write_text("theorem symm : True := trivial\n")
    assert gen.main(["--check"]) == 0
    assert gen.OUT.read_text() == baseline
    assert "import SKEFTHawking.A\n" not in baseline


def test_new_explicit_association_before_graph_extraction(tmp_path, monkeypatch):
    source = _fixture(tmp_path, monkeypatch)
    new = "SKEFTHawking.Nested.other"
    (source / "New.lean").write_text("theorem Nested.other : True := trivial\n")
    gen.KERNEL_NOGO_REGISTRY["fork"]["backing_theorems"].append(new)
    assert gen.main([]) == 1
    assert not gen.OUT.exists()
    monkeypatch.setattr(gen, "KERNEL_NOGO_BACKING_MODULES",
                        ((THEOREM, MODULE), (new, "SKEFTHawking.New")))
    assert gen.main([]) == 0
    assert "import SKEFTHawking.New\n" in gen.OUT.read_text()
    assert f"alias nogo_other := {new}\n" in gen.OUT.read_text()


@pytest.mark.parametrize("associations", [
    (),
    ((THEOREM, MODULE), (THEOREM, MODULE)),
    ((THEOREM, MODULE), (THEOREM, "SKEFTHawking.A")),
    ((THEOREM, "SKEFTHawking.Missing"),),
    ((THEOREM, "../outside"),),
    ((THEOREM, MODULE), ("SKEFTHawking.Removed", MODULE)),
])
def test_bad_mapping_never_writes_or_passes_check(tmp_path, monkeypatch, associations):
    _fixture(tmp_path, monkeypatch)
    assert gen.main([]) == 0
    before = gen.OUT.read_text()
    monkeypatch.setattr(gen, "KERNEL_NOGO_BACKING_MODULES", associations)
    assert gen.main([]) == 1
    assert gen.main(["--check"]) == 1
    assert gen.OUT.read_text() == before


def test_same_backing_across_forks_is_allowed_but_not_within_one(tmp_path, monkeypatch):
    _fixture(tmp_path, monkeypatch)
    gen.KERNEL_NOGO_REGISTRY["second"] = {"backing_theorems": [THEOREM]}
    assert gen.main([]) == 0
    assert f"alias nogo_symm_2 := {THEOREM}\n" in gen.OUT.read_text()
    gen.KERNEL_NOGO_REGISTRY["fork"]["backing_theorems"].append(THEOREM)
    assert gen.main(["--check"]) == 1


def test_live_registry_all_aliases_and_exact_imports():
    rendered = gen.render()
    assert rendered == gen.OUT.read_text(encoding="utf-8")
    expected = [n for e in gen.KERNEL_NOGO_REGISTRY.values() for n in e["backing_theorems"]]
    assert [line.split(" := ", 1)[1] for line in rendered.splitlines()
            if line.startswith("alias ")] == expected
    assert sorted(line[7:] for line in rendered.splitlines() if line.startswith("import ")) == sorted(
        set(dict(gen.KERNEL_NOGO_BACKING_MODULES).values()))
    assert "UNRESOLVED backing" not in rendered
    assert dict(gen.KERNEL_NOGO_BACKING_MODULES)[
        "SKEFTHawking.T2BordismGluing.IsT2DataBordant.symm"] == "SKEFTHawking.T2BordismGluing"
