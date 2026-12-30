"""Executable source-resolution regressions for the kernel no-go register."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import gen_kernel_nogos_module as g
from scripts import lean_dep_store


class ResolverTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.lean = Path(self.tmp.name) / "lean"
        self.src = self.lean / "SKEFTHawking"
        self.src.mkdir(parents=True)
        self.out = self.src / "KernelNoGos.lean"
        self.stack = patch.multiple(g, LEAN=self.lean, LEAN_SRC=self.src, OUT=self.out)
        self.stack.start()
        self.addCleanup(self.stack.stop)

    def put(self, name, body):
        path = self.src / (name + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body)
        return path

    def test_dotted_nested_and_mismatching_filename(self):
        self.put("Owner/NotNamespace", """namespace A.B
section LocalProof
namespace C
@[simp]
protected theorem Cell.symm.{u} : True := trivial
end C
end LocalProof
end B
theorem after : True := trivial
end A
""")
        resolved = g._resolve_declarations({"A.B.C.Cell.symm", "A.after"})
        self.assertEqual({d.module for d in resolved.values()}, {"SKEFTHawking.Owner.NotNamespace"})
        self.assertEqual(resolved["A.B.C.Cell.symm"].kind, "theorem")

    def test_homonyms_file_order_and_no_spurious_imports(self):
        body = """namespace A
namespace B
noncomputable def Cell.transport : Nat := 1
end A.B
"""
        wanted = "A.B.Cell.transport"
        registry = {"fork": {"false_statement": "The claim is false.",
                             "backing_theorems": [wanted]}}
        self.put("AAA", "namespace Wrong\ndef transport : Nat := 0\nend Wrong\n")
        self.put("ZZZ", body)
        self.put("Middle", "namespace Wrong\ndef Cell.transport : Nat := 2\nend Wrong\n")
        with patch.object(g, "KERNEL_NOGO_REGISTRY", registry):
            first = g.render()
        self.assertIn("import SKEFTHawking.ZZZ\n", first)
        self.assertNotIn("import SKEFTHawking.AAA", first)
        self.assertNotIn("import SKEFTHawking.Middle", first)
        self.assertIn("Backing construction (not a standalone refutation)", first)
        self.assertIn("alias nogo_transport := A.B.Cell.transport", first)
        (self.src / "AAA.lean").rename(self.src / "ZZZZ.lean")
        with patch.object(g, "KERNEL_NOGO_REGISTRY", registry):
            self.assertEqual(first, g.render())

    def test_root_private_comments_strings_and_generated_fence(self):
        self.put("Owner", """namespace Other
/- nested /- comment -/
theorem _root_.A.witness : True := trivial
-/
-- theorem _root_.A.witness : True := trivial
private theorem _root_.A.witness : True := trivial
def text := r#"theorem _root_.A.witness : True := trivial"#
def ch := '"'
-- A command quotation is not an actual declaration.
def quoted := `(command|
  theorem _root_.A.witness : True := trivial)
theorem _root_.A.witness : True := trivial
end Other
""")
        self.out.write_text("theorem _root_.A.witness : True := trivial\n")
        self.assertEqual(g._resolve_declarations({"A.witness"})["A.witness"].module,
                         "SKEFTHawking.Owner")

    def test_missing_ambiguous_and_fail_closed_cli(self):
        wanted = "A.Node.symm"
        registry = {"f": {"false_statement": "False.", "backing_theorems": [wanted]}}
        self.put("AAA", "namespace Other\ntheorem symm : True := trivial\nend Other\n")
        self.out.write_text("previous complete fence\n")
        with patch.object(g, "KERNEL_NOGO_REGISTRY", registry):
            for command in ([], ["--check"]):
                self.assertEqual(g.main(command), 1)
                self.assertEqual(self.out.read_text(), "previous complete fence\n")
            self.put("Owner", "namespace A\ntheorem Node.symm : True := trivial\nend A\n")
            self.put("Second", "namespace A.Node\ntheorem symm : True := trivial\nend A.Node\n")
            with self.assertRaisesRegex(g.ResolutionError, r"ambiguous.*Owner.*Second"):
                g.render()
            self.assertEqual(g.main([]), 1)
            self.assertEqual(self.out.read_text(), "previous complete fence\n")

    def test_module_visibility_and_unsupported_scope(self):
        for header in ("module", "  module", "/- leading comment -/ module", "module import Mathlib"):
            with self.subTest(header=header):
                self.put("Private", header + "\nnamespace A\ntheorem witness : True := trivial\nend A\n")
                with self.assertRaisesRegex(g.ResolutionError, "not found"):
                    g._resolve_declarations({"A.witness"})
        self.put("Public", "module\nnamespace A\npublic section\ntheorem witness : True := trivial\nend\nend A\n")
        self.assertEqual(g._resolve_declarations({"A.witness"})["A.witness"].module,
                         "SKEFTHawking.Public")
        self.put("Unsupported", "namespace A -- comment\nset_option maxHeartbeats 0 in theorem witness : True := trivial\nend A\n")
        with self.assertRaisesRegex(g.ResolutionError, "unsupported potential backing"):
            g._resolve_declarations({"A.witness"})
        (self.src / "Unsupported.lean").unlink()
        self.put("Weak", "namespace A\nwith_weak_namespace X\ntheorem witness : True := trivial\nend A\n")
        with self.assertRaisesRegex(g.ResolutionError, "unsupported temporary namespace"):
            g._resolve_declarations({"A.witness"})

    def test_unsupported_layout_cannot_imply_public_ownership(self):
        for body in (
            "import Init namespace Wrong\ntheorem A.witness : True := trivial\n",
            "namespace A\n#check Nat end A\ntheorem witness : True := trivial\n",
            "namespace A\nset_option maxHeartbeats 0 in private\n"
            "theorem witness : True := trivial\nend A\n",
            "def «text\ntheorem A.witness : True := trivial\nmore» := 0\n",
        ):
            with self.subTest(body=body):
                self.put("Unsupported", body)
                with self.assertRaisesRegex(g.ResolutionError, "unsupported"):
                    g._resolve_declarations({"A.witness"})

    def test_strict_implicit_binder_does_not_hide_a_duplicate(self):
        self.put("Owner", "theorem A.witness : True := trivial\n")
        self.put("Second", "namespace A\ntheorem witness⦃n : Nat⦄ : n = n := rfl\n")
        with self.assertRaisesRegex(g.ResolutionError, "ambiguous"):
            g._resolve_declarations({"A.witness"})

    def test_exit_tail_is_not_a_source_owner(self):
        self.put("Stopped", "namespace A\n#exit\ntheorem witness : True := trivial\nend A\n")
        with self.assertRaisesRegex(g.ResolutionError, "not found"):
            g._resolve_declarations({"A.witness"})
        self.put("Actual", "namespace A\ntheorem witness : True := trivial\n#exit\ntheorem witness : True := trivial\n")
        # Both a duplicate-looking tail and a stopped homonym are ignored.
        self.assertEqual(g._resolve_declarations({"A.witness"})["A.witness"].module,
                         "SKEFTHawking.Actual")

    def test_unreadable_and_unterminated_fail_closed(self):
        bad = self.put("Unreadable", "namespace A\ntheorem witness : True := trivial\nend A\n")
        original = Path.read_text
        def read(path, *args, **kwargs):
            if path == bad:
                raise PermissionError("test denial")
            return original(path, *args, **kwargs)
        with patch.object(Path, "read_text", read):
            with self.assertRaises(PermissionError):
                g._resolve_declarations({"A.witness"})
        bad.write_text("/- theorem A.witness : True := trivial")
        with self.assertRaisesRegex(g.ResolutionError, "unterminated block"):
            g._resolve_declarations({"A.witness"})


class RegistryCorpusTests(unittest.TestCase):
    def test_exact_real_owners_and_imports(self):
        # Compare independent compiled snapshot owners in the pinned corpus,
        # not a suffix matcher. The resolver itself never reads this snapshot.
        names = {t for e in g.KERNEL_NOGO_REGISTRY.values()
                 for t in e.get("backing_theorems", [])}
        resolved = g._resolve_declarations(names)
        graph = {d["name"]: d["module"] for d in lean_dep_store.read(g.LEAN / "lean_deps.json")
                 if d["name"] in names}
        self.assertEqual({n: d.module for n, d in resolved.items()}, graph)
        for name in ("SKEFTHawking.T2BordismGluing.IsT2DataBordant.symm",
                     "SKEFTHawking.T2BordismGluing.IsT2DataBordant.refl"):
            self.assertEqual(resolved[name].module, "SKEFTHawking.T2BordismGluing")
        transport = "SKEFTHawking.PinPlusCharPairFlipGate.CharPairBorRealized.transport"
        self.assertEqual(resolved[transport].module, "SKEFTHawking.PinPlusCharPairFlipGate")
        self.assertEqual(resolved[transport].kind, "def")
        # Render from the same validated resolution map; also test the actual
        # generated file's complete direct import set and all backing aliases.
        with patch.object(g, "_resolve_declarations", return_value=resolved):
            rendered = g.render()
        self.assertEqual(rendered, g.OUT.read_text())
        imports = {line.split()[1] for line in rendered.splitlines() if line.startswith("import ")}
        self.assertEqual(imports, set(graph.values()))
        self.assertNotIn("SKEFTHawking.SymTFTAudit.DrinfeldCenter", imports)
        self.assertNotIn("SKEFTHawking.BordismGroup", imports)
        aliases = [line.split(" := ", 1)[1] for line in rendered.splitlines() if line.startswith("alias ")]
        self.assertEqual(aliases, [t for e in g.KERNEL_NOGO_REGISTRY.values()
                                   for t in e.get("backing_theorems", [])])


if __name__ == "__main__":
    unittest.main()
