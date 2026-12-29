import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import sys
from pathlib import Path as _Path
sys.path.insert(0, str(_Path(__file__).resolve().parents[1] / 'scripts'))

import check_catalog
import export_sky
import graph


class PropositionSources(unittest.TestCase):
    def test_port_credit_is_file_specific(self):
        with patch.dict(export_sky.FIXES, {"Lib/A.lean": "GPT-6.2 Sol medium"}, clear=True):
            self.assertEqual(export_sky.fix_credit("Lib", "A.lean"), {"fixed_by": "GPT-6.2 Sol medium"})
            self.assertEqual(export_sky.fix_credit("Lib", "B.lean"), {})
            self.assertEqual(export_sky.fix_credit("Other", "A.lean", "modified"), {"fixed_by": "unknown"})
            with self.assertRaises(ValueError):
                export_sky.fix_credit("Lib", "A.lean", "unchanged")

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.sources = {"testlib": [self.root]}
        self.directory = self.root / "Group"
        self.directory.mkdir()
        self.lean_file = self.directory / "Theorems.lean"
        self.lean_file.write_text(
            "theorem law : True := trivial\n"
            "theorem Scope.law : True := trivial\n"
            "  lemma _root_.Outside.answer: True := trivial\n"
        )

    def test_module_and_directory_sources(self):
        locate = check_catalog.proposition_source_file
        self.assertEqual(locate(self.sources, None, "testlib", "Group.Theorems"), self.lean_file)
        self.assertIsNone(locate(self.sources, None, "testlib", "Group"))
        self.assertEqual(
            locate(self.sources, None, "testlib", "Group", "Group/Theorems.lean"), self.lean_file
        )
        # A library may have both Group.lean and a Group/ directory.
        (self.root / "Group.lean").touch()
        self.assertEqual(
            locate(self.sources, None, "testlib", "Group", "Group/Theorems.lean"), self.lean_file
        )
        registry = check_catalog.Registry({"registry-id": "Group"})
        registry.folder = self.root
        self.assertEqual(
            locate({}, registry, "FormalChem", "registry-id", "Group/Theorems.lean"), self.lean_file
        )

    def test_file_must_be_inside_source_directory(self):
        outsider = self.root / "GroupAnother.lean"
        outsider.touch()
        (self.directory / "Escapes.lean").symlink_to(outsider)
        for path in ("GroupAnother.lean", "Group/Escapes.lean", "Group/../GroupAnother.lean",
                     "Group//Theorems.lean", self.lean_file.as_posix(), "Group\\Theorems.lean"):
            with self.subTest(path=path):
                self.assertIsNone(
                    check_catalog.proposition_source_file(self.sources, None, "testlib", "Group", path)
                )

    def test_source_line_prefers_dotted_declaration(self):
        line = check_catalog.proposition_declaration_line
        self.assertEqual(line(self.lean_file, "Library.Scope.law"), 2)
        self.assertEqual(line(self.lean_file, "Library.Scope.law", "law"), 1)
        self.assertIsNone(line(self.lean_file, "Library.Scope.law", "Other.law"))
        self.assertEqual(line(self.lean_file, "Outside.answer"), 3)
        self.assertIsNone(line(self.lean_file, "Library.unknown"))

    def test_statement_only_definition(self):
        self.lean_file.write_text("def Claim : Prop := True\ndef Count : Nat := 1\n")
        prop = {"id": "PS-01.1", "name": "Claim", "lean": "Lib.Claim",
                "source": "testlib:Group.Theorems", "kind": "statement"}
        theory = {"id": "PS-01", "status": "imported-statement",
                  "from": [prop["source"]], "propositions": [prop]}

        def errors():
            return check_catalog.check_propositions(theory, "fixture", self.sources, None)

        self.assertEqual(errors(), [])
        theory["status"] = "imported"
        self.assertTrue(errors())
        theory["status"] = "imported-statement"
        for kind in ("theorem", "unchecked", None):
            prop["kind"] = kind
            self.assertTrue(errors())
        prop.update(kind="statement", lean="Lib.Count")
        self.assertTrue(errors())
        prop.pop("kind")
        prop["lean"] = "Lib.Claim"
        self.assertTrue(errors())

    def test_active_and_retired_schema(self):
        source = "testlib:Group"
        active = {"id": "QM-01.2", "name": "Law", "lean": "Scope.law", "source": source,
                  "file": "Group/Theorems.lean", "reviewed": "A Researcher 2024-02-29"}
        retired = {"id": "QM-01.1", "retired": True, "note": "Duplicate"}
        theory = {"id": "QM-01", "from": [source], "propositions": [active, retired]}
        check = check_catalog.check_propositions
        active.update(name_zh="定律", role="step")
        self.assertEqual(check(theory, "fixture", self.sources, None), [])
        active["role"] = "support"
        self.assertEqual(check(theory, "fixture", self.sources, None), [])
        active.update(name_zh=" ", role="unknown")
        active["reviewed"] = "A Researcher 2025-02-29"
        active["unexpected"] = "value"
        retired["note"] = " "
        errors = check(theory, "fixture", self.sources, None)
        self.assertTrue(any("name_zh must be" in error for error in errors))
        self.assertTrue(any("role must be" in error for error in errors))
        self.assertTrue(any("reviewed must be" in error for error in errors))
        self.assertTrue(any("unknown proposition fields" in error for error in errors))
        self.assertTrue(any("nonempty note" in error for error in errors))

    def test_local_declaration_lookup_matches_export(self):
        for base in ("Coelestis", "CoelestisStatements"):
            module = self.root / base / "Quantum" / "Test.lean"
            module.parent.mkdir(parents=True)
            module.write_text("namespace Namespace\n  protected lemma Scope.law : True := trivial\n")
        theory = {"id": "QM-01", "status": "proved", "module": "Quantum.Test",
                  "lean": ["Namespace.Scope.law"]}
        with patch.object(check_catalog, "ROOT", self.root), patch.object(export_sky, "ROOT", self.root):
            self.assertEqual(check_catalog.check_proved("fixture", theory), [])
            self.assertEqual(export_sky.source_links(theory, {}, {})[0]["line"], 2)
            theory["lean"] = ["Namespace.Scope.missing"]
            self.assertTrue(check_catalog.check_proved("fixture", theory))
            with self.assertRaisesRegex(ValueError, "Cannot locate"):
                export_sky.source_links(theory, {}, {})

    def test_assembly_links_preserve_source_indices_and_roles(self):
        for tree in ("Coelestis", "CoelestisStatements"):
            folder = self.root / tree
            folder.mkdir()
            (folder / "Assembly.lean").write_text(
                f"import {tree}.Leaf\ntheorem main : True := trivial\nlemma helper : True := trivial\n")
            (folder / "Leaf.lean").write_text("theorem first : True := trivial\n")
        theory = {"status": "proved", "module": "Assembly", "lean": ["first", "main", "helper"],
                  "propositions": [{"id": "QM-01.1", "lean": "first"},
                                   {"id": "QM-01.2", "lean": "main", "name_zh": "结论"},
                                   {"id": "QM-01.3", "lean": "helper", "role": "step"}]}
        with patch.object(check_catalog, "ROOT", self.root), patch.object(export_sky, "ROOT", self.root):
            sources = export_sky.source_links(theory, {}, {})
            sources.append({"name": "existing", "url": "https://example.org"})
            links = export_sky.proposition_links(theory, {}, {}, sources)
        self.assertEqual([link.get("sourceIndex", 0) for link in links], [0, 2, 2])
        self.assertEqual(len(sources), 3)
        self.assertTrue(sources[2]["component"])
        self.assertEqual(links[1]["name_zh"], "结论")
        self.assertEqual(links[2]["role"], "step")
        for link in links:
            source = sources[link.get("sourceIndex", 0)]
            self.assertIn(link["lean"], source["text"].splitlines()[link["line"] - 1])

    def test_imported_local_declaration(self):
        theory = {"status": "proved", "module": "Assembly", "lean": ["Scope.law"],
                  "propositions": [{"id": "QM-01.1", "lean": "Scope.law"}]}
        for tree in ("Coelestis", "CoelestisStatements"):
            folder = self.root / tree
            folder.mkdir()
            (folder / "Assembly.lean").write_text(f"import {tree}.Middle\n")
            (folder / "Middle.lean").write_text(f"import {tree}.Leaf\n")
            (folder / "Leaf.lean").write_text("namespace Scope\nlemma law : True := trivial\n")
            (folder / "Other.lean").write_text("namespace Other\nlemma law : True := trivial\n")
        with patch.object(check_catalog, "ROOT", self.root), patch.object(export_sky, "ROOT", self.root):
            self.assertEqual(check_catalog.check_proved("fixture", theory), [])
            link = export_sky.proposition_links(theory, {}, {})[0]
            self.assertEqual((link["file"], link["line"]), ("Coelestis/Leaf.lean", 2))
            source = export_sky.source_links(theory, {}, {})[0]
            self.assertEqual((source["name"], source["line"]), ("Coelestis/Leaf.lean", 2))
            self.assertIn("lemma law", source["text"])
            self.assertEqual(check_catalog.local_declaration(theory, "Other.law", "Coelestis"), (None, None))
            leaf = self.root / "Coelestis/Leaf.lean"
            other = self.root / "Coelestis/Other.lean"
            other.write_text("namespace Scope\nlemma law : True := trivial\n")
            assembly = self.root / "Coelestis/Assembly.lean"
            assembly.write_text("import Coelestis.Middle\nimport Coelestis.Other\n")
            self.assertTrue(check_catalog.check_proved("fixture", theory))
            other.write_text("namespace Other\nlemma law : True := trivial\n")
            self.assertEqual(check_catalog.check_proved("fixture", theory), [])
            leaf.write_text("namespace Scope\nprivate lemma law : True := trivial\n")
            self.assertTrue(check_catalog.check_proved("fixture", theory))
            leaf.write_text("namespace Scope\nlemma law : True := trivial\n")
            (self.root / "CoelestisStatements/Leaf.lean").unlink()
            self.assertTrue(check_catalog.check_proved("fixture", theory))

    def test_partial_mapping_for_proved_theory(self):
        local = self.root / "Coelestis" / "Quantum"
        local.mkdir(parents=True)
        (local / "Test.lean").write_text("namespace Quantum\ntheorem law : True := trivial\n")
        twin = self.root / "CoelestisStatements" / "Quantum"
        twin.mkdir(parents=True)
        (twin / "Test.lean").write_text("namespace Quantum\ntheorem law : True := sorry\n")
        theory = {"id": "QM-01", "status": "proved", "module": "Quantum.Test",
                  "lean": ["Quantum.law", "Quantum.second"],
                  "propositions": [{"id": "QM-01.1", "name": "Law", "lean": "Quantum.law"}]}
        with patch.object(check_catalog, "ROOT", self.root):
            self.assertEqual(check_catalog.check_propositions(theory, "fixture", {}, None), [])


class PropositionDependencies(unittest.TestCase):
    def test_valid_dependencies_do_not_change_theory_graph(self):
        theories = {
            "QM-01": {"propositions": [{"id": "QM-01.1"}]},
            "QM-02": {"depends": ["QM-01"], "propositions": [
                {"id": "QM-02.1", "depends": ["QM-01.1"]},
                {"id": "QM-02.2", "depends": ["QM-02.1"]},
            ]},
        }
        self.assertEqual(graph.check_proposition_links(theories), [])
        self.assertEqual(graph.edges(theories), [("QM-02", "depends", "QM-01")])

    def test_invalid_dependencies_and_cycle(self):
        theories = {
            "QM-01": {"propositions": [
                {"id": "QM-01.1", "depends": ["QM-02.1", "QM-02.1", "QM-01.1", "QM-01.2",
                                              "QM-02.9", "QM-02", {"id": "QM-02.1"}]},
                {"id": "QM-01.2", "retired": True},
            ]},
            "QM-02": {"propositions": [
                {"id": "QM-02.1", "depends": ["QM-01.1"]},
                {"id": "QM-02.2", "depends": "QM-02.1"},
            ]},
        }
        errors = graph.check_proposition_links(theories)
        self.assertEqual(len(errors), 8)
        for message in ("duplicate proposition dependency", "links to itself", "retired proposition QM-01.2",
                        "unknown proposition QM-02.9", "invalid proposition dependency 'QM-02'",
                        "invalid proposition dependency {", "depends must be a list",
                        "proposition dependency cycle: QM-01.1 -> QM-02.1 -> QM-01.1"):
            with self.subTest(message=message):
                self.assertTrue(any(message in error for error in errors))


if __name__ == "__main__":
    unittest.main()
