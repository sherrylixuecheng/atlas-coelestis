"""Check the vendor audit independently of a Lean installation."""
from pathlib import Path
import sys
import unittest
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_vendor_imports as audit
from check_vendor_imports import closure, target_modules


class VendorImports(unittest.TestCase):
    def test_closure_keeps_shared_dependencies_and_terminates(self):
        graph = {"A": {"B"}, "B": {"C"}, "C": {"B"}, "D": {"C"}, "Unused": set()}
        self.assertEqual(closure(graph, ["A", "D"]), {"A", "B", "C", "D"})

    def test_targets_distinguish_exact_imports_and_lake_globs(self):
        modules = dict.fromkeys(("X", "X.A", "XY", "Y", "Y.B", "Z", "Z.A", "Explicit", "Extra"))
        targets = [{"name": "X", "globs": ["X.+"]}, {"name": "Other", "globs": ["Y.*"]},
                   {"name": "Z"}, {"name": "Extra", "roots": ["Explicit"]}]
        self.assertEqual(target_modules(modules, targets), {"X.A", "Y", "Y.B", "Z", "Explicit"})

    def test_misplaced_docstring_and_surplus_files(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lakefile.toml").write_text('[[lean_lib]]\nname="A"\nsrcDir="vendor/L"\n')
            folder = root / "vendor/L"
            folder.mkdir(parents=True)
            a, b, entry = folder / "A.lean", folder / "B.lean", root / "CoelestisImports.lean"
            a.touch()
            b.touch()
            entry.write_text("import A\n/-! title -/\nimport B\n")
            parsed = {entry: ["A"], a: [], b: []}
            with (
                patch.object(audit, "ROOT", root),
                patch.object(audit, "site_files", return_value=set()) as site,
                patch.object(audit, "headers", return_value=parsed),
                patch.object(audit.catalog, "formalchem_registry", return_value={}),
                patch.object(audit.catalog, "imported_libraries", return_value={}),
                patch.object(audit.catalog, "load", return_value=[]),
                patch.object(audit, "linked_files", return_value={a}),
            ):
                with self.assertRaisesRegex(ValueError, "did not parse"):
                    audit.audit()
                entry.write_text("import A\n")
                with self.assertRaisesRegex(ValueError, "unreferenced"):
                    audit.audit()
                site.return_value = {b}
                audit.audit()
                site.return_value = set()
                parsed[a] = ["B"]
                audit.audit()
                parsed[entry].append("B")
                entry.write_text("import A\nimport B\n")
                with self.assertRaisesRegex(ValueError, "unnecessary roots"):
                    audit.audit()
                # A transitive import in another Lean environment cannot replace this one.
                separate = root / "CoelestisImports/Separate.lean"
                separate.parent.mkdir()
                separate.write_text("import B\n")
                parsed[separate] = ["B"]
                with self.assertRaisesRegex(ValueError, "Duplicate vendor imports"):
                    audit.audit()
                entry.write_text("import A\n")
                parsed[entry] = ["A"]
                audit.audit()
