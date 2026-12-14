import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

import vendor_declaration_census as census


class VendorDeclarationCensus(unittest.TestCase):
    def test_unlinked_modules_respect_sources_without_propositions(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for file in ("Lib/A.lean", "Lib/B/C.lean", "FormalChem/D/E.lean",
                         "FormalChem/F.lean", "Lib/Empty.lean", "Lib/New.lean"):
                path = root / "vendor" / file
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            theories = [{"from": ["Lib:A#bound", "Lib:B", "FormalChem:dir", "FormalChem:file"]}]
            rows = [{"file": "vendor/Lib/New.lean", "kind": "theorem", "private": private}
                    for private in (True, False)]
            output = root / "modules.tsv"
            with patch.object(census, "ROOT", root), \
                 patch.object(census.catalog, "formalchem_registry",
                              return_value={"dir": "D", "file": "F.lean"}), \
                 patch.object(census.catalog, "imported_libraries",
                              return_value={"Lib": [root / "vendor/Lib"]}), \
                 patch.object(census.catalog, "load", return_value=[(None, {"theory": theories})]):
                census.write_unlinked_modules(output, rows)
            self.assertEqual(output.read_text().splitlines()[1:], [
                "Lib\tvendor/Lib/Empty.lean\t0\t0\t0",
                "Lib\tvendor/Lib/New.lean\t1\t0\t0"])

    def test_duplicate_short_name_uses_namespace(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Model.lean"
            path.write_text("namespace A\ntheorem bound : True := trivial\nend A\n"
                            "namespace B\ntheorem bound : True := trivial\nend B\n")
            locate = census.catalog.proposition_declaration_line
            self.assertEqual(locate(path, "B.bound"), 5)
            self.assertIsNone(locate(path, "C.bound"))

    def test_scan_tracks_namespace_and_named_declaration_kinds(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "vendor" / "lean_dft" / "Example.lean"
            path.parent.mkdir(parents=True)
            path.write_text("""-- theorem ignored : True := by sorry
/- outer comment
theorem hidden : True := by sorry
/- nested comment
theorem alsoHidden : True := by sorry
-/
-/
namespace Outer
section Helpers
namespace Inner
@[simp] protected theorem first : True := trivial
def second : Nat := 1
end Inner
lemma _root_.Outer.third : True := trivial
lemma Inner.fourth : True := trivial
end Helpers
end Outer
namespace Multi
namespace Part.Sub
theorem local : True := trivial
end Multi.Part.Sub
theorem rootAfterClose : True := trivial
noncomputable section NC
def inSection : Nat := 0
end NC
theorem afterSection : True := trivial
""")
            with patch.object(census, "ROOT", root):
                rows = list(census.scan_file(path, "lean_dft"))
            self.assertEqual([(r["kind"], r["name"]) for r in rows], [
                ("theorem", "Outer.Inner.first"), ("def", "Outer.Inner.second"),
                ("lemma", "Outer.third"), ("lemma", "Outer.Inner.fourth"),
                ("theorem", "Multi.Part.Sub.local"), ("theorem", "rootAfterClose"),
                ("def", "inSection"), ("theorem", "afterSection"),
            ])

    def test_reconciliation_uses_file_and_qualified_name(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            vendor = root / "vendor" / "lean_dft"
            vendor.mkdir(parents=True)
            path = vendor / "Example.lean"
            path.write_text("namespace N\ntheorem mapped : True := trivial\ntheorem free : True := trivial\nend N\n")
            catfile = root / "catalog" / "01_Test.toml"
            catfile.parent.mkdir()
            entry = {"id": "QM-01.1", "name": "Mapped", "lean": "N.mapped",
                     "source": "lean_dft:Example"}
            theory = {"id": "QM-01", "propositions": [entry]}
            (root / "catalog" / "refs").mkdir()
            with patch.object(census, "ROOT", root), \
                 patch.object(census.catalog, "ROOT", root), \
                 patch.object(census.catalog, "imported_libraries", return_value={"lean_dft": [vendor]}), \
                 patch.object(census.catalog, "formalchem_registry", return_value={}), \
                 patch.object(census.catalog, "load", return_value=[(catfile, {"theory": [theory]})]):
                rows, unmatched = census.reconcile()
            self.assertEqual([(r["name"], r["status"]) for r in rows], [
                ("N.mapped", "registered"), ("N.free", "unregistered"),
            ])
            self.assertEqual(unmatched, [])

    def test_duplicate_catalog_mappings_are_ambiguous(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            vendor = root / "vendor" / "lean_dft"
            vendor.mkdir(parents=True)
            path = vendor / "Example.lean"
            path.write_text("theorem mapped : True := trivial\n")
            catfile = root / "catalog" / "01_Test.toml"
            catfile.parent.mkdir()
            props = [{"id": f"QM-01.{n}", "name": "Mapped", "lean": "mapped",
                      "source": "lean_dft:Example"} for n in (1, 2)]
            theory = {"id": "QM-01", "propositions": props}
            (root / "catalog" / "refs").mkdir()
            with patch.object(census, "ROOT", root), \
                 patch.object(census.catalog, "ROOT", root), \
                 patch.object(census.catalog, "imported_libraries", return_value={"lean_dft": [vendor]}), \
                 patch.object(census.catalog, "formalchem_registry", return_value={}), \
                 patch.object(census.catalog, "load", return_value=[(catfile, {"theory": [theory]})]):
                rows, unmatched = census.reconcile()
            self.assertEqual(rows[0]["status"], "ambiguous")
            self.assertEqual(len(rows[0]["catalog"]), 2)
            self.assertEqual(unmatched, [])

    def test_additions_ignore_line_shifts_and_mark_new_files(self):
        rows = [{"file": "vendor/lib/" + file, "name": name, "kind": "theorem"}
                for file, name in [("A.lean", "N.old"), ("A.lean", "N.new"), ("B.lean", "other")]]
        replies = [b"abc\n", b"M\0vendor/lib/A.lean\0A\0vendor/lib/B.lean\0",
                   b"namespace N\ntheorem old : True := trivial\nend N\n"]
        with patch.object(census.subprocess, "check_output", side_effect=replies):
            census.mark_additions(rows, "HEAD")
        self.assertEqual([r["name"] for r in rows if r.get("added")], ["N.new", "other"])

    def test_private_theorem_retained_but_marked(self):
        rows = list(census.scan_file(Path("A.lean"), "L",
                    "@[simp] private theorem hidden : True := trivial\nlemma visible : True := trivial"))
        self.assertEqual([r["private"] for r in rows], [True, False])

    def test_queue_excludes_definitions_and_unrelated_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "queue.tsv"
            row = dict(library="L", file="vendor/L/A.lean", line=4, kind="lemma",
                       name="A.target", status="unregistered", same_file_theories=["DF-02"])
            rows = [row, dict(row, kind="def"), dict(row, private=True), dict(row, same_file_theories=[])]
            with patch.object(census, "reconcile", return_value=(rows, [])), patch("builtins.print"):
                census.main(["--out", str(path.with_suffix(".json")), "--queue", str(path)])
            self.assertEqual(path.read_text().splitlines()[1:],
                             ["L\tDF-02\tlemma\tA.target\tvendor/L/A.lean\t4\t"])

    def test_unmatched_catalog_record_is_reported(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            vendor = root / "vendor" / "lean_dft"
            vendor.mkdir(parents=True)
            path = vendor / "Example.lean"
            path.write_text("theorem present : True := trivial\n")
            catfile = root / "catalog" / "01_Test.toml"
            catfile.parent.mkdir()
            theory = {"id": "QM-01", "propositions": [
                {"id": "QM-01.9", "name": "Missing", "lean": "missing",
                 "source": "lean_dft:Example"}]}
            (root / "catalog" / "refs").mkdir()
            with patch.object(census, "ROOT", root), \
                 patch.object(census.catalog, "ROOT", root), \
                 patch.object(census.catalog, "imported_libraries", return_value={"lean_dft": [vendor]}), \
                 patch.object(census.catalog, "formalchem_registry", return_value={}), \
                 patch.object(census.catalog, "load", return_value=[(catfile, {"theory": [theory]})]):
                _, unmatched = census.reconcile()
            self.assertEqual([row["id"] for row in unmatched], ["QM-01.9"])


if __name__ == "__main__":
    unittest.main()
