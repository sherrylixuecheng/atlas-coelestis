import json
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts"))
import audit_module_mapping


class AuditModuleMappingTests(unittest.TestCase):
    def test_distinguishes_imported_support_module_from_orphan(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "catalog").mkdir()
            (root / "Coelestis" / "Dir").mkdir(parents=True)
            (root / "catalog" / "01_Dir.toml").write_text(
                'direction = 1\n'
                '[[theory]]\n'
                'id = "QM-01"\n'
                'module = "Dir.Assembly"\n'
                'propositions = [{id = "QM-01.1", lean = "Coelestis.Dir.main_thm"}]\n',
                encoding="utf-8",
            )
            (root / "Coelestis" / "Dir" / "Assembly.lean").write_text(
                "import Coelestis.Dir.Support\n/-! Doc -/\n", encoding="utf-8"
            )
            (root / "Coelestis" / "Dir" / "Support.lean").write_text(
                "/-! Support helper -/\n", encoding="utf-8"
            )
            (root / "Coelestis" / "Dir" / "Orphan.lean").write_text(
                "/-! Unreferenced file -/\n", encoding="utf-8"
            )
            report = audit_module_mapping.audit(root, worktree=True)
            self.assertEqual(report["local_files"], 3)
            self.assertIn("Dir.main_thm", audit_module_mapping.catalogue_anchors(root)[1])
            self.assertEqual(report["without_catalogue_anchor"], ["Dir.Orphan", "Dir.Support"])
            self.assertEqual(report["unimported_orphans"], ["Dir.Orphan"])

    def test_resolves_declaration_owners_and_keeps_draft_evidence_separate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            files = {
                "catalog/01_Dir.toml": '''
[[theory]]
id = "QM-01"
module = "Dir.Assembly"
lean = ["Coelestis.Dir.target"]
draft_modules = ["Dir.Draft"]
''',
                "Coelestis.lean": "module\npublic import Coelestis.Dir.Assembly\n",
                "CoelestisStatements.lean": "import CoelestisStatements.Dir.Draft\n",
                "CoelestisTest.lean": "import CoelestisTest.Dir.Draft\n",
                "Coelestis/Dir/Assembly.lean": (
                    "module\n/-\nimport Coelestis.Dir.Draft\n-/\n"
                    "public import Coelestis.Dir.Target\n"
                ),
                "Coelestis/Dir/Target.lean": (
                    "import Coelestis.Dir.Support\nnamespace Coelestis.Dir\n"
                    "theorem target : True := trivial\nend Coelestis.Dir\n"
                ),
                "Coelestis/Dir/Support.lean": "",
                "Coelestis/Dir/Draft.lean": "",
                "CoelestisStatements/Dir/Draft.lean": "",
                "CoelestisTest/Dir/Draft.lean": "",
                "docs/proof-queue.local.md": (
                    "## Pending verification\n| QM-01 | [record](../build/comparison.json) |\n"
                ),
                "build/comparison.json": json.dumps({
                    "judgement": "accepted",
                    "sandboxed": False,
                    "report": {
                        "config": {"solution_module": "Coelestis.Dir.Draft", "theorem_names": ["draft"]},
                        "kernel_reports": {"Lean default": {"judgement": "success"}},
                        **{step: {"judgement": "success"} for step in audit_module_mapping.comparator.STEPS},
                    },
                }),
                "build/build-queue/pending.txt": "Dir/Draft | QM-01\n",
                "build/build-queue/results.txt": "11:00 Dir/Draft exit 0\n",
            }
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")

            report = audit_module_mapping.audit(root, worktree=True)
            rows = {row["module"]: row for row in report["unanchored_modules"]}
            self.assertEqual(list(rows), ["Dir.Draft", "Dir.Support"])
            self.assertEqual(report["unimported_orphans"], ["Dir.Draft"])
            self.assertEqual(rows["Dir.Support"]["reachable_from_aggregates"], ["Coelestis"])
            self.assertTrue(rows["Dir.Support"]["catalogue_import_support"])
            draft = rows["Dir.Draft"]
            self.assertTrue(draft["statement"])
            self.assertTrue(draft["test"])
            self.assertEqual(draft["direct_aggregate_imports"], ["CoelestisStatements", "CoelestisTest"])
            self.assertEqual(draft["draft_for"], ["QM-01"])
            self.assertEqual(draft["queue_mentions"], ["docs/proof-queue.local.md / Pending verification"])
            self.assertTrue(draft["legacy_build_queue_listed"])
            self.assertEqual(draft["historical_build_queue_exit"], 0)
            self.assertEqual(draft["linked_local_comparator_acceptances"], ["build/comparison.json"])
            self.assertEqual(draft["linux_receipt_dependency_for"], [])


if __name__ == "__main__":
    unittest.main()
