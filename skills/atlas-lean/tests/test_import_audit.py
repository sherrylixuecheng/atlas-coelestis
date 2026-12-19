"""Run from the Atlas root with python3.11 -B."""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from audit_imports import scan


class ImportAudit(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.put("catalog/01_D.toml", '[[theory]]\nid="D-01"\ndraft_modules=["D.A","D.B"]')
        self.put("Coelestis/D/A.lean", "def alpha := 1")
        self.put("Coelestis/D/B.lean", "import Coelestis.D.A\ntheorem beta : alpha = 1 := rfl")

    def put(self, name, content):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)

    def test_roots_and_clients(self):
        self.put("Coelestis.lean", "import Coelestis.D.A\n" * 2 + "import Coelestis.D.B")
        self.put("CoelestisTest/D/A.lean", "import Coelestis.D.A")
        r = scan(self.root)
        self.assertEqual(r["duplicate"], [["Coelestis", "Coelestis.D.A", 2]])
        self.assertFalse(r["alternate_path"])
        self.assertEqual(len(r["split_review"]), 1)
        self.put("CoelestisTest/D/Other.lean", "import Coelestis.D.A")
        self.assertFalse(scan(self.root)["split_review"])

    def test_transitive(self):
        self.put("Coelestis/D/C.lean", 'import Coelestis.D.B\n/- /- beta -/ -/\ndef c := (alpha, "beta")')
        self.put("Coelestis/D/E.lean", "import Coelestis.D.C\nexample := beta")
        r = scan(self.root)
        self.assertIn(["Coelestis.D.C", "Coelestis.D.B", ["Coelestis.D.E"]], r["no_name_hit"])
        self.assertIn(["Coelestis.D.C", "Coelestis.D.B", "Coelestis.D.A", ["alpha"]], r["indirect_use"])
        self.assertFalse(r["split_review"])

    def test_statement_boundary(self):
        self.put("CoelestisStatements/D/C.lean", "import Coelestis.D.A\nimport Coelestis.D.B")
        r = scan(self.root)
        self.assertEqual([row[-1] for row in r["statement_boundary"]], [False, True])
        self.assertEqual(r["alternate_path"][0][2], ["Coelestis.D.B"])


if __name__ == "__main__":
    unittest.main()
