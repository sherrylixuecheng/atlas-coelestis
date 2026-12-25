"""The comparator-contract lint flags proof-only defs, embedded sorry proofs and shared private helpers."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1] / "skills" / "atlas-lean" / "scripts"
sys.path.insert(0, str(SCRIPTS))
from contract_lint import lint_text

BAD_PROOF = """\
import Mathlib
/-! Docstring mentioning `def ghost` and `sorry`. -/
namespace Coelestis.D

private noncomputable def helper (x : ℝ) : ℝ := x + 1

private def affS (x : ℝ) : ℝ := 2 * x

theorem bump_pos (x : ℝ) (hPos : 0 < x) : 0 < x + 1 := by linarith

noncomputable def contract (x : ℝ) (hPos : 0 < x) : {y : ℝ // 0 < y} :=
  ⟨x + 1, bump_pos x hPos⟩

def scaled (x : ℝ) : ℝ := affS x

theorem contract_val (x : ℝ) (hPos : 0 < x) : (contract x hPos).1 = x + 1 := rfl

end Coelestis.D
"""

BAD_STMT = """\
import Mathlib
namespace Coelestis.D

private def affS (x : ℝ) : ℝ := 2 * x

theorem bump_pos (x : ℝ) (hPos : 0 < x) : 0 < x + 1 := by sorry

noncomputable def contract (x : ℝ) (hPos : 0 < x) : {y : ℝ // 0 < y} :=
  ⟨x + 1, bump_pos x hPos⟩

def scaled (x : ℝ) : ℝ := affS x

theorem contract_val (x : ℝ) (hPos : 0 < x) : (contract x hPos).1 = x + 1 := by sorry

end Coelestis.D
"""

# The standard fixes: proof-only def after the last contract def, helper public, no embedded proof.
GOOD_PROOF = """\
import CoelestisShared.D.Bump
namespace Coelestis.D

def affS (x : ℝ) : ℝ := 2 * x

def scaled (x : ℝ) : ℝ := affS x

theorem scaled_val (x : ℝ) : scaled x = 2 * x := rfl

private noncomputable def helper (x : ℝ) : ℝ := x + 1

private lemma helper_val (x : ℝ) : helper x = x + 1 := rfl

end Coelestis.D
"""

GOOD_STMT = """\
import CoelestisShared.D.Bump
namespace Coelestis.D

def affS (x : ℝ) : ℝ := 2 * x

def scaled (x : ℝ) : ℝ := affS x

theorem scaled_val (x : ℝ) : scaled x = 2 * x := by sorry

end Coelestis.D
"""


class ContractLintTests(unittest.TestCase):
    def test_bad_pair(self):
        found = lint_text(BAD_PROOF, BAD_STMT)
        codes = sorted(code for _, _, code, _ in found)
        self.assertEqual(codes, ["a", "b", "c"], found)
        messages = {code: msg for _, _, code, msg in found}
        self.assertIn("Coelestis.D.helper", messages["a"])
        self.assertIn("Coelestis.D.bump_pos", messages["b"])
        self.assertIn("Coelestis.D.affS", messages["c"])

    def test_anonymous_instance(self):
        anon = "namespace Coelestis.D\nlocal instance (priority := 50) : Inhabited ℕ := ⟨0⟩\nscoped instance\n    : Nonempty ℕ := ⟨0⟩\n"
        named = "namespace Coelestis.D\nlocal instance natInhabited_d : Inhabited ℕ := ⟨0⟩\n"
        tail = "def k : ℕ := default\ninstance late : Nonempty ℕ := ⟨0⟩\nend Coelestis.D\n"
        found = lint_text(anon + tail, anon + tail)
        self.assertEqual([(line, code) for _, line, code, _ in found], [(2, "d"), (3, "d")], found)
        self.assertIn("also in Statements", found[0][3])
        self.assertEqual(lint_text(named + tail, named + tail), [])
        # After the last contract declaration it cannot be reached by the comparator.
        self.assertEqual(lint_text(tail + "instance : Inhabited ℕ := ⟨0⟩\n", tail), [])

    def test_target_is_compared_by_statement_only(self):
        found = lint_text(BAD_PROOF, BAD_STMT, targets={"Coelestis.D.bump_pos"})
        self.assertNotIn("b", [code for _, _, code, _ in found])

    def test_good_pair_and_exit_codes(self):
        self.assertEqual(lint_text(GOOD_PROOF, GOOD_STMT), [])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "catalog").mkdir()
            for tree, good, bad in (("Coelestis", GOOD_PROOF, BAD_PROOF), ("CoelestisStatements", GOOD_STMT, BAD_STMT)):
                (root / tree / "D").mkdir(parents=True)
                (root / tree / "D" / "Good.lean").write_text(good)
                (root / tree / "D" / "Bad.lean").write_text(bad)
            env = {**os.environ, "ATLAS_ROOT": tmp}
            run = lambda *a: subprocess.run([sys.executable, "-B", str(SCRIPTS / "contract_lint.py"), *a],
                                            env=env, capture_output=True, text=True)
            self.assertEqual(run("D/Good").returncode, 0)
            bad = run("--all")
            self.assertEqual(bad.returncode, 1)
            self.assertEqual(len(bad.stdout.splitlines()), 3, bad.stdout)
            self.assertTrue(all(line.startswith(("Coelestis/D/Bad.lean:", "CoelestisStatements/D/Bad.lean:"))
                                for line in bad.stdout.splitlines()))


if __name__ == "__main__":
    unittest.main()
