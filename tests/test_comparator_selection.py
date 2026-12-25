import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


class ComparatorSelectionTest(unittest.TestCase):
    def test_unknown_id_fails_without_running_lean(self):
        result = subprocess.run(
            [sys.executable, 'scripts/comparator.py', '--run', 'NOT-A-THEORY'],
            cwd=ROOT, capture_output=True, text=True,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('NOT-A-THEORY', result.stderr)

    def test_partial_entry_with_assembly_is_compared(self):
        sys.path.insert(0, str(ROOT / 'scripts'))
        import comparator
        text = """
[[theory]]
id = "XX-1"
status = "proved-partial"
module = "Dir.XAssembly"
lean = ["Coelestis.Dir.x"]

[[theory]]
id = "XX-2"
status = "proved-partial"
"""
        self.assertEqual([i for i, _ in comparator.catalog_configs(text)], ['XX-1'])


if __name__ == '__main__':
    unittest.main()
