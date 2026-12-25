"""The optional fidelity field is checked on its own, whatever the status."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_catalog import FIDELITY, check_fidelity


class FidelityTests(unittest.TestCase):
    def test_values_independent_of_status(self):
        self.assertIsNone(check_fidelity(dict(status="proved")))
        for status in ("proved", "imported", "proved-partial"):
            for value in FIDELITY:
                self.assertIsNone(check_fidelity(dict(status=status, fidelity=value)))
        self.assertIn("not in", check_fidelity(dict(status="proved", fidelity="full")))


if __name__ == "__main__":
    unittest.main()
