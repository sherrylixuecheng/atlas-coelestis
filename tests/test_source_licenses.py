import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from source_licenses import render, rights_files, OUT


class SourceLicenceTests(unittest.TestCase):
    def test_generated_register(self):
        self.assertEqual(OUT.read_text(encoding="utf-8"), render())

    def test_all_vendored_rights_are_linked(self):
        output = render()
        for folder in (ROOT / "vendor").iterdir():
            if folder.is_dir():
                for name in rights_files(folder):
                    self.assertIn(f"../vendor/{folder.name}/{name}", output)
        for name in ("BettiCAS", "BettiPDE"):
            self.assertIn(f"- {name}:", output)
