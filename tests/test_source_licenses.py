import sys
import tomllib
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
        libraries = tomllib.loads((ROOT / "census/libraries.toml").read_text())["library"]
        registered = {lib["id"] for lib in libraries}
        for folder in (ROOT / "vendor").iterdir():
            if folder.is_dir():
                rights = rights_files(folder)
                for name in rights:
                    self.assertIn(f"../vendor/{folder.name}/{name}", output)
                if rights:
                    self.assertEqual(f"\n- {folder.name}:" in output, folder.name not in registered,
                                     folder.name)
