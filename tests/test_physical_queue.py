import csv
import json
import tempfile
from unittest.mock import patch
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/survey"))
import physical
from physical import eligible
from screen import candidates, screen


class PhysicalQueueTests(unittest.TestCase):
    def test_no_forks_or_unverified_origins(self):
        repo = "lab/example"
        meta = dict(
            nameWithOwner=repo,
            isFork=False,
            isPrivate=False,
            isArchived=False,
            parent=None,
            licenseInfo={"spdxId": "MIT"},
        )
        self.assertTrue(eligible(meta, repo, "unlisted"))
        for change in (
            dict(isFork=True),
            dict(parent={"nameWithOwner": "other/repo"}),
            dict(isPrivate=True),
            dict(isFork=None),
            dict(isArchived=True),
            dict(licenseInfo=None),
        ):
            self.assertFalse(eligible({**meta, **change}, repo, "unlisted"))
        self.assertFalse(eligible(meta, repo, "mapped"))
        self.assertFalse(list(candidates({repo: {**meta, "isFork": True}}, {})))

    def test_math_false_friends(self):
        for x in (
            "all-length exact DFT bound",
            "discrete Fourier transform",
            "crystalline cohomology",
            "Bloch constant",
        ):
            self.assertTrue(screen("math/demo", x)[1])
        self.assertFalse(screen("lab/demo", "density functional theory of Coulomb systems")[1])

    def test_optional_selection(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            selection = folder / "selection.csv"
            with patch.object(physical, "OUT", folder), patch.object(
                physical, "SELECTION", selection
            ), patch.object(physical, "local", return_value={}):
                (folder / "metadata").mkdir()
                (folder / "metadata/lab+example.json").write_text(json.dumps(dict(
                    nameWithOwner="lab/example", isFork=False, isPrivate=False,
                    isArchived=False, parent=None, licenseInfo={"spdxId": "MIT"},
                )))
                revision = "a" * 40
                selection.write_text(
                    "priority,repository,revision,version,path,line,declaration,field,result,scope\n"
                    f"P0,lab/example,{revision},commit,Example.lean,12,demo,physics,bound,finite\n"
                )
                physical.main()
                with (folder / "physical.csv").open() as f:
                    row, = csv.DictReader(f)
                self.assertEqual(row["source"], f"https://github.com/lab/example/blob/{revision}/Example.lean#L12")
                self.assertEqual(row["scope"], "finite")

                selection.unlink()
                physical.main()
                self.assertIn("未提供", (folder / "physical.md").read_text())
                with (folder / "physical.csv").open() as f:
                    reader = csv.DictReader(f)
                    self.assertEqual(reader.fieldnames, physical.FIELDS + ["atlas", "source"])
                    self.assertEqual(list(reader), [])

                selection.write_text("invalid,header\n")
                with self.assertRaisesRegex(ValueError, "Invalid selection header"):
                    physical.main()
