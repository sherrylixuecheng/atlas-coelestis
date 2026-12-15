import csv
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/survey"))
from physical import SELECTION, eligible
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

    def test_physical_evidence(self):
        with SELECTION.open() as f:
            rows = list(csv.DictReader(f))
        self.assertEqual(len({(r["repository"], r["path"], r["declaration"]) for r in rows}), len(rows))
        for r in rows:
            self.assertRegex(r["revision"], r"^[0-9a-f]{40}$")
            self.assertTrue(r["path"].endswith(".lean"))
            self.assertTrue(r["result"] and r["field"] and r["scope"])
            self.assertGreater(int(r["line"]), 0)
