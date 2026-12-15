"""Independent checks of the physical release survey and the CP-23 spin encoding."""
import csv
import re
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class PhysicalReleases(unittest.TestCase):
    def test_screening_coverage(self):
        def names(file):
            with (ROOT / "census/survey" / file).open() as stream:
                rows = list(csv.reader(stream))[1:]
            repos = {r[0].lower() for r in rows}
            self.assertEqual(len(repos), len(rows))
            return repos

        self.assertEqual(names("search-hits.csv"), names("triage.csv"))
        self.assertLessEqual(names("audit.csv"), names("triage.csv") | names("inventory.csv"))
        self.assertLessEqual(names("review-audit.csv"), names("triage.csv"))
        self.assertFalse(names("audit.csv") & names("review-audit.csv"))

    def test_release_pins(self):
        folder = ROOT / "census/survey"
        with (folder / "search-hits.csv").open() as f:
            urls = {row[0]: row[1] for row in list(csv.reader(f))[1:]}
        with (folder / "inventory.csv").open() as f:
            inventory = {row["canonical repository"]: row for row in csv.DictReader(f)}
        with (folder.parent / "libraries.toml").open("rb") as f:
            commits = {lib["id"]: lib.get("commit") for lib in tomllib.load(f)["library"]}
        for filename, pin in [("audit.csv", "commit"), ("review-audit.csv", "release_commit")]:
            with (folder / filename).open() as f:
                for row in csv.DictReader(f):
                    repo = row["repository"]
                    url = urls.get(repo)
                    if url is None:
                        self.assertIn(repo, inventory)
                        url = inventory[repo]["latest release URL"]
                        self.assertEqual(row[pin], commits[inventory[repo]["library id"]])
                    self.assertRegex(row[pin], r"^[0-9a-f]{40}(?:[0-9a-f]{24})?$")
                    self.assertTrue(url.endswith("/tag/" + row["release_tag"]))

    def test_triangular_spin_box(self):
        # Reconstruct edges from coordinates independently of the upstream bit arithmetic.
        points = set(range(9))
        edges = {(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)}
        neighbors = {i: {j for j in points if (j//3-i//3, j%3-i%3) in edges}
                     for i in points}
        text = (ROOT / "vendor/IsingMatchingCoexistence/IsingMatchingCoexistence.lean").read_text()
        masks = text.split("def triMaskB1", 1)[1].split("def expandB1", 1)[0]
        encoded = {int(i): set(map(int, re.findall(r"<<< (\d)", rhs)))
                   for i, rhs in re.findall(r"\| (\d) => (.*)", masks)}
        self.assertEqual(encoded, neighbors)

        def crosses(active, start, finish):
            seen = active & start
            todo = list(seen)
            while todo:
                new = (neighbors[todo.pop()] & active) - seen
                todo.extend(new)
                seen.update(new)
            return bool(seen & finish)

        for cfg in range(512):
            plus = {i for i in points if cfg & (1 << i)}
            self.assertNotEqual(crosses(plus, {0, 1, 2}, {6, 7, 8}),
                                crosses(points - plus, {0, 3, 6}, {2, 5, 8}), cfg)
