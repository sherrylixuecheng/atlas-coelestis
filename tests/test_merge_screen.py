import csv
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/survey"))
from merge_screen import collect, export_used, main, FIELDS, EXPORT_FIELDS


class ScreenMergeTests(unittest.TestCase):
    def test_full_sha256_upstream_pin(self):
        with tempfile.TemporaryDirectory() as d:
            source = Path(d) / "screen.csv"
            output = Path(d) / "used.csv"
            url = "https://github.com/owner/repo"
            for size in (40, 64, 63):
                pin = "a" * size
                row = dict.fromkeys(EXPORT_FIELDS, "")
                row.update(repository="owner/repo", source_url=url, library_ids="Lib",
                           library_plans="vendored", recorded_license="MIT",
                           version_pin="v1", commit=pin, pinned_source=url + "/tree/" + pin)
                with source.open("w", newline="") as stream:
                    writer = csv.DictWriter(stream, fieldnames=EXPORT_FIELDS)
                    writer.writeheader()
                    writer.writerow(row)
                if size == 63:
                    with self.assertRaises(ValueError):
                        export_used(source, output)
                else:
                    self.assertEqual(export_used(source, output), 1)

    def test_cross_discipline_and_duplicate(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            for area in ("chem", "physics", "materials"):
                with (folder / f"{area}-screen.csv").open("w", newline="") as f:
                    w = csv.DictWriter(f, fieldnames=[x for x in FIELDS if x != "discipline"])
                    w.writeheader()
                    if area != "materials":
                        w.writerow(dict(repository="Owner/Repo" if area == "chem" else "owner/repo",
                                        decision="review", reason="scope", evidence="snapshot", license=""))
            self.assertEqual(len(collect(folder)["owner/repo"]), 2)
            with (folder / "chem-screen.csv").open("a", newline="") as f:
                csv.writer(f).writerow(["Owner/Repo", "review", "scope", "snapshot", ""])
            with self.assertRaises(ValueError):
                collect(folder)

    def test_regeneration_retains_reviews_and_refreshes_mappings(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            folder = root / "census/survey"
            folder.mkdir(parents=True)
            (root / "catalog").mkdir()
            (root / "vendor/Lib").mkdir(parents=True)
            (root / "vendor/Lib/LICENSE").write_text("MIT")
            (root / "census/libraries.toml").write_text(
                '[[library]]\nid = "Lib"\nrepo = "https://github.com/owner/repo"\nplan = "vendored"\n'
                'license="MIT"\npin="v4.36.0"\ncommit="' + "a"*40 + '"\n'
            )
            (root / "catalog/theory.toml").write_text(
                '[[theory]]\nid = "QA-99"\nstatus = "imported"\nfrom = ["Lib:Module"]\n'
                'propositions = [{id="QA-99.1", source="Lib:Module#theorem"}]\n'
            )
            for area in ("chem", "physics", "materials"):
                with (folder / f"{area}-screen.csv").open("w", newline="") as f:
                    writer = csv.DictWriter(f, fieldnames=[x for x in FIELDS if x != "discipline"])
                    writer.writeheader()
                    if area in ("chem", "physics"):
                        writer.writerow(dict(repository="Owner/Repo", decision="review",
                                             reason="new sweep", evidence="metadata", license="MIT"))
            ledger = folder / "screen-merged.csv"
            with ledger.open("w", newline="") as f:
                writer = csv.DictWriter(f, fieldnames=FIELDS + ("theory_ids",))
                writer.writeheader()
                writer.writerow(dict(repository="owner/repo", discipline="physics",
                                     decision="admitted-selected", reason="selected declaration",
                                     evidence="release and proof audit", license="MIT", theory_ids="OLD"))
                writer.writerow(dict(repository="Owner/Absent", discipline="materials",
                                     decision="hold-insufficient-evidence", reason="release missing",
                                     evidence="release list", license="MIT"))
                writer.writerow(dict(repository="Owner/Merge", discipline="supplement",
                                     decision="merge-pending", reason="possible support",
                                     evidence="declaration comparison", license="MIT"))
            with patch("merge_screen.ROOT", root), patch("merge_screen.FOLDER", folder):
                main()
            with ledger.open(newline="") as f:
                rows = {row["discipline"]: row for row in csv.DictReader(f)}
            with (folder / "used-libraries.csv").open(newline="") as stream:
                used = list(csv.DictReader(stream))
            self.assertEqual(len(used), 1)
            self.assertEqual(used[0]["recorded_license"], "MIT")
            self.assertEqual(used[0]["commit"], "a"*40)
            self.assertEqual(used[0]["local_attribution"], "vendor/Lib/LICENSE")
            self.assertEqual(rows["physics"]["decision"], "admitted-selected")
            self.assertEqual(rows["physics"]["evidence"], "release and proof audit")
            self.assertEqual(rows["physics"]["theory_ids"], "QA-99")
            self.assertEqual(rows["physics"]["proposition_ids"], "QA-99.1")
            self.assertEqual(rows["chem"]["reason"], "new sweep")
            self.assertEqual(rows["materials"]["decision"], "hold-insufficient-evidence")
            self.assertEqual(rows["supplement"]["decision"], "merge-pending")

    def test_supplemental_dependency_uses_manifest_pin_and_survives_refresh(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            folder = root / "census/survey"
            folder.mkdir(parents=True)
            for area in ("chem", "physics", "materials"):
                (folder / f"{area}-screen.csv").write_text("repository,decision,reason,evidence,license\n")
            url = "https://github.com/org/base"
            (root / "census/libraries.toml").write_text(
                f'[[library]]\nid="Base"\nrepo="{url}"\nplan="require"\nlicense="MIT"\npin="v1"\n')
            package = dict(url=url, type="git", rev="b"*40)
            manifest = root / "lake-manifest.json"
            manifest.write_text(json.dumps({"packages": [package]}))
            with patch("merge_screen.ROOT", root), patch("merge_screen.FOLDER", folder):
                main()
                ledger = folder / "screen-merged.csv"
                original = ledger.read_bytes()
                main()
                self.assertEqual(original, ledger.read_bytes())
                with ledger.open() as stream:
                    row, = csv.DictReader(stream)
                self.assertEqual(row["origin"], "supplement")
                self.assertEqual(row["pinned_source"], url + "/tree/" + "b"*40)
                target = folder / "copy.csv"
                export_used(ledger, target)
                self.assertEqual(target.read_bytes(), (folder / "used-libraries.csv").read_bytes())
                manifest.write_text('{"packages":[]}')
                with self.assertRaisesRegex(ValueError, "Incomplete adopted"):
                    main()
                self.assertEqual(original, ledger.read_bytes())
