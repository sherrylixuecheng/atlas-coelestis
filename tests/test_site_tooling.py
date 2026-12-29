"""Regression checks for empty library charts and missing star-map inputs."""
from contextlib import redirect_stdout
import gzip
import hashlib
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from xml.etree import ElementTree

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_site_data
from readme_progress import instrument, shelf, source_rows, survey_counts


class CatalogueChartTest(unittest.TestCase):
    def test_segments_use_imported_entries_as_denominator(self):
        for total in (0, 10):
            parts = [("Full", total * 0.6), ("Partial", total * 0.3), ("Statement", total * 0.1)]
            svg = ElementTree.fromstring(instrument((20, 5, total, 15 - total),
                                                   ["All", "Local", "Imported", "Pending"], parts, False))
            widths = [float(r.get("width")) for r in svg.findall(".//{*}rect[@y='341']")]
            self.assertEqual(widths, [618, 309, 103] if total else [0, 0, 0])


class LibraryShelfTest(unittest.TestCase):
    def test_only_screened_repositories_count(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "screen.csv"
            path.write_text("repository,decision,atlas_import,origin\norg/base,existing-source,indexed,supplement\n"
                            "Org/One,review,no-library-match\norg/one,review,no-library-match\n"
                            "org/two,review,indexed\norg/TWO,exclude,indexed\norg/three,hold,registered-only\n")
            self.assertEqual(survey_counts(path, {"org/one", "org/outside"}), (3, 1, 2, 1))

    def test_rank_by_active_proposition_source(self):
        libs = [dict(id=name, plan="vendored") for name in ("A", "B", "Unused")]
        entries = [
            {"id": "X-01", "from": ["A:M", "Unused:Helper"], "propositions": [
                {"id": "X-01.1", "source": "A:M"},
                {"id": "X-01.2", "source": "A:M", "retired": True}]},
            {"id": "Y-02", "status": "proved", "propositions": [
                {"id": "Y-02.1", "source": "B:N"},
                {"id": "Y-02.2", "source": "B:N", "kind": "statement"},
                {"id": "Y-02.3", "lean": "local"}]},
        ]
        self.assertEqual(source_rows(entries, libs),
                         [("B", "vendored", [1, 1], 1), ("A", "vendored", [1, 0], 1)])

    def test_empty_and_zero_count_shelves_render(self):
        queue = (0, 0, 0, 0)
        for language in ("en", "zh"):
            with self.subTest(language=language):
                ElementTree.fromstring(shelf([], queue, language))
                svg = ElementTree.fromstring(
                    shelf([("ZeroLib", "vendored", [0, 0], 0)], queue, language)
                )
                self.assertIn("ZeroLib", list(svg.itertext()))
                self.assertEqual(len(svg.findall(".//{*}rect")), 4)  # Frame and legend only.


class SiteDataTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.site = self.root / "site"
        self.js = self.site / "js"
        self.js.mkdir(parents=True)
        (self.root / "census").mkdir()
        (self.root / "census/libraries.toml").write_text(
            '[[library]]\nid = "TestLib"\nrepo = "example.org/TestLib"\ncommit = "abc"\n'
        )
        (self.site / "formalchem.gz").write_bytes(gzip.compress(b'{"commit":"abc","files":{}}'))
        (self.site / "sky.json").write_text('{"theories":[{"id":"QM-01","status":"imported","sources":[]}]}')
        (self.js / "excerpts.js").write_text('export const excerpts = {\n"QM-01": ["theorem test : True"]\n};\n')
        (self.js / "metamorphosis.js").write_text("const remoteChoices={\n  };\n")
        (self.js / "lexicon.js").write_text("proof:['QM-01',1,'test']\nconst symbols=[\n  ];\nconst hypotheses=[\n  ];\n")
        self.enterContext(patch.multiple(check_site_data, ROOT=self.root, SITE=self.site))
        self.enterContext(patch.object(check_site_data, "lake_packages", return_value={
            "mathlib": {"name": "mathlib", "url": "example.org/mathlib", "rev": "abc"},
        }))

    def test_stale_local_source_archive_is_rejected(self):
        (self.js / "concordance.js").write_text(
            'const concordancePins = {\n};\nconst concordance = {\n};\n'
        )
        (self.site / "sky.json").write_text(json.dumps({
            "theories": [{"id": "QM-01", "sources": [{"sha256": "0" * 64}]}]
        }))
        (self.site / "sources.gz").write_bytes(gzip.compress(json.dumps({"0" * 64: "changed"}).encode()))
        with self.assertRaisesRegex(SystemExit, "sources.gz and sky.json differ"):
            check_site_data.main()

    def test_consistent_archive_with_changed_local_source_is_rejected(self):
        (self.js / "concordance.js").write_text(
            'const concordancePins = {\n};\nconst concordance = {\n};\n'
        )
        name = "Main.lean"
        text = "theorem test : True := trivial\n"
        digest = hashlib.sha256(text.encode()).hexdigest()
        (self.root / name).write_text(text + "\n")
        (self.site / "sky.json").write_text(json.dumps({
            "theories": [{"id": "QM-01", "status": "proved", "sources": [
                {"name": name, "line": 1, "sha256": digest}
            ]}]
        }))
        (self.site / "sources.gz").write_bytes(gzip.compress(json.dumps({digest: text}).encode()))
        output = StringIO()
        with redirect_stdout(output), self.assertRaises(SystemExit) as failure:
            check_site_data.main()
        self.assertEqual(failure.exception.code, 1)
        self.assertIn("Main.lean: local source differs", output.getvalue())

    def test_missing_pin_and_quoted_file_report_their_sources(self):
        pins = {"TestLib": ["example.org/TestLib", "abc"], "Unknown": ["example.org/Unknown", "abc"]}
        concordance = {"QM-01": {"lib": "TestLib", "path": "Main.lean", "line": 1,
                                "name": "test", "math": "", "body": 14}}
        (self.js / "concordance.js").write_text(
            f"const concordancePins = {json.dumps(pins, indent=2)};\n"
            f"const concordance = {json.dumps(concordance, indent=2)};\n"
        )
        output = StringIO()
        with redirect_stdout(output), self.assertRaises(SystemExit) as exc:
            check_site_data.main()
        self.assertEqual(exc.exception.code, 1)
        self.assertIn("concordancePins.FormalChem: missing pin", output.getvalue())
        self.assertIn("concordancePins.Unknown: no repository and commit pin", output.getvalue())
        self.assertIn("lexicon proof QM-01: TestLib has no file Main.lean", output.getvalue())

    def test_missing_input_file_reports_its_name(self):
        with self.assertRaisesRegex(SystemExit, r"ERROR site data: missing input file .*concordance\.js"):
            check_site_data.main()
