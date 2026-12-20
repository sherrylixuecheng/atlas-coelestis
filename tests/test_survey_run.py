import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/survey"))
import run as survey_run


class SurveyRunTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)

    def test_missing_source_page(self):
        for stem in ("lean", "supplement/readmes"):
            path = self.folder / (stem + "-coverage.json")
            path.parent.mkdir(exist_ok=True)
            path.write_text("[{}]")
        code = self.folder / "code"
        code.mkdir()
        with patch.object(survey_run, "TERMS", ["Qubit"]):
            data = json.dumps({"term":"Qubit","reported":101})
            (code/"Qubit-1.json").write_text(data)
            with self.assertRaises(FileNotFoundError):
                survey_run.validate(self.folder)
            (code/"Qubit-2.json").write_text(data)
            survey_run.validate(self.folder)

    def test_local_changes_do_not_count_as_discovery(self):
        new = self.folder / "next"
        new.mkdir()
        head = "repository,atlas,domains,latest release,default commit,GitHub license\n"
        (self.folder/"screen.csv").write_text(head+"Lab/Q,reference,物理,v1,abc,MIT\n")
        (new/"screen.csv").write_text(head+"lab/q,mapped,物理,v1,abc,MIT\n")
        survey_run.changes(self.folder, new)
        self.assertEqual((new/"changes.csv").read_text().splitlines()[1:],
                         ["lab/q,atlas,reference,mapped"])

    def test_local_selection_stays_out_of_archive(self):
        for name in ("physical.csv", "physical.md"):
            (self.folder / name).write_text("private")
        (self.folder / "screen.csv").write_text("repository,atlas\n")
        with patch.object(survey_run, "validate"), patch.object(survey_run, "step"):
            survey_run.finish(self.folder, self.folder)
        with ZipFile(self.folder / "atlas-github-survey.zip") as archive:
            self.assertEqual(archive.namelist(), ["changes.csv"])

    def test_failure_keeps_last_complete_scan(self):
        marker = self.folder / "latest"
        marker.write_text("2026-01-01")
        with patch.object(survey_run,"RUNS",self.folder), patch.object(
            sys,"argv",["run.py","--full"]), patch.object(
            survey_run,"step",side_effect=RuntimeError("API failure")):
            with self.assertRaises(RuntimeError):
                survey_run.main()
        self.assertEqual(marker.read_text(),"2026-01-01")
