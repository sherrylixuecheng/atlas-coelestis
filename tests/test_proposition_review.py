"""A broken review record must not hide gaps in the same or another batch."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_proposition_review as review


class ReviewChecks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        for start, end in review.BATCHES:
            self.write(f"directions-{start:02}-{end:02}.json", [])
        self.expected = {
            "EA-20.1": (52, {}, {"lean": "A", "name": "first"}, "A.lean#L2"),
            "QM-01.1": (1, {}, {"lean": "B", "name": "second"}, "B.lean#L3"),
        }
        self.note = dict(id="QM-01.1", lean="B", role="result", assumptions="a",
                         conclusion="b", gap="c", evidence="B.lean#L3")
        self.write("titles.json", [{"id": "QM-01.1", "title": "accurate"}])

    def write(self, file, rows):
        (self.folder / file).write_text(json.dumps(rows))

    def test_scope_is_not_a_filter(self):
        self.write("directions-01-20.json", [dict(self.note, evidence="B.lean#L1")])
        _, _, errors = review.check_records(self.folder, self.expected, ["EA-20"])
        self.assertEqual(len(errors), 3)
        self.assertIn("[target] EA-20.1: missing pre-review note", errors[0])
        self.assertIn("[target] EA-20.1: missing title rating", errors[1])
        self.assertIn("[other] QM-01.1", errors[2])
        self.assertIn("B.lean#L3", errors[2])

    def test_broken_file_does_not_imply_missing_rows(self):
        (self.folder / "directions-41-55.json").write_text("[")
        self.write("directions-01-20.json", [None, self.note, self.note])
        self.write("titles.json", [dict(id="QM-01.1", title="broad", name="old",
                                        suggested_name="proposal", reason="too broad")])
        _, _, errors = review.check_records(self.folder, self.expected, ["QM-01.1"])
        self.assertEqual(len(errors), 5)
        self.assertIn("[target] QM-01.1", errors[0])
        self.assertIn("older name", errors[1])
        self.assertNotIn("missing pre-review note", " ".join(errors))

    def test_valid_records(self):
        self.write("directions-01-20.json", [self.note])
        notes, titles, errors = review.check_records(self.folder, {"QM-01.1": self.expected["QM-01.1"]})
        self.assertEqual(errors, [])
        self.assertEqual(notes["QM-01.1"], self.note)
        self.assertEqual(titles["QM-01.1"]["title"], "accurate")
