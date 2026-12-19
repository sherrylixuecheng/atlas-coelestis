from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from literature import verify


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        self.row = dict(id="TT-01", key="paper", status="supported", locator="p. 1",
                        scope="finite", lean=["TT-01.1"])
        self.theory = dict(id="TT-01", ref=["paper"], propositions=[dict(id="TT-01.1")])
        self.bib = {"paper": {"doi": "10.1234/abc"}}
        self.sources = {"TT-01.1": (1, self.theory, {"lean": "demo"}, "demo.lean#L5")}
        self.locks = {}

    def evaluate(self, record=False):
        return verify.evaluate([self.row], {"TT-01": self.theory}, self.bib,
                               self.sources, self.locks, record)

    @patch.object(verify, "source_digest", return_value="original")
    def test_lock_is_not_silently_renewed(self, digest):
        self.assertFalse(self.evaluate())
        self.assertTrue(self.evaluate(True))
        self.assertTrue(self.evaluate())
        digest.return_value = "changed"
        self.assertFalse(self.evaluate(True))
        digest.return_value = "original"
        self.row["locator"] = "p. 3"
        self.assertFalse(self.evaluate())
        self.row["locator"] = "p. 1"
        self.bib["paper"]["year"] = 1881
        self.assertFalse(self.evaluate())

    def test_unrelated_proposition(self):
        self.row["lean"] = ["TT-02.1"]
        with self.assertRaises(ValueError):
            self.evaluate(True)

    def test_empty_scope_cannot_skip(self):
        self.row["lean"] = []
        self.assertFalse(self.evaluate(True))

    @patch.object(verify, "source_digest", return_value="original")
    def test_uncertain_cannot_skip(self, digest):
        self.row["status"] = "uncertain"
        self.assertFalse(self.evaluate(True))


class MetadataTests(unittest.TestCase):
    def test_title_year_and_id_are_required_together(self):
        from literature.metadata import matches
        entry = dict(title="A {Theory}", doi="10.1234/a", year="1920")
        row = dict(title="VI. A Theory", doi="https://doi.org/10.1234/A", year=1920)
        self.assertTrue(matches(entry, row))
        for change in [dict(title="Theory"), dict(year=1919), dict(doi="10.1234/b"), dict(is_retracted=True)]:
            self.assertFalse(matches(entry, row | change))

    def test_pinned_version(self):
        from literature.metadata import matches
        entry = dict(title="Paper", year="2020", eprint="2001.00001v1")
        self.assertFalse(matches(entry, dict(title="Paper", year=2020, arxiv="2001.00001v2")))


class InlineTests(unittest.TestCase):
    def test_keep_balanced_parentheses_and_legacy_arxiv(self):
        from literature.lean_refs import inline_ids
        self.assertEqual(list(inline_ids(
            "(doi:10.1016/0375-9601(96)00134-X), arXiv:cond-mat/0009102v2.")),
            [("doi", "10.1016/0375-9601(96)00134-x"), ("arxiv", "cond-mat/0009102")])
