"""Offline tests for the literature workflow."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from literature import run


class LiteratureTests(unittest.TestCase):
    def test_bridge_and_versions(self):
        rows = [
            dict(title="A", doi="https://doi.org/10.1234/X"),
            dict(title="B", arxiv="arXiv:0805.1724v2"),
            dict(title="C", arxiv="0805.1724v1", doi="doi:10.1234/x", is_retracted=True),
        ]
        index = {("doi", "10.1234/x"): [("paper", ["DF-11"])]}
        group, = run.group_records(rows, index)
        self.assertEqual(group["observations"], [0, 1, 2])
        self.assertEqual(group["bibliography_hits"], {"paper": ["DF-11"]})
        self.assertEqual(group["flags"], ["retraction_reported"])
        self.assertEqual(rows[1]["arxiv"], "arXiv:0805.1724v2")

    def test_no_title_merge(self):
        rows = [dict(title="Spin", doi="10.1234/a"), dict(title="SPIN!"), dict(title="Spin", doi="10.1234/b")]
        groups = run.group_records(rows, {})
        self.assertEqual(len(groups), 3)
        self.assertEqual(groups[1]["flags"], ["no_identifier"])
        self.assertEqual(groups[1]["same_title_groups"], [0, 2])

    def test_conflicting_identifiers(self):
        rows = [dict(title="A", openalex="W123", doi="10.1234/a"),
                dict(title="B", openalex="https://openalex.org/W123", doi="10.1234/b")]
        group, = run.group_records(rows, {})
        self.assertIn("identifier_conflict", group["flags"])
        self.assertEqual(group["identifiers"]["doi"], ["10.1234/a", "10.1234/b"])

    def test_catalogue(self):
        self.assertIn(("perdew1982density", ["DF-11"]),
                      run.catalogue_index()[("doi", "10.1103/physrevlett.49.1691")])

    @patch.object(run.providers, "search")
    def test_replay_and_failed_refresh(self, search):
        with tempfile.TemporaryDirectory() as tmp:
            request = dict(provider="crossref", query="test", limit=1)
            search.return_value = [dict(title="A")]
            path = run.collect(request, cache=Path(tmp))
            before = path.read_bytes()
            self.assertEqual(path, run.collect(request, cache=Path(tmp)))
            search.assert_called_once()
            search.side_effect = run.providers.ProviderError("offline")
            with self.assertRaises(run.providers.ProviderError):
                run.collect(request, refresh=True, cache=Path(tmp))
            self.assertEqual(before, path.read_bytes())
            self.assertEqual(json.loads(before)["request"], request)

    @patch.object(run, "catalogue_index", return_value={})
    @patch.object(run.providers, "citations")
    def test_direction_and_replay(self, citations, _index):
        with tempfile.TemporaryDirectory() as tmp:
            citations.side_effect = [[dict(title="A", openalex="W2")], [dict(title="B", openalex="W3")]]
            paths = [run.collect(dict(seed="W1", relation=r, limit=1), cache=Path(tmp))
                     for r in ("references", "cited_by")]
            data = run.report(paths + paths)
            self.assertEqual(data["citation_edges"], [("W1", "W2"), ("W3", "W1")])
            self.assertEqual(len(data["observations"]), 2)

    def test_worklists_cover_only_missing_and_keep_files_together(self):
        from literature.queue_refs import worklists
        catalogues = run.check_catalog.load()
        queues = worklists(catalogues)
        expected = [t["id"] for _, data in catalogues for t in data["theory"] if not t.get("ref")]
        self.assertCountEqual(expected, [t["id"] for rows in queues.values() for _, t in rows])
        owners = {}
        for lane, rows in queues.items():
            for path, _ in rows:
                self.assertEqual(owners.setdefault(path, lane), lane)
