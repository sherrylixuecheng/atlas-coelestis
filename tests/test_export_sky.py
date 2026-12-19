"""Check the reference strings used in theory details."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from export_sky import cite, source_links


class CitationTest(unittest.TestCase):
    def test_pending_ports_keep_distinct_theorem_links(self):
        names = ["bgv_null_incomplete_avg", "bgv_timelike_incomplete_avg"]
        t = dict(status="port-pending", port_sources=["bgv-lean:BGV.General#" + n for n in names])
        links = source_links(t, {}, {})
        self.assertEqual([s["declaration"] for s in links], names)
        self.assertEqual([s["url"].split("#")[-1] for s in links], ["L254", "L284"])
        self.assertTrue(all(s["state"] == "port-pending" for s in links))

    def test_openalex_only_reference_uses_its_work_id(self):
        bib = {"reference": {"title": "{Original} article", "year": "1915", "openalex": "W1234"}}
        self.assertEqual(cite(["reference"], bib), "Original article (1915), OpenAlex:W1234")

    def test_existing_identifiers_keep_priority(self):
        entry = {"title": "Article", "year": "1915", "openalex": "W1234"}
        for field, value, formatted in (("doi", "10.1/sample", "doi:10.1/sample"),
                                        ("eprint", "1234.5678", "arXiv:1234.5678"),
                                        ("isbn", "1234567890", "ISBN 1234567890")):
            with self.subTest(field=field):
                bib = {"reference": {**entry, field: value}}
                self.assertEqual(cite(["reference"], bib), f"Article (1915), {formatted}")
