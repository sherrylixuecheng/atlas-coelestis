"""Checks for the typed graph export and its portable formats."""
import csv
import gzip
import json
from pathlib import Path
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from kg_export import KnowledgeGraph, check_sky, export, read_json


class ExportTests(unittest.TestCase):
    def fixture(self):
        graph = KnowledgeGraph()
        a = graph.node("theory", "X-01", "First", "catalog.toml#X-01")
        b = graph.node("theory", "X-02", "Second", "catalog.toml#X-02")
        first = graph.node("declaration", "A", "A", "interior.gz", truncated=True)
        graph.node("declaration", "B", "B", "interior.gz", truncated=False)
        graph.node("concept", "unlinked", "未连接", "concepts.json")
        graph.edge(a, "equivalent", b, "catalog.toml#X-01", directed=False)
        graph.edge(a, "compiled_root", first, "interior.gz")
        proof = {"nodes": {"A": {"deps": ["B"], "truncated": True},
                           "B": {"deps": [], "truncated": False}},
                 "version": "test-toolchain"}
        return graph, proof

    def test_formats_and_repeatability(self):
        graph, proof = self.fixture()
        graph.validate(proof)
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            main = out / "first"
            report = export("test-revision", main, graph, proof)
            again = out / "second"
            export("test-revision", again, graph, proof)
            for path in main.iterdir():
                self.assertEqual(path.read_bytes(), (again / path.name).read_bytes())
            self.assertEqual(report["compiled_snapshot_truncated_declarations"], 1)
            self.assertEqual(report["isolated_nodes"], ["concept:unlinked"])
            data = json.loads((main / "graph.json").read_text())
            self.assertEqual(data["metadata"]["edge_counts"]["compiled_references"], 1)
            self.assertEqual(len(data["edges"]), 2)
            with gzip.open(main / "compiled-references.csv.gz", "rt", encoding="utf-8") as stream:
                ref, = csv.DictReader(stream)
            self.assertEqual((ref["source"], ref["target"]), ("declaration:A", "declaration:B"))
            xml = ET.parse(main / "graph.graphml")
            ns = {"g": "http://graphml.graphdrawing.org/xmlns"}
            self.assertEqual(len(xml.findall(".//g:node", ns)), len(data["nodes"]))
            self.assertEqual(len(xml.findall(".//g:edge[@directed='false']", ns)), 1)
            embedded = out / "full"
            export("test-revision", embedded, graph, proof, include_compiled=True)
            with (embedded / "edges.csv").open(newline="") as stream:
                self.assertEqual(len(list(csv.DictReader(stream))), 3)

    def test_invalid_ids_and_edges(self):
        graph, proof = self.fixture()
        with self.assertRaisesRegex(ValueError, "duplicate node ID"):
            graph.node("theory", "X-01", "Duplicate", "catalog.toml")
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
            read_json('{"X-01":1,"X-01":2}')
        graph.edge("theory:X-01", "depends", "theory:missing", "catalog.toml")
        with self.assertRaisesRegex(ValueError, "missing node"):
            graph.validate(proof)

    def test_cycles_keep_relation_directions(self):
        graph, proof = self.fixture()
        graph.node("theory", "X-03", "Third", "catalog.toml")
        graph.node("theory", "X-04", "Fourth", "catalog.toml")
        graph.edge("theory:X-03", "generalizes", "theory:X-04", "catalog.toml")
        graph.edge("theory:X-01", "depends", "theory:X-04", "catalog.toml")
        graph.edge("theory:X-03", "approximates", "theory:X-01", "catalog.toml")
        with self.assertRaisesRegex(ValueError, "theory derivation: cycle"):
            graph.validate(proof)

    def test_site_checks_active_propositions_and_curated_links(self):
        prop = {"id": "X-01.1", "name": "Result", "lean": "Example.result"}
        retired = {"id": "X-01.2", "retired": True}
        core = {"id": "X-01", "name": "First", "status": "proved", "setting": "finite-dim"}
        catalogue = {**core, "propositions": [prop, retired], "depends": ["X-02"]}
        site = {**core, "dir": 1, "propositions": [{**prop, "line": 27}], "depends": ["X-02"]}
        self.assertEqual(check_sky(catalogue, 1, site, "catalog.toml")["X-01.1"]["line"], 27)
        with self.assertRaisesRegex(ValueError, "active propositions differ"):
            check_sky(catalogue, 1, {**site, "propositions": []}, "catalog.toml")
        with self.assertRaisesRegex(ValueError, "depends differs"):
            check_sky(catalogue, 1, {**site, "depends": []}, "catalog.toml")

    def test_compiled_cycle(self):
        graph, proof = self.fixture()
        proof["nodes"]["B"]["deps"] = ["A"]
        with self.assertRaisesRegex(ValueError, "compiled references: cycle"):
            graph.validate(proof)


if __name__ == "__main__":
    unittest.main()
