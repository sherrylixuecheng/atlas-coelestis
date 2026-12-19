"""Regression tests for the declaration join, comparisons and null model."""
import csv
import random
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from kg_compare import compare, swap_edges


class KnowledgeGraphComparisonTest(unittest.TestCase):
    def test_aliases_ambiguity_and_directed_crosswalk(self):
        def prop(identifier, lean, source="Library", **fields):
            return {"id": identifier, "lean": lean, "source": f"{source}:Module", **fields}

        sky = {
            "directions": [{"n": 1, "fields": ["Chemistry"]},
                           {"n": 2, "fields": ["Physics"]}],
            "theories": [
                {"id": "A", "name": "First", "dir": 1, "propositions": [
                    prop("A.1", "alpha", depends=["B.1", "A.2"]),
                    prop("A.2", "alpha"),
                    prop("A.3", "truncated"),
                    prop("A.4", "differentName"),
                ]},
                {"id": "B", "name": "Second", "dir": 2, "depends": ["A"],
                 "propositions": [prop("B.1", "beta", "Other")]},
                {"id": "C", "name": "Third", "dir": 2, "propositions": [
                    prop("C.1", "gamma"), prop("C.2", "epsilon")]},
                {"id": "D", "name": "Fourth", "dir": 2,
                 "propositions": [prop("D.1", "gamma"), prop("D.2", "delta")]},
            ],
        }
        proof = {
            "propositionRoots": {
                "A.1": "alpha", "A.2": "alpha", "A.3": "truncated", "A.4": "bad",
                "B.1": "beta", "C.1": "gamma", "D.1": "gamma", "D.2": "delta",
                "C.2": "epsilon",
            },
            "nodes": {
                "alpha": {"deps": ["alpha", "beta", "beta", "gamma", "delta", "congrArg"]},
                "beta": {"deps": ["congrArg"]},
                "gamma": {"deps": []},
                "delta": {"deps": ["congrArg"]},
                "epsilon": {"deps": []},
                "truncated": {"deps": ["alpha"], "truncated": True},
            },
        }
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            summary = compare(sky, proof, path, "revision", seed=5, draws=4)
            self.assertEqual(summary["matched_proposition_records"], 7)
            self.assertEqual(summary["matched_declarations"], 5)
            self.assertEqual(summary["excluded_proposition_records"], {
                "name_mismatch": 1, "truncated_root": 1,
            })
            self.assertEqual(summary["ambiguous_parent_declarations"], 1)
            self.assertEqual(summary["direct_declaration_calls"], 3)
            self.assertEqual(summary["calls_by_source_stratum"]["all"]["disjoint_fields"], 2)
            self.assertEqual(summary["theory_crosswalk_status"], {
                "reverse_curated_only": 1, "reverse_call_only": 1, "missing_curated_candidate": 1,
            })
            self.assertEqual(summary["proposition_crosswalk_status"]["both"], 1)
            self.assertEqual(summary["same_declaration_dependencies"], 1)
            self.assertEqual(summary["disjoint_field_overlap"]["pairs"], 3)
            self.assertEqual(summary["disjoint_field_overlap"]["congrArg_only"], 2)
            with (path / "review-blinded.csv").open() as stream:
                blinded = list(csv.DictReader(stream))
            self.assertEqual(len(blinded), 2)
            self.assertTrue(all(not row["scientific_relation"] for row in blinded))
            self.assertNotIn("stratum", blinded[0])
            with (path / "theory-source-controls.csv").open() as stream:
                controls = {row["source"]: row for row in csv.DictReader(stream)
                            if row["control"] == "leave_one_source_out"}
            self.assertEqual(controls["Other"]["direct_references"], "2")
            self.assertEqual(controls["Library"]["mapped_curated_theory_pairs"], "0")

    def test_directed_switches_preserve_simple_graph_and_both_degrees(self):
        edges = [(1, 2), (3, 4), (2, 3), (4, 1), (1, 3)]
        before = edges[:]
        positions = set(edges)
        self.assertGreater(swap_edges(edges, positions, random.Random(29), 100), 0)
        self.assertEqual(positions, set(edges))
        self.assertEqual(len(positions), len(before))
        self.assertTrue(all(a != b for a, b in edges))
        for endpoint in (0, 1):
            self.assertEqual(Counter(edge[endpoint] for edge in edges),
                             Counter(edge[endpoint] for edge in before))


if __name__ == "__main__":
    unittest.main()
