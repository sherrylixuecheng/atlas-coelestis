"""A declaration can be found under other subjects without creating proof edges."""
import csv
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_catalog import check_declaration_ownership
from kg_compare import compare, index_roots
from kg_export import check_sky


class OwnershipTests(unittest.TestCase):
    def setUp(self):
        self.a = {"id": "A", "dir": 1, "name": "First", "propositions": [
            {"id": "A.1", "lean": "X"}]}
        self.b = {"id": "B", "dir": 2, "name": "Other", "crosslist": ["A.1"],
                  "propositions": [{"id": "B.1", "retired": True},
                                   {"id": "B.2", "lean": "Y"}]}
        self.ts = {"A": self.a, "B": self.b}
        self.proof = {"propositionRoots": {"A.1": "X", "B.2": "Y"},
                      "nodes": {"X": dict(kind="theorem", truncated=False, deps=[]),
                                "Y": dict(kind="theorem", truncated=False, deps=["X"])}}

    def test_crosslist_is_not_a_proof_or_a_prerequisite(self):
        self.assertEqual(check_declaration_ownership(self.ts), [])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            sky = dict(theories=[self.b, self.a], directions=[dict(n=1), dict(n=2)])
            counts = compare(sky, self.proof, path, "test", seed=0, draws=0)
            self.assertEqual(counts["matched_declarations"], 2)
            self.assertEqual(counts["crosslisted_declarations"], 1)
            self.assertEqual(counts["direct_declaration_calls"], 1)
            self.assertEqual(counts["curated_theory_pairs"], 0)
            with (path / "roots.csv").open() as f:
                row = next(csv.DictReader(f))
            self.assertEqual((row["parents"], row["crosslisted_in"]), ("A", "B"))

    def test_bad_links_and_stale_export(self):
        for invalid in (["B.1"], ["B.2"], ["A.1", "A.1"], ["C.1"], "A.1"):
            self.b["crosslist"] = invalid
            self.assertTrue(check_declaration_ownership(self.ts))
        self.b["crosslist"] = ["A.1"]
        self.a["propositions"][0]["kind"] = "statement"
        self.assertTrue(check_declaration_ownership(self.ts))
        self.a["crosslist"] = ["B.2"]
        with self.assertRaisesRegex(ValueError, "crosslist"):
            check_sky(self.a, 1, {**self.a, "crosslist": []}, "test")

    def test_historical_aliases_are_order_independent(self):
        self.b.pop("crosslist")
        self.b["propositions"].append(dict(id="B.3", lean="X"))
        self.assertTrue(check_declaration_ownership(self.ts))
        with self.assertRaises(ValueError):
            index_roots(self.ts, self.proof, strict=True)
        self.assertEqual(index_roots(self.ts, self.proof)[0]["X"]["parents"], ["A", "B"])
        self.proof["propositionRoots"]["B.3"] = "X"
        forward = index_roots(self.ts, self.proof, strict=True)
        self.b["propositions"].reverse()
        self.assertEqual(forward, index_roots({"B": self.b, "A": self.a}, self.proof, strict=True))
        self.assertEqual(forward[0]["X"]["propositions"], ["A.1", "B.3"])
        self.assertEqual(len(forward[0]), 2)

    def test_strict_roots(self):
        for field, bad in (("kind", "axiom"), ("truncated", True)):
            node = self.proof["nodes"]["X"]
            old, node[field] = node[field], bad
            with self.assertRaises(ValueError):
                index_roots(self.ts, self.proof, strict=True)
            node[field] = old
        self.proof["propositionRoots"]["B.1"] = "X"
        with self.assertRaises(ValueError):
            index_roots(self.ts, self.proof, strict=True)
