import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from kg_explore import boundary_probe, frontier, learning_order, retrieval


class ExploreTests(unittest.TestCase):
    def test_all_branches_and_known(self):
        graph = {k: {"depends": list(v)} for k, v in {"A":"BC", "B":"D", "C":"D", "D":""}.items()}
        self.assertEqual(learning_order(graph, "A"), ["D", "B", "C", "A"])
        self.assertEqual(learning_order(graph, "A", ["B"]), ["D", "C", "A"])
        self.assertEqual(learning_order(graph, "A", ["A"]), [])
        graph["D"]["depends"] = ["A"]
        with self.assertRaises(ValueError):
            learning_order(graph, "A")
        with self.assertRaises(ValueError):
            learning_order(graph, "E")

    def test_priority_deduplicates_diamond(self):
        ts = {k: dict(depends=list(v), status="todo") for k,v in {"A":"BC","B":"D","C":"D","D":""}.items()}
        self.assertEqual(frontier(ts)[0], dict(id="D", blockers=[], downstream=3, downstream_todo=3))

    def test_probe(self):
        self.assertEqual(boundary_probe(6, 9, -2)["residuals"], {"ring":[0]*6, "chain":[2,0,0,0,0,2]})
        self.assertEqual(boundary_probe(beta=0)["residuals"]["chain"], [0]*6)

    def test_no_alias_and_no_boilerplate(self):
        ts = {k: dict(id=k, dir=i, propositions=[dict(id=k+".1", lean=k)]) for i,k in enumerate("ABCD")}
        roots = {k+".1":k for k in ts}
        nodes = {k:dict(kind="theorem", truncated=False, deps=["common"] + (["rare"] if k in "AB" else [])) for k in ts}
        nodes.update(common={"kind":"theorem"}, rare={"kind":"theorem"})
        proof = dict(nodes=nodes, propositionRoots=roots)
        result = retrieval(ts, proof, .5, 1)
        self.assertEqual(result["candidates"][0]["shared"], ["rare"])
        ts["A"]["depends"] = ["B"]
        self.assertEqual(retrieval(ts, proof, .5, 1)["candidates"], [])
        ts["C"]["propositions"].append(dict(id="C.2", lean="A"))
        roots["C.2"] = "A"
        self.assertEqual(retrieval(ts, proof, .5, 1)["scored_pairs"], 0)
