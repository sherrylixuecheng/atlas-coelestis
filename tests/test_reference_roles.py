from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from reference_roles import check_references, references, roles_for, ROLES


class Roles(unittest.TestCase):
    def setUp(self):
        self.t = dict(ref=["paper"], propositions=[dict(id="A-01.1"), dict(id="A-01.2", retired=True)])
        self.link = dict(key="paper", role="model", locator="Eq. 2", scope="finite chain")

    def check(self, *links):
        return check_references(dict(self.t, ref_roles=list(links)), {"paper": {}}, "test")

    def test_legacy_and_multiple_roles(self):
        self.assertEqual(references(self.t), [dict(key="paper", roles=[])])
        self.assertEqual(len(ROLES), 7)
        self.assertFalse(self.check(*(dict(self.link, role=r) for r in ROLES)))
        self.assertFalse(self.check(dict(self.link, propositions=["A-01.1"])))
        self.assertTrue(self.check(self.link, self.link))

    def test_invalid(self):
        for change in [dict(key="other"), dict(role="author"), dict(locator=" "), dict(scope=None),
                       dict(propositions=[]), dict(propositions=["A-01.2"]), dict(propositions=["B-01.1"])]:
            self.assertTrue(self.check(self.link | change))

    def test_role_scope_and_crosslist(self):
        link = dict(self.link, propositions=["B-03.1"])
        self.t.update(crosslist=["B-03.1"], ref_roles=[link])
        self.assertFalse(self.check(link))
        self.assertIsNone(roles_for(self.t, "paper", "A-01.1"))
        self.assertEqual(roles_for(self.t, "paper", "B-03.1"), ["model"])
        self.assertEqual(roles_for(self.t, "legacy", "A-01.1"), [])
        self.t["ref_roles"].append(dict(self.link, role="background"))
        self.assertEqual(roles_for(self.t, "paper", "A-01.1"), ["background"])

    def test_paper_index_preserves_per_theory_roles(self):
        from collections_data import collections_data
        from check_catalog import load_bib
        bib, errors = load_bib()
        self.assertFalse(errors)
        key = next(iter(bib))
        ids = ["A-01", "B-01", "C-01"]
        theories = []
        for tid, role in zip(ids, ["original", "background", None]):
            entry = dict(ref=[key], ref_roles=[dict(self.link, key=key, role=role)] if role else [])
            theories.append(dict(id=tid, references=references(entry)))
        paper, = collections_data(theories, {key: ids}, bib)["papers"]
        self.assertEqual(paper["ids"], ids)
        self.assertEqual(paper["roles"]["A-01"][0]["role"], "original")
        self.assertEqual(paper["roles"]["B-01"][0]["role"], "background")
        self.assertNotIn("C-01", paper["roles"])
