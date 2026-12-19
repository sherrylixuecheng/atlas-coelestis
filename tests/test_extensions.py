"""Coverage and ownership of scientific extensions are independent."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_catalog import check_declaration_ownership, check_port, draft_sources
from graph import fully_covered
from export_editions import snapshot, same_state
from kg_export import check_sky
from readme_progress import source_rows


class ExtensionTests(unittest.TestCase):
    def test_pending_port_needs_vendored_theorem(self):
        ref = "bgv-lean:BGV.General#bgv_null_incomplete_avg"
        sources = {"bgv-lean": []}
        port = dict(status="port-pending", port_sources=[ref])
        self.assertIsNone(check_port(port, sources))
        self.assertFalse(fully_covered(port))
        for patch in ({"from": [ref]}, dict(status="todo"), dict(port_sources=[]),
                      dict(port_sources=[ref, ref]), dict(port_sources=[ref + "_missing"]),
                      dict(port_sources=["bgv-lean:BGV.General"]), dict(propositions=[])):
            self.assertTrue(check_port({**port, **patch}, sources))

    def setUp(self):
        self.parent = dict(id="P", status="imported-improved", coverage="partial",
                           crosslist=["A.1"], extensions=["A.1"],
                           propositions=[dict(id="P.1", lean="Original", source="lib:M")])
        self.owner = dict(id="A", status="proved", contribution="derived", lean=["New"],
                          propositions=[dict(id="A.1", lean="New")])
        self.catalog = {"P": self.parent, "A": self.owner}

    def test_distinct_credits_and_coverage(self):
        self.assertEqual(check_declaration_ownership(self.catalog), [])
        self.assertFalse(fully_covered(self.parent))
        self.parent["coverage"] = "full"
        self.assertTrue(fully_covered(self.parent))
        self.assertEqual(source_rows(self.catalog.values(), [dict(id="lib", plan="vendored")]),
                         [("lib", "vendored", [1, 0], 1)])
        for key in ("coverage", "extensions"):
            sky = dict(self.parent)
            del sky[key]
            with self.assertRaisesRegex(ValueError, key):
                check_sky(self.parent, 1, sky, "test")

    def test_statement_extension_coverage(self):
        self.parent["status"] = "imported-statement-extended"
        self.assertEqual(check_declaration_ownership(self.catalog), [])
        self.assertFalse(fully_covered(self.parent))
        self.parent["coverage"] = "full"
        self.assertTrue(fully_covered(self.parent))
        self.parent["propositions"] = []
        self.assertTrue(check_declaration_ownership(self.catalog))

    def test_archive_detects_scope_change(self):
        partial = snapshot([self.parent])
        self.assertTrue(same_state(partial, snapshot([self.parent])))
        self.assertFalse(same_state(partial, snapshot([{**self.parent, "coverage": "full"}])))
        self.assertEqual(snapshot([self.owner]), {"statuses": {"A": "proved"}})

    def test_partial_local_requires_an_admitted_owner(self):
        parent = dict(id="P", status="proved-partial", crosslist=["A.1"])
        catalog = {"P": parent, "A": self.owner}
        self.assertFalse(fully_covered(parent))
        self.assertEqual(check_declaration_ownership(catalog), [])
        for status in ("stated", "imported", "proof-written"):
            self.owner["status"] = status
            self.assertTrue(check_declaration_ownership(catalog))
        self.assertTrue(check_declaration_ownership({"P": dict(parent, crosslist=[])}))

    def test_draft_files_are_not_admission(self):
        import tempfile
        from unittest.mock import patch
        draft = dict(status="proof-written", draft_modules=["Foo.Bar"])
        self.assertFalse(fully_covered(draft))
        with tempfile.TemporaryDirectory() as tmp, patch("check_catalog.ROOT", Path(tmp)):
            for tree in ("CoelestisStatements", "CoelestisTest", "Coelestis"):
                path = Path(tmp) / tree / "Foo/Bar.lean"
                path.parent.mkdir(parents=True)
                path.write_text("theorem test : True := by sorry")
            with self.assertRaises(ValueError):
                draft_sources(draft)
            path.write_text("/- no sorry here -/\ntheorem test : True := by trivial")
            self.assertEqual(draft_sources(draft), [path])
            improved = dict(draft, status="imported-improved", coverage="partial")
            self.assertEqual(draft_sources(improved), [path])
            with self.assertRaisesRegex(ValueError, "draft or partial"):
                draft_sources(dict(improved, coverage="full"))
            for modules in ([], ["../Foo"], ["Foo.Unknown"], ["Foo.Bar", "Foo.Bar"]):
                with self.assertRaises(ValueError):
                    draft_sources(dict(draft, draft_modules=modules))

    def test_invalid_parent(self):
        for patch in (dict(coverage="unknown"), dict(extensions=[]), dict(extensions=["P.1"]),
                      dict(extensions=["A.1", "A.1"]), dict(crosslist=[]), dict(propositions=[]),
                      dict(by="upstream"), dict(status="imported-partial")):
            with self.subTest(patch=patch):
                self.assertTrue(check_declaration_ownership({**self.catalog, "P": {**self.parent, **patch}}))

    def test_only_active_local_proofs(self):
        for patch in (dict(contribution="wrapper"), dict(status="stated"), dict(lean=[]),
                      dict(propositions=[dict(id="A.1", retired=True)]),
                      dict(propositions=[dict(id="A.1", lean="New", source="lib:X")])):
            with self.subTest(patch=patch):
                self.assertTrue(check_declaration_ownership({**self.catalog, "A": {**self.owner, **patch}}))
