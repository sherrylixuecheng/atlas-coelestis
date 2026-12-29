import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import time
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import comparator as c  # noqa: E402


def freeze(directory, config):
    import sandbox_receipts as ledger
    archive = Path(directory) / "project.tar.gz"
    files = set(ledger.closure(config, ledger.tree_reader())) - {ledger.LAKEFILE_KEY}
    with tarfile.open(archive, "w:gz") as tar:
        for name in sorted(files | {"lakefile.toml"}):
            tar.add(c.ROOT / name, arcname=name)
    return ledger.bundle_reader(archive)


class ReceiptsTest(unittest.TestCase):
    def setUp(self):
        self.config = dict(c.configs())["QM-02"]
        self.report = {
            k: {"judgement": "success"} for k in (
                "resolve_dependencies", "build_challenge", "export_challenge",
                "build_solution", "export_solution", "compare_statements", "check_axioms")
        }
        self.report["kernel_reports"] = {"Lean default": {"judgement": "success"}}
        self.report["config"] = self.config.copy()
        self.data = {"sandboxed": True, "judgement": "accepted", "report": self.report}

    def test_imported_targets_bind_both_sources(self):
        import sandbox_receipts as ledger
        self.assertEqual(len(c.bound_files(self.config)), 5)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
                (root / name).write_bytes((c.ROOT / name).read_bytes())
            for tree in ("Coelestis", "CoelestisStatements"):
                folder = root / tree
                folder.mkdir()
                (folder / "A.lean").write_text(f"module\npublic import\n  {tree}.B\n")
                (folder / "B.lean").write_text(f"import {tree}.Part\n")
                (folder / "Part.lean").write_text(
                    "/- /- nested -/\ntheorem fake : True := trivial\n-/\n"
                    "namespace Q\ntheorem part : True := trivial\nend Q\n")
            config = dict(self.config, challenge_module="CoelestisStatements.A",
                          solution_module="Coelestis.A", theorem_names=["Q.part"])
            self.report["config"] = config
            result = subprocess.CompletedProcess([], 0, json.dumps(self.data), "")
            with patch.object(c, "ROOT", root), patch.object(ledger, "ROOT", root):
                bundle = freeze(root, config)
                self.assertTrue(c.record_result(root, "Q-01", config, result, time.monotonic(), bundle.digest))
                raw = next(root.glob("Q-01-*.json")).read_bytes()
                receipt = json.loads(raw)
                self.assertEqual(set(receipt["files"]), {
                    "lean-toolchain", "lake-manifest.json", "lakefile.toml",
                    "Coelestis/A.lean", "CoelestisStatements/A.lean",
                    "Coelestis/Part.lean", "CoelestisStatements/Part.lean"})
                _, entry = ledger.public_entry(raw, {"Q-01": config}, bundle)
                self.assertTrue(ledger.matches(entry, config))
                helper = root / "Coelestis/B.lean"
                before = helper.read_bytes()
                helper.write_bytes(before + b"def changed := 1\n")
                with self.assertRaisesRegex(ValueError, "dependency closure"):
                    ledger.public_entry(raw, {"Q-01": config}, bundle)
                with self.assertRaisesRegex(ValueError, "frozen"):
                    ledger.public_entry(raw, {"Q-01": config})
                helper.write_bytes(before)
                for tree in ("Coelestis", "CoelestisStatements"):
                    part = root / tree / "Part.lean"
                    original = part.read_text()
                    part.write_text(original + "-- changed\n")
                    self.assertFalse(ledger.matches(entry, config))
                    with self.assertRaises(ValueError):
                        ledger.public_entry(raw, {"Q-01": config}, bundle)
                    part.write_text(original)
                del receipt["files"]["Coelestis/Part.lean"]
                with self.assertRaises(ValueError):
                    ledger.public_entry(json.dumps(receipt).encode(), {"Q-01": config}, bundle)
                part = root / "Coelestis/Part.lean"
                for invalid in ("private theorem Q.part : True := trivial", "-- missing",
                                "theorem Q.part : True := trivial\ntheorem Q.part : True := trivial"):
                    part.write_text(invalid)
                    with self.assertRaises(ValueError):
                        c.bound_files(config)

                part.write_text(original)
                module = root / "Coelestis/A.lean"
                module.write_text(module.read_text() + "theorem Q.part : True := trivial\n")
                with self.assertRaisesRegex(ValueError, "one public declaration"):
                    c.bound_files(config)
                part.write_text("-- moved")
                with self.assertRaisesRegex(ValueError, "statement twin"):
                    c.bound_files(config)

    def test_wrong_scope_or_no_sandbox(self):
        self.assertTrue(c.valid_acceptance(self.data, self.config))
        for value in (None, {}, dict(self.data, sandboxed=False), dict(self.data, judgement="failure")):
            self.assertFalse(c.valid_acceptance(value, self.config))
        self.report["config"]["theorem_names"] = self.config["theorem_names"][:1]
        self.assertFalse(c.valid_acceptance(self.data, self.config))

    def test_missing_kernel_or_skipped_step(self):
        with patch.dict(self.report, check_axioms={"judgement": "skipped"}):
            self.assertFalse(c.valid_acceptance(self.data, self.config))
        self.report["kernel_reports"] = {}
        self.assertFalse(c.valid_acceptance(self.data, self.config))

    def test_history_keeps_nonzero_and_unparseable_reports(self):
        with tempfile.TemporaryDirectory() as d:
            for code, stdout, accepted in [(0, json.dumps(self.data), True),
                                           (1, json.dumps(self.data), False),
                                           (2, "not started", False)]:
                result = subprocess.CompletedProcess([], code, stdout, "")
                self.assertEqual(c.record_result(Path(d), "QM-02", self.config, result,
                                                 time.monotonic(), "0" * 64), accepted)
            entries = [json.loads(p.read_text()) for p in Path(d).glob("*.json")]
            self.assertEqual(len(entries), 3)
            self.assertEqual(sum(r["accepted"] for r in entries), 1)

    def test_driver_refuses_no_sandbox_receipts(self):
        with patch("sys.argv", ["comparator.py", "--run", "--no-sandbox", "--receipts", "dummy"]), \
                patch.dict("os.environ", ATLAS_INPUT_SHA256="0"*64), \
                patch("sys.stderr"), self.assertRaises(SystemExit) as rc:
            c.main()
        self.assertEqual(rc.exception.code, 2)

    def test_public_receipt_is_scoped_and_redacted(self):
        import hashlib
        import sandbox_receipts as ledger
        self.report["build_solution"]["output"] = {"stdout": "private build path"}
        with tempfile.TemporaryDirectory() as d:
            result = subprocess.CompletedProcess([], 0, json.dumps(self.data), "private diagnostic")
            bundle = freeze(d, self.config)
            c.record_result(Path(d), "QM-02", self.config, result, time.monotonic(), bundle.digest)
            raw = next(Path(d).glob("*.json")).read_bytes()
        configs = {"QM-02": self.config}
        tid, entry = ledger.public_entry(raw, configs, bundle)
        self.assertEqual(tid, "QM-02")
        self.assertEqual(entry["receipt_sha256"], hashlib.sha256(raw).hexdigest())
        self.assertNotIn("private", json.dumps(entry))
        self.assertTrue(ledger.matches(entry, self.config))
        self.assertFalse(ledger.matches(entry, dict(self.config, theorem_names=["other"])))
        with patch.dict(entry["lake"], sandboxed=False):
            self.assertFalse(ledger.matches(entry, self.config))
        with patch.dict(entry["lake"]["report"], kernel_reports={}):
            self.assertFalse(ledger.matches(entry, self.config))
        self.assertNotIn("files", entry)
        for path in entry["closure"]:
            with patch.dict(entry["closure"], {path: "c"*64}):
                # Every file in the dependency closure, the toolchain, the manifest and the
                # lakefile settings that govern it are part of the receipt scope.
                self.assertFalse(ledger.matches(entry, self.config))
        for changes in (dict(accepted=False), dict(exit_code=1), dict(input_sha256="bad")):
            with self.assertRaises(ValueError):
                ledger.public_entry(json.dumps(dict(json.loads(raw), **changes)).encode(), configs, bundle)


class SandboxReceiptsCliTest(unittest.TestCase):
    def setUp(self):
        import sandbox_receipts
        self.ledger = sandbox_receipts
        self.config = dict(c.configs())["QM-02"]
        report = {k: {"judgement": "success"} for k in c.STEPS}
        report["kernel_reports"] = {"Lean default": {"judgement": "success"}}
        report["config"] = self.config
        result = subprocess.CompletedProcess([], 0, json.dumps(
            {"sandboxed": True, "judgement": "accepted", "report": report}), "")
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        d = Path(self.dir.name)
        self.bundle = freeze(d, self.config)
        self.archive = d / "project.tar.gz"
        c.record_result(d, "QM-02", self.config, result, time.monotonic(), self.bundle.digest)
        self.good = next(d.glob("*.json"))
        self.bad = d / "bad.json"
        self.bad.write_text(json.dumps(dict(json.loads(self.good.read_text()), accepted=False)))
        (d / "broken.json").write_text("{not json")
        self.out = d / "linux.json"
        patch.object(self.ledger, "LEDGER", self.out).start()
        self.addCleanup(patch.stopall)

    def run_main(self, *argv):
        with patch("sys.argv", ["sandbox_receipts.py", *map(str, argv)]), \
                patch("sys.stdout"), patch("sys.stderr") as err:
            self.ledger.main()
        return "".join(call.args[0] for call in err.write.call_args_list)

    def test_bad_receipts_are_skipped_with_warnings(self):
        d = Path(self.dir.name)
        err = self.run_main("--bundle", self.archive, self.bad, d / "broken.json", self.good, d / "absent.json")
        self.assertEqual(err.count("skipped "), 3)
        self.assertIn("Skipped 3 of 4 receipts", err)
        alone = json.loads(self.out.read_text())
        self.out.unlink()
        self.run_main("--bundle", self.archive, self.good)
        self.assertEqual(alone, json.loads(self.out.read_text()))
        self.assertEqual(list(alone["verified"]), ["QM-02"])

    def test_missing_or_wrong_bundle_leaves_ledger_untouched(self):
        self.run_main("--bundle", self.archive, self.good)
        original = self.out.read_bytes()
        with self.assertRaises(SystemExit):
            self.run_main(self.good)
        with tarfile.open(self.archive, "w:gz"):
            pass
        with self.assertRaises(SystemExit):
            self.run_main("--bundle", self.archive, self.good)
        self.assertEqual(self.out.read_bytes(), original)

    def test_catalogue_counts_only_matching_closures(self):
        import check_catalog
        self.run_main("--bundle", self.archive, self.good)
        theory = dict(id="QM-02", module=self.config["solution_module"].split(".", 1)[1],
                      lean=self.config["theorem_names"])
        self.assertEqual(check_catalog.verified_count([theory], self.out), 1)
        self.assertEqual(check_catalog.verified_count([dict(theory, lean=["other"])], self.out), 0)
        ledger = json.loads(self.out.read_text())
        entry = ledger["verified"]["QM-02"]
        entry["closure"]["lean-toolchain"] = "0" * 64
        self.out.write_text(json.dumps(ledger))
        self.assertEqual(check_catalog.verified_count([theory], self.out), 0)
        del entry["closure"]
        entry["files"] = json.loads(self.good.read_text())["files"]
        self.out.write_text(json.dumps(ledger))
        self.assertEqual(check_catalog.verified_count([theory], self.out), 0)
        self.run_main("--rebind", "--bundle", self.archive)
        self.assertEqual(check_catalog.verified_count([theory], self.out), 1)

    def test_gap_list_lists_targets_without_matching_receipt(self):
        configs = [("QM-02", self.config), ("QM-05", dict(c.configs())["QM-05"])]
        text = self.ledger.gap_list(configs, {})
        self.assertIn("- Missing Linux receipts: **2**\n", text)
        self.assertTrue(text.endswith("## Missing theory IDs\n\n- `QM-02`\n- `QM-05`\n"))
        _, entry = self.ledger.public_entry(self.good.read_bytes(), dict(configs), self.bundle)
        text = self.ledger.gap_list(configs, {"QM-02": entry})
        self.assertIn("**1**", text)
        self.assertNotIn("`QM-02`", text)
        # A stale receipt (other theorem names) does not close the gap.
        stale = [("QM-02", dict(self.config, theorem_names=["other"]))]
        self.assertIn("`QM-02`", self.ledger.gap_list(stale, {"QM-02": entry}))

    def test_gap_list_mode_writes_file_and_refuses_receipts(self):
        target = Path(self.dir.name) / "gaps.md"
        with patch.object(self.ledger, "GAP_LIST", target), \
                patch.object(self.ledger.comparator, "configs", lambda: iter([("QM-02", self.config)])):
            self.run_main("--gap-list")
            self.assertIn("- `QM-02`", target.read_text())
            with self.assertRaises(SystemExit):
                self.run_main("--gap-list", self.good)


class ClosureBindingTest(unittest.TestCase):
    """Receipts bind the dependency closure: imported edits invalidate, unrelated edits do not."""

    def setUp(self):
        import sandbox_receipts
        self.ledger = sandbox_receipts
        self.files = {
            "lean-toolchain": b"leanprover/lean4:v4.37.0-rc2\n",
            "lake-manifest.json": b"{}",
            "lakefile.toml": (b'name = "Coelestis"\n[[lean_lib]]\nname = "Coelestis"\n'
                              b'[[lean_lib]]\nname = "CoelestisStatements"\n'
                              b'[[lean_lib]]\nname = "CoelestisShared"\nglobs = ["CoelestisShared.+"]\n'
                              b'[[lean_lib]]\nname = "Other"\nsrcDir = "vendor/Other"\n'),
            "Coelestis/A.lean": b"import Mathlib.Data.Real.Basic\nimport CoelestisShared.B\n/-! doc\nimport Fake -/\ntheorem t : True := trivial\n",
            "CoelestisStatements/A.lean": b"module\nimport Mathlib\ntheorem t : True := sorry\n",
            "CoelestisShared/B.lean": b"import Mathlib\ndef b := 1\n",
            "Coelestis/Unrelated.lean": b"def u := 1\n",
            "vendor/Other/Other.lean": b"def o := 1\n",
        }
        self.config = {"challenge_module": "CoelestisStatements.A", "solution_module": "Coelestis.A"}

    def snapshot(self, **edits):
        files = dict(self.files, **{k.replace("__", "/").replace("_dot_", "."): v for k, v in edits.items()})
        return self.ledger.closure(self.config, files.get)

    def test_closure_contents(self):
        got = self.snapshot()
        self.assertEqual(set(got), {"lean-toolchain", "lake-manifest.json", self.ledger.LAKEFILE_KEY,
                                    "Coelestis/A.lean", "CoelestisStatements/A.lean", "CoelestisShared/B.lean"})

    def test_imported_edit_invalidates(self):
        self.assertNotEqual(self.snapshot(), self.snapshot(CoelestisShared__B_dot_lean=b"def b := 2\n"))

    def test_multiline_public_import_includes_following_imports(self):
        self.files["CoelestisShared/B.lean"] = (
            b"module\npublic import\n  Other\nimport\n  Coelestis.Unrelated\n"
            b"def b := 1\n-- import Fake\n")
        base = self.snapshot()
        self.assertIn("vendor/Other/Other.lean", base)
        self.assertIn("Coelestis/Unrelated.lean", base)
        self.assertNotEqual(base, self.snapshot(vendor__Other__Other_dot_lean=b"def o := 2\n"))

    def test_unrelated_edits_keep_binding(self):
        base = self.snapshot()
        self.assertEqual(base, self.snapshot(Coelestis__Unrelated_dot_lean=b"def u := 2\n"))
        lake = self.files["lakefile.toml"] + b'[[lean_lib]]\nname = "New"\nsrcDir = "vendor/New"\n'
        self.assertEqual(base, self.snapshot(lakefile_dot_toml=lake))

    def test_relevant_lakefile_change_invalidates(self):
        lake = self.files["lakefile.toml"].replace(b'name = "Coelestis"\n[[', b'name = "Coelestis"\n[leanOptions]\nautoImplicit = true\n[[', 1)
        self.assertNotEqual(self.snapshot(), self.snapshot(lakefile_dot_toml=lake))

    def test_unresolved_local_import_is_an_error(self):
        with self.assertRaises(ValueError):
            self.snapshot(CoelestisShared__B_dot_lean=b"import CoelestisShared.Missing\n")
