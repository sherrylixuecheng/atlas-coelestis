import json
from pathlib import Path
import subprocess
import tempfile
import time
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import comparator as c  # noqa: E402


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
            c.record_result(Path(d), "QM-02", self.config, result, time.monotonic(), "b"*64)
            raw = next(Path(d).glob("*.json")).read_bytes()
        configs = {"QM-02": self.config}
        tid, entry = ledger.public_entry(raw, configs)
        self.assertEqual(tid, "QM-02")
        self.assertEqual(entry["receipt_sha256"], hashlib.sha256(raw).hexdigest())
        self.assertNotIn("private", json.dumps(entry))
        self.assertTrue(ledger.matches(entry, self.config))
        self.assertFalse(ledger.matches(entry, dict(self.config, theorem_names=["other"])))
        with patch.dict(entry["lake"], sandboxed=False):
            self.assertFalse(ledger.matches(entry, self.config))
        with patch.dict(entry["lake"]["report"], kernel_reports={}):
            self.assertFalse(ledger.matches(entry, self.config))
        for path in entry["files"]:
            with patch.dict(entry["files"], {path: "c"*64}):
                # Every comparator input is part of the receipt scope, including
                # lakefile.toml which controls the comparator target and imports.
                self.assertFalse(ledger.matches(entry, self.config))
        for changes in (dict(accepted=False), dict(exit_code=1), dict(input_sha256="bad")):
            with self.assertRaises(ValueError):
                ledger.public_entry(json.dumps(dict(json.loads(raw), **changes)).encode(), configs)
