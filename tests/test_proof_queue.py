import tempfile
import unittest
from pathlib import Path

from scripts.check_proof_queue import check


class ProofQueueCheckTests(unittest.TestCase):
    def test_missing_local_queue_is_allowed(self):
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(check(Path(directory) / "missing.md"), [])

    def test_auditable_row_requires_owner_and_date(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "queue.md"
            path.write_text(
                "| ID | Draft module | Owner | Status | Last checked | Scope |\n"
                "|---|---|---|---|---|---|\n"
                "| QI-01 | Foo | | claimed | 2026-12-20 | finite |\n",
                encoding="utf-8",
            )
            errors = check(path)
            self.assertTrue(any("Owner is empty" in error for error in errors))

    def test_legacy_local_table_does_not_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "queue.md"
            path.write_text(
                "| ID | Draft module | Draft author | Scope |\n"
                "|---|---|---|---|\n"
                "| QI-01 | Foo | agent | finite |\n",
                encoding="utf-8",
            )
            self.assertEqual(check(path), [])
