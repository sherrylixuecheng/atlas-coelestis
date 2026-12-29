import subprocess
import sys
import json
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import comparator


class ComparatorSelectionTest(unittest.TestCase):
    def test_partial_publish_preserves_live_configs_and_running_snapshot(self):
        cfg = comparator.theory_config({"module": "Dir.X", "lean": ["Coelestis.Dir.x"]})
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            with patch.object(comparator, "OUT", out), patch.object(comparator, "ROOT", out):
                live = {"XX-1": cfg, "XX-2": cfg}
                with patch.object(comparator, "configs", return_value=live.items()):
                    comparator.publish_configs([])
                (out / "XX-1.1.json").write_text(json.dumps(cfg))
                (out / "XX-3.json").write_text("{}")

                def running(cmd, **kwargs):
                    snapshot = Path(cmd[2].split("=", 1)[1])
                    self.assertTrue((out / "XX-2.json").exists())
                    with patch.object(comparator, "configs", return_value=[("XX-2", cfg)]):
                        comparator.publish_configs([])
                    self.assertFalse((out / "XX-1.json").exists())
                    self.assertEqual(json.loads(snapshot.read_text()), cfg)
                    return subprocess.CompletedProcess(cmd, 0)

                with patch.object(comparator, "configs", return_value=live.items()), \
                     patch("sys.argv", ["comparator.py", "--run", "XX-1"]), \
                     patch.object(comparator.subprocess, "run", side_effect=running):
                    with self.assertRaises(SystemExit) as result:
                        comparator.main()
                    self.assertEqual(result.exception.code, 0)
                self.assertEqual({p.name for p in out.glob("*.json")}, {"XX-2.json", "XX-3.json"})
                self.assertFalse(list(out.glob(".run-*")))

    def test_catalogue_read_after_lock_and_empty_catalogue_preserves_files(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            existing = out / "XX-1.json"
            existing.write_text(json.dumps(comparator.theory_config({"module": "Dir.X", "lean": ["x"]})))
            with patch.object(comparator, "OUT", out), patch.object(comparator.fcntl, "flock") as lock:
                def read_catalogue():
                    lock.assert_called_once()
                    return []

                with patch.object(comparator, "configs", side_effect=read_catalogue):
                    with self.assertRaisesRegex(SystemExit, "Empty comparator catalogue"):
                        comparator.publish_configs([])
            self.assertTrue(existing.exists())

    def test_unknown_id_fails_without_running_lean(self):
        with tempfile.TemporaryDirectory() as directory, \
             patch.object(comparator, "OUT", Path(directory)), \
             patch.object(comparator, "configs", return_value=[("XX-1", {})]), \
             patch.object(comparator.subprocess, "run") as run, \
             patch("sys.argv", ["comparator.py", "--run", "NOT-A-THEORY"]):
            with self.assertRaisesRegex(SystemExit, "NOT-A-THEORY"):
                comparator.main()
            run.assert_not_called()

    def test_partial_entry_with_assembly_is_compared(self):
        text = """
[[theory]]
id = "XX-1"
status = "proved-partial"
module = "Dir.XAssembly"
lean = ["Coelestis.Dir.x"]

[[theory]]
id = "XX-2"
status = "proved-partial"
"""
        self.assertEqual([i for i, _ in comparator.catalog_configs(text)], ['XX-1'])


if __name__ == '__main__':
    unittest.main()
