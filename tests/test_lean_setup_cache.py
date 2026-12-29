import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import lean_setup_cache as cache


class SetupCacheTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.slots = self.root / "slots"
        self.enterContext(patch.object(cache, "SLOTS", self.slots))
        self.enterContext(patch.object(cache, "IR", self.root))
        self.source = self.root / "Example.setup.json"
        self.source.write_bytes(b'{"importArts":{}}')
        self.packed = self.root / "Example.setup.json.gz"

    def test_round_trip_and_regeneration(self):
        (self.root / "Example.olean").write_bytes(b"untouched")
        (self.root / "Link.setup.json").symlink_to(self.source)
        self.assertEqual(list(cache.candidates(False)), [(self.source, self.packed)])
        cache.convert(self.source, self.packed, False)
        self.source.write_bytes(b"new")
        self.assertEqual(list(cache.candidates(True)), [])
        self.assertEqual(list(cache.candidates(False)), [(self.source, self.packed)])
        with self.assertRaises(FileExistsError):
            cache.convert(self.packed, self.source, True)
        cache.convert(self.source, self.packed, False)
        self.assertFalse(self.source.exists())
        cache.convert(self.packed, self.source, True)
        self.assertEqual(self.source.read_bytes(), b"new")
        self.assertEqual((self.root / "Example.olean").read_bytes(), b"untouched")

    def test_archive_symlink_is_never_replaced(self):
        self.packed.symlink_to(self.source)
        self.assertEqual(list(cache.candidates(False)), [])
        with self.assertRaises(FileExistsError):
            cache.convert(self.source, self.packed, False)
        self.assertTrue(self.packed.is_symlink())

    def test_failed_refresh_preserves_both_files(self):
        self.packed.write_bytes(b"previous")
        with patch.object(cache.hashlib, "file_digest", side_effect=OSError):
            with self.assertRaises(OSError):
                cache.convert(self.source, self.packed, False)
        self.assertEqual(self.packed.read_bytes(), b"previous")
        self.assertEqual(self.source.read_bytes(), b'{"importArts":{}}')

    def test_busy_slot_keeps_owner(self):
        active = self.slots / "slot3"
        active.mkdir(parents=True)
        with self.assertRaises(SystemExit), cache.idle_slots():
            self.fail("busy")
        self.assertEqual(list(self.slots.iterdir()), [active])

    def test_cache_excludes_all_dynamic_slots(self):
        with patch.object(cache.subprocess, "check_output", return_value=""):
            with cache.idle_slots():
                for i in range(1, 9):
                    with self.assertRaises(FileExistsError):
                        (self.slots / f"slot{i}").mkdir()
            for i in (6, 7, 8):
                active = self.slots / f"slot{i}"
                active.mkdir()
                (active / "pid").write_text("other")
                with self.assertRaises(SystemExit), cache.idle_slots():
                    self.fail("active owner ignored")
                self.assertEqual((active / "pid").read_text(), "other")
                self.assertEqual(list(self.slots.iterdir()), [active])
                (active / "pid").unlink()
                active.rmdir()

    def test_standalone_build_blocks_conversion(self):
        with patch.object(cache.subprocess, "check_output", return_value="/bin/lake\n"):
            with self.assertRaises(SystemExit), cache.idle_slots():
                self.fail("busy")
        self.assertEqual(list(self.slots.iterdir()), [])

    def test_damaged_archive_preserved(self):
        self.source.unlink()
        self.packed.write_bytes(b"broken")
        with self.assertRaises(OSError):
            cache.convert(self.packed, self.source, True)
        self.assertFalse(self.source.exists())
        self.assertTrue(self.packed.exists())
