"""No real builds or user slot directories are touched."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

S = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(S))
import slot_admission as slots


class AdmissionTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)

    def test_memory_controls_admission_even_at_high_load(self):
        with patch.object(slots.os, "getloadavg", return_value=(80, 70, 60)):
            for level, expected in [("normal", 5), ("warning", 5), ("critical", 3), ("unknown", 5)]:
                with patch.object(slots, "memory_level", return_value=level), \
                        patch.dict(os.environ, {"ATLAS_SLOT_PRIORITY": ""}):
                    self.assertEqual(slots.current_limit(), expected)
                    os.environ["ATLAS_SLOT_PRIORITY"] = "background"
                    self.assertEqual(slots.current_limit(), expected - 1)
        with patch.object(slots.sys, "platform", "darwin"):
            with patch.object(slots.subprocess, "check_output", side_effect=PermissionError):
                self.assertEqual(slots.memory_level(), "unknown")
            with patch.object(slots.subprocess, "check_output", return_value="2\n"):
                self.assertEqual(slots.memory_level(), "warning")

    def test_live_high_slots_count_during_drain(self):
        for i in (2, 3, 4, 7, 8):
            p = self.root / f"slot{i}"
            p.mkdir()
            (p / "pid").write_text(str(os.getpid()))
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 5))
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 6))
        for i in (2, 3, 4, 7, 8):
            self.assertEqual((self.root / f"slot{i}/pid").read_text(), str(os.getpid()))

    def test_no_reclaim_when_pid_probe_denied(self):
        p = self.root / "slot1"
        p.mkdir()
        (p / "pid").write_text("789")
        with patch.object(slots.os, "kill", side_effect=PermissionError):
            self.assertIsNone(slots.reserve(self.root, os.getpid(), 1))
        self.assertEqual((p / "pid").read_text(), "789")

    def test_fifo_survives_reordered_polls_and_drops_exited_waiters(self):
        live = {100, 200, 300, 400}

        def probe(pid, _signal):
            if pid not in live:
                raise ProcessLookupError

        with patch.object(slots.os, "kill", side_effect=probe):
            occupied = slots.reserve(self.root, 100, 1)
            self.assertIsNone(slots.reserve(self.root, 400, 1))
            self.assertIsNone(slots.reserve(self.root, 200, 1))
            self.assertIsNone(slots.reserve(self.root, 300, 1, wait=False))
            live.remove(400)
            (occupied / "pid").unlink()
            occupied.rmdir()
            self.assertIsNone(slots.reserve(self.root, 300, 1))
            self.assertEqual(list(slots.read_queue(self.root)), ["200", "300"])
            self.assertEqual(slots.reserve(self.root, 200, 1).name, "slot1")
            self.assertEqual(list(slots.read_queue(self.root)), ["300"])

    def test_restricted_background_waiter_leaves_foreground_available(self):
        with patch.object(slots.os, "kill"):
            holder = slots.reserve(self.root, 100, 5, shared=True, background=True)
            self.assertEqual(holder.name, "slot5")
            self.assertIsNone(slots.reserve(self.root, 200, 5, shared=True, background=True))
            self.assertEqual(slots.reserve(self.root, 300, 5, shared=True).name, "slot1")
            self.assertEqual(list(slots.read_queue(self.root)), ["200"])

    def test_shared_background_slot_and_batch_lease(self):
        for i in range(1, 5):
            slot = slots.reserve(self.root, os.getpid(), 5, shared=True)
            self.assertEqual(slot.name, f"slot{i}")
        upcoming = self.root / "background-next.pid"
        upcoming.write_text(str(os.getpid()))
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 5, shared=True))
        lease = self.root / "background-lease.pid"
        lease.write_text(str(os.getpid()))
        upcoming.unlink()
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 5, shared=True))
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 5, shared=True, background=True))
        self.assertIsNone(slots.reserve(
            self.root, os.getpid(), 3, shared=True, background=True, lease=str(os.getpid())
        ))
        slot = slots.reserve(
            self.root, os.getpid(), 5, shared=True, background=True, lease=str(os.getpid())
        )
        self.assertEqual(slot.name, "slot5")
        self.assertIsNone(slots.reserve(
            self.root, os.getpid(), 5, shared=True, background=True, lease=str(os.getpid())
        ))
        (slot / "pid").unlink()
        slot.rmdir()
        lease.unlink()
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 3, shared=True))
        upcoming.write_text("98765")
        real_kill = os.kill

        def probe(pid, signal):
            if pid == 98765:
                raise ProcessLookupError
            return real_kill(pid, signal)

        with patch.object(slots.os, "kill", side_effect=probe):
            self.assertEqual(slots.reserve(self.root, os.getpid(), 5, shared=True).name, "slot5")
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 5, shared=True, background=True))

    def test_shared_alias_and_legacy_drain(self):
        primary = Path("/tmp/atlas-slots").resolve()
        legacy = Path.home() / ".cache/atlas-coelestis/lean-slots"
        self.assertEqual(slots.shared_pools(legacy), (primary, (legacy.resolve(),)))
        self.assertEqual(slots.shared_pools(primary), (primary, (legacy.resolve(),)))
        self.assertEqual(slots.shared_pools(self.root), (self.root.resolve(), ()))
        old = self.root / "old"
        old.mkdir()
        for i in range(1, 4):
            p = old / f"slot{i}"
            p.mkdir()
            (p / "pid").write_text(str(os.getpid()))
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 3, (old,)))
        self.assertEqual(slots.reserve(self.root, os.getpid(), 4, (old,)).name, "slot1")
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 4, (old,)))
        for i in range(1, 4):
            self.assertEqual((old / f"slot{i}/pid").read_text(), str(os.getpid()))

    def test_simultaneous_admission_and_old_six_slot_maintenance(self):
        # Keep owners alive until all contenders have reported.
        code = """import os, sys
from pathlib import Path
from slot_admission import reserve
sys.stdin.readline()
print(reserve(Path(sys.argv[1]), os.getpid(), 8, shared=True), flush=True)
sys.stdin.readline()
"""
        jobs = []
        try:
            for _ in range(12):
                jobs.append(subprocess.Popen([sys.executable, "-B", "-c", code, self.root],
                    cwd=S, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
            for job in jobs:
                job.stdin.write("go\n")
                job.stdin.flush()
            answers = [job.stdout.readline().strip() for job in jobs]
            self.assertEqual(answers.count("None"), 7)
            self.assertEqual(set(answers) - {"None"}, {str(self.root / f"slot{i}") for i in range(1, 6)})
            self.assertIsNone(slots.reserve(self.root, os.getpid(), 0))
        finally:
            for job in jobs:
                job.stdin.close()
                job.wait(timeout=10)
                job.stdout.close()
        # All contenders exited. Six slots reserved by an old cache worker block new admissions.
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 0))
        self.assertEqual(list(self.root.iterdir()), [])
        for i in range(1,7):
            p = self.root / f"slot{i}"
            p.mkdir()
            (p / "pid").write_text(str(os.getpid()))
        self.assertIsNone(slots.reserve(self.root, os.getpid(), 8))
