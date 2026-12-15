"""Regression checks for pinned upstream links after source extraction."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_catalog import upstream_line, upstream_path  # noqa: E402


class UpstreamLineTests(unittest.TestCase):
    def test_fep_retained_declarations_link_to_original_lines(self):
        path = "FepSketches/helmholtz_ao_ness.lean"
        for local, original in ((167, 188), (228, 249), (302, 323)):
            with self.subTest(local=local):
                self.assertEqual(upstream_line("FepStationaryCurrent", path, local), original)

    def test_added_text_has_no_upstream_anchor(self):
        with self.assertRaisesRegex(ValueError, "No upstream line"):
            upstream_line("FepStationaryCurrent", "FepSketches/helmholtz_ao_ness.lean", 3)

    def test_loom_port_and_unchanged_declarations(self):
        path = "LoomSciPhys/ThreeSpinHeisenberg.lean"
        for local, original in ((170, 169), (193, 192), (93, 92)):
            with self.subTest(local=local):
                self.assertEqual(upstream_line("LoomSciPhys", path, local), original)

    def test_git_style_patch_paths(self):
        self.assertEqual(upstream_line("KrylovJacobiChain", "Krylov/Qubit.lean", 356), 356)

    def test_unpatched_library_keeps_local_line(self):
        self.assertEqual(upstream_line("OtherLibrary", "Example.lean", 12), 12)

    def test_upstream_roots_for_selected_modules(self):
        self.assertEqual(upstream_path("GarryNS3D", "LerayEnergyLaw3D.lean"),
                         "formal_proofs_mathlib/LerayEnergyLaw3D.lean")
        self.assertEqual(upstream_path("LgtGaugeIncidence", "LgtRecoverabilityWilsonV2.lean"),
                         "lean/LgtRecoverabilityWilsonV2.lean")


if __name__ == "__main__":
    unittest.main()
