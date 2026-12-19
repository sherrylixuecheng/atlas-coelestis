"""Offline regression checks for the upstream admission workflow."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SURVEY = ROOT / "scripts/survey"
sys.path.insert(0, str(SURVEY))
import admit  # noqa: E402


class ImportTests(unittest.TestCase):
    def test_replay_unchanged_source(self):
        r, lib = admit.load_recipe(SURVEY / "ising.toml")
        files = admit.collect(r, lib, ROOT / "vendor" / lib["id"])
        self.assertEqual(admit.proposal(r, lib, files), {})
        self.assertEqual([p["line"] for p in r["proposition"]], [546, 440])

    def test_reject_unknown_pin_before_fetch(self):
        with tempfile.TemporaryDirectory() as d:
            recipe = Path(d) / "input.toml"
            s = (SURVEY / "blasius.toml").read_text()
            recipe.write_text(s.replace("3d8b55c3", "00000000"))
            with self.assertRaisesRegex(ValueError, "release|commit"):
                admit.load_recipe(recipe)

    def test_ambiguous_and_unproved_declarations(self):
        for body, reason in (
            ("theorem a : True := by sorry", "manual proof audit"),
            ("axiom a : True", "manual proof audit"),
            ("private theorem exists_isTestBlasiusSol : True := trivial", "Missing or ambiguous"),
            ("theorem exists_isTestBlasiusSol : True := trivial\n" * 2, "Missing or ambiguous"),
        ):
            with self.subTest(body=body), tempfile.TemporaryDirectory() as d:
                tree = Path(d)
                r, lib = self.new_recipe(tree)
                (tree / "LICENSE").write_text("MIT License")
                (tree / "lean-toolchain").write_text("leanprover/lean4:v4.35.0")
                (tree / "TestBlasius.lean").write_text("namespace TestBlasius\n" + body)
                with self.assertRaisesRegex(ValueError, reason):
                    admit.collect(r, lib, tree)

    def test_pinned_physical_imports(self):
        for name in ("blasius", "chemlib-wyman", "leanpf", "hubbard", "zeroone-crnt", "fracture", "leansolid", "formalchem-pde"):
            with self.subTest(recipe=name):
                r, lib = admit.load_recipe(SURVEY / (name + ".toml"))
                self.assertEqual(lib["plan"], "vendored")
                files = admit.collect(r, lib, ROOT / "vendor" / lib["id"])
                self.assertEqual(admit.proposal(r, lib, files), {})

    def new_recipe(self, tree):
        recipe = tree / "new.toml"
        text = (SURVEY / "blasius.toml").read_text().replace("BlasiusWeyl", "TestNewPhysicalLibrary")
        text = text.replace("FL-26", "FL-99998").replace("Blasius", "TestBlasius")
        recipe.write_text(
            text
            + '\n[upstream]\nrepo = "https://github.com/example/test-new-physical-library"\nlicense="MIT"\npin="v4.35.0"\n'
        )
        return admit.load_recipe(recipe)

    def test_written_anchor_and_patch_in_scratch_repo(self):
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            r, lib = self.new_recipe(tree)
            (tree / "lean-toolchain").write_text("leanprover/lean4:v4.35.0")
            (tree / "LICENSE").write_text("MIT License")
            (tree / "TestBlasius.lean").write_text(
                "namespace TestBlasius\ntheorem exists_isTestBlasiusSol : True := trivial\ntheorem IsTestBlasiusSol.unique : True := trivial\nend TestBlasius\n"
            )
            files = admit.collect(r, lib, tree)
            self.assertTrue(r["proposition"][1]["source"].endswith("#IsTestBlasiusSol.unique"))
            edits = admit.proposal(r, lib, files)
            self.assertIn(b'plan = "vendored"', edits["census/libraries.toml"])
            scratch = tree / "scratch"
            scratch.mkdir()
            for path in edits:
                if (ROOT / path).exists():
                    (scratch / path).parent.mkdir(parents=True, exist_ok=True)
                    (scratch / path).write_bytes((ROOT / path).read_bytes())
            work = tree / "diff"
            work.mkdir()
            with patch.object(admit, "ROOT", scratch):
                diff = admit.make_patch(edits, work)
            subprocess.run(["git", "apply", "-p1", "-"], cwd=scratch, input=diff, check=True)
            for path, data in edits.items():
                self.assertEqual((scratch / path).read_bytes(), data)

    def test_full_sha256_pin(self):
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            recipe, _ = self.new_recipe(tree)
            path = tree / "new.toml"
            source = path.read_text()
            self.assertIn(recipe["commit"], source)
            path.write_text(source.replace(recipe["commit"], "b" * 64))
            self.assertEqual(admit.load_recipe(path)[0]["commit"], "b" * 64)
            path.write_text(source.replace(recipe["commit"], "b" * 63))
            with self.assertRaisesRegex(ValueError, "full commit"):
                admit.load_recipe(path)

    def test_new_public_library(self):
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            r, lib = self.new_recipe(tree)
            with patch.object(admit.subprocess, "check_output", return_value=b'{"private":true}'):
                with self.assertRaisesRegex(ValueError, "visibility"):
                    admit.collect(r, lib)
            (tree / "LICENSE").write_text("MIT License")
            (tree / "lean-toolchain").write_text("leanprover/lean4:v4.35.0")
            (tree / "TestBlasius.lean").write_text(
                "namespace TestBlasius\ntheorem exists_isTestBlasiusSol : True := trivial\ntheorem IsTestBlasiusSol.unique : True := trivial\nend TestBlasius\n"
            )
            files = admit.collect(r, lib, tree)
            changes = admit.proposal(r, lib, files)
            self.assertEqual("docs/proposition-review/titles.json" in changes,
                             (ROOT / "docs/proposition-review").exists())
            r["proposition"][0]["title"] = "wrong"
            with self.assertRaisesRegex(ValueError, "Resolve title discrepancies"):
                admit.proposal(r, lib, files)
            self.assertIn("census/raw/upstream_TestNewPhysicalLibrary.json", changes)
            self.assertNotIn("vendor/TestNewPhysicalLibrary/lean-toolchain", changes)
            self.assertNotIn(b'by="', changes["catalog/44_ContinuumMechanics.toml"].splitlines()[-2])

    def test_custom_axiom_is_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            with (
                patch.object(admit.subprocess, "check_output", return_value="/tmp"),
                patch.object(
                    admit.subprocess,
                    "run",
                    return_value=subprocess.CompletedProcess(
                        [], 0, stdout="'test' depends on axioms: [propext, bad]\n"
                    ),
                ),
            ):
                with self.assertRaisesRegex(ValueError, "Unverified axioms"):
                    admit.verify({"modules": [], "proposition": [{"lean": "test"}]}, Path(d))

    def test_only_selected_modules_and_transitive_dependencies(self):
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            r, lib = self.new_recipe(tree)
            r["modules"] = ["Base", "Support", "TestBlasius"]
            r["notices"] = ["NOTICE"]
            (tree / "LICENSE").write_text("MIT License")
            (tree / "NOTICE").write_text("Original author")
            (tree / "lean-toolchain").write_text("leanprover/lean4:v4.35.0")
            (tree / "Base.lean").write_text("import Mathlib")
            (tree / "Support.lean").write_text("module\npublic import Base")
            (tree / "TestBlasius.lean").write_text(
                "/- import Extra -/\nimport Support\nnamespace TestBlasius\n"
                "theorem exists_isTestBlasiusSol : True := trivial\n"
                "theorem IsTestBlasiusSol.unique : True := trivial\nend TestBlasius\n")
            files = admit.collect(r, lib, tree)
            changes = admit.proposal(r, lib, files)
            prefix = "vendor/" + lib["id"] + "/"
            self.assertEqual(changes[prefix + "NOTICE"], b"Original author")
            self.assertEqual(changes[prefix + "LICENSE"], b"MIT License")
            self.assertIn(b"Dependency", changes[prefix + "PORTING.md"])
            self.assertIn(r["commit"].encode(), changes[prefix + "PORTING.md"])
            self.assertNotIn("CoelestisImports.lean", changes)
            entry = "CoelestisImports/Admissions/" + r["id"].replace("-", "_") + ".lean"
            self.assertEqual(changes[entry], b"import TestBlasius\n")
            original_exists = Path.exists
            with patch.object(Path, "exists", lambda path: path == ROOT / entry or original_exists(path)):
                with self.assertRaisesRegex(ValueError, "Import entry already exists"):
                    admit.proposal(r, lib, files)
            with patch.object(admit, "reusable_modules", return_value={"Base": "vendor/Shared/Base.lean"}):
                shared = admit.proposal(r, lib, files)
            self.assertNotIn(prefix + "Base.lean", shared)
            self.assertIn(b"Reused from `vendor/Shared/Base.lean`", shared[prefix + "PORTING.md"])
            self.assertIn(b'roots = ["Support", "TestBlasius"]', shared["lakefile.toml"])
            base = tree / "vendor/Shared/Base.lean"
            base.parent.mkdir(parents=True)
            (tree / "Base.lean").rename(base)
            with patch.object(admit, "module_folders", return_value={base.parent}):
                self.assertEqual(admit.reusable_modules(r, files, tree), {"Base": "vendor/Shared/Base.lean"})
                with patch.object(admit, "ROOT", tree):
                    own = tree / "vendor" / lib["id"]
                    own.mkdir()
                    for name in ["LICENSE", "NOTICE", "Support.lean", "TestBlasius.lean"]:
                        (own / name).write_bytes(files[name])
                    replay = admit.collect(r, {**lib, "plan": "vendored"}, own)
                    self.assertEqual(replay["Base.lean"], files["Base.lean"])
                base.write_text("import Other")
                with self.assertRaisesRegex(ValueError, "Different source"):
                    admit.reusable_modules(r, files, tree)
                (base.parent / "TestBlasius.lean").write_bytes(files["TestBlasius.lean"])
                base.write_bytes(files["Base.lean"])
                with self.assertRaisesRegex(ValueError, "Index the existing source"):
                    admit.reusable_modules(r, files, tree)
            base.rename(tree / "Base.lean")
            r["modules"].insert(0, "Extra")
            with self.assertRaisesRegex(ValueError, "unrelated or unresolved modules: Extra"):
                admit.collect(r, lib, tree)
            r["modules"] = ["Support", "Base", "TestBlasius"]
            with self.assertRaisesRegex(ValueError, "Dependency must precede"):
                admit.collect(r, lib, tree)
