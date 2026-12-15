"""Check local archive contents and provenance together."""
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

import prepare_archive


class PrepareArchiveTest(unittest.TestCase):
    def test_vendor_rights_selected_from_commit(self):
        tree = (b"vendor/Alpha/LICENSE-MIT.txt\n"
                b"vendor/Alpha/RIGHTS.md\n"
                b"vendor/Alpha/NOTICE.upstream\n"
                b"vendor/Alpha/Source.lean\n"
                b"vendor/Alpha/sub/LICENSE\n")
        with patch.object(prepare_archive, "git", return_value=tree) as git:
            self.assertEqual(prepare_archive.vendor_rights("abc"), [
                "vendor/Alpha/LICENSE-MIT.txt", "vendor/Alpha/RIGHTS.md", "vendor/Alpha/NOTICE.upstream"])
            git.assert_called_once_with("ls-tree", "-r", "--name-only", "abc", "--", "vendor")

    def test_current_site_has_no_unreviewed_build_files(self):
        root = Path(__file__).resolve().parents[1] / "site"
        paths = [*root.glob("*.html")]
        for directory in ("js", "css", "fonts", "assets"):
            paths.extend(p for p in (root / directory).rglob("*") if p.is_file())
        self.assertEqual(sorted(p.relative_to(root).as_posix() for p in paths
                                if p.relative_to(root).as_posix() not in prepare_archive.WEB_FILES), [])

    def test_archive_includes_nested_licence_and_attribution_files(self):
        content = prepare_archive.git("archive", "--format=tar", "HEAD", "--", *prepare_archive.CORE)
        with tarfile.open(fileobj=io.BytesIO(content)) as archive:
            names = set(archive.getnames())
        self.assertTrue({
            "vendor/FormalChem/vendor/openai-math-persistence/ATTRIBUTION.md",
            "vendor/biocore-lean/NOTICE.md",
            "vendor/crystallographic-restriction/LICENSES/PalomarSubmission-MIT.txt",
            "vendor/openmaterials-ai/THIRD_PARTY_NOTICES",
        } <= names)

    def test_site_attachment_has_no_claimed_source_commit(self):
        commit = "a" * 40
        committed_licence = b"Committed licence"
        content = io.BytesIO()
        with tarfile.open(fileobj=content, mode="w") as archive:
            info = tarfile.TarInfo("LICENSE")
            info.size = len(committed_licence)
            archive.addfile(info, io.BytesIO(committed_licence))

        with tempfile.TemporaryDirectory() as tmp:
            site, output = Path(tmp) / "site", Path(tmp) / "archive"
            for name, data in {
                ".nojekyll": b"", "index.html": b"<script src='js/manuscript.js'></script>",
                "sky.json": b"{}", "js/manuscript.js": b"// Local change",
                "fonts/pinyon-LICENSE.txt": b"Licence",
                "fonts/ma-shan-zheng-LICENSE.txt": b"Licence",
            }.items():
                path = site / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            with (patch.object(prepare_archive, "git", side_effect=[commit.encode(), b"", content.getvalue()]),
                  patch.object(sys, "argv", ["prepare_archive.py", str(output), "--site", str(site)]),
                  patch("sys.stdout", new_callable=io.StringIO) as stdout):
                prepare_archive.main()
            manifest = (output / "REVIEW.json").read_bytes()
            review = json.loads(manifest)
            self.assertEqual(review["source_commit"], commit)
            self.assertIn("not a standalone build or verification package", review["scope"])
            self.assertIn("vendor/FormalChem/formalization.yaml", review["scope"])
            self.assertIsNone(review["attachments"]["site"]["source_commit"])
            self.assertEqual(review["attachments"]["site"]["correspondence_to_source"], "unverified")
            self.assertNotIn(str(site), manifest.decode())
            self.assertIn("site's source revision is unverified", stdout.getvalue())
            with zipfile.ZipFile(output / f"atlas-draft-{commit[:12]}.zip") as archive:
                self.assertEqual(archive.read("source/LICENSE"), committed_licence)
                self.assertEqual(archive.read("attachments/site/js/manuscript.js"), b"// Local change")
                self.assertEqual(archive.read("REVIEW.json"), manifest)
