import importlib.util
import json
import tempfile
import unittest
from unittest.mock import patch
from types import SimpleNamespace
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("survey_monitor", ROOT / "scripts/survey/monitor.py")
monitor = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(monitor)


class FakeGitHub:
    def __init__(self, repositories, releases):
        self.repositories = repositories
        self.releases = releases
        self.requested = []

    def search_repositories(self, query):
        assert "language:Lean" in query
        assert "quantum" in query
        yield from self.repositories

    def latest_releases(self, names):
        self.requested = list(names)
        yield from ((name, self.releases.get(name)) for name in names)


class MonitorTests(unittest.TestCase):
    def test_partial_graphql_errors_leave_state_and_output_untouched(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            baseline = self.fixture(root)
            state, output = root / 'state.json', root / 'out.json'
            state.write_text('{"schema":1,"repositories":{}}')
            output.write_text('previous')
            class Partial(FakeGitHub):
                latest_releases = monitor.GitHub.latest_releases
            client = Partial([], {})
            response = SimpleNamespace(returncode=0, stderr='', stdout=json.dumps({
                'data': {'r0': None}, 'errors': [{'message': 'partial result'}]}))
            with patch.object(monitor.subprocess, 'run', return_value=response):
                with self.assertRaisesRegex(monitor.GitHubError, 'contains errors'):
                    monitor.run(client, baseline, state, output)
            self.assertEqual(state.read_text(), '{"schema":1,"repositories":{}}')
            self.assertEqual(output.read_text(), 'previous')

    def test_inventory_tag_and_later_first_release(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            baseline = self.fixture(root)
            (baseline / "inventory.csv").write_text(
                "canonical repository,latest release URL\n"
                "known/library,https://github.com/known/library/releases/tag/v1\n")
            gh = FakeGitHub([{"full_name": "new/project"}],
                            {"known/library": {"tagName": "v1"}})
            args = (gh, baseline, root / "state.json", root / "out.json")
            self.assertEqual(monitor.run(*args)["events"], [])
            gh.releases["new/project"] = {"tagName": "first"}
            gh.releases["known/library"] = {"tagName": "v2"}
            events = monitor.run(*args)["events"]
            self.assertEqual([e["repository"] for e in events], ["known/library", "new/project"])
            self.assertEqual(events[0]["previous_tag"], "v1")
            self.assertEqual(monitor.run(*args)["events"], [])

    def fixture(self, root):
        baseline = root / "baseline"
        baseline.mkdir()
        (baseline / "search-hits.csv").write_text(
            '"repository (unscreened)","latest release URL","search terms (public Lean nonfork)"\n'
            'old/candidate,,quantum\n', encoding="utf-8")
        (baseline / "inventory.csv").write_text(
            '"canonical repository","API status"\nknown/library,ok\nabsent/library,ok\n', encoding="utf-8")
        return baseline

    def test_new_candidate_known_change_and_known_absent_from_search(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            baseline = self.fixture(root)
            state, output = root / "state.json", root / "out.json"
            state.write_text(json.dumps({"schema": 1, "repositories": {
                "known/library": {"release_tag": "v1"},
                "absent/library": {"release_tag": "v1"}}}), encoding="utf-8")
            gh = FakeGitHub([
                {"full_name": "new/project", "private": False, "fork": False, "archived": False},
                {"full_name": "known/library", "private": False, "fork": False, "archived": False},
                {"full_name": "old/candidate", "private": False, "fork": False, "archived": False},
            ], {
                "new/project": {"tagName": "v0.1", "url": "https://example/new"},
                "known/library": {"tagName": "v2", "url": "https://example/known"},
                "absent/library": {"tagName": "v2", "url": "https://example/absent"},
            })
            result = monitor.run(gh, baseline, state, output)
            self.assertEqual({e["kind"] for e in result["events"]}, {
                "new_release_candidate", "known_library_release_changed"})
            self.assertEqual(len(result["events"]), 3)
            self.assertIn("absent/library", gh.requested)
            self.assertEqual(monitor.run(gh, baseline, state, output)["events"], [])

    def test_baseline_tag_not_new_but_first_release_after_null_is_change(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            baseline = self.fixture(root)
            with (baseline / "search-hits.csv").open("a") as f:
                f.write("baseline/project,https://github.com/baseline/project/releases/tag/v1,quantum\n")
            with (baseline / "inventory.csv").open("a") as f:
                f.write("null/library,ok\n")
            gh = FakeGitHub([], {
                "baseline/project": {"tagName": "v1", "url": "https://example/v1"},
                "null/library": {"tagName": "v1", "url": "https://example/v1"},
            })
            result = monitor.run(gh, baseline, root / "state.json", root / "out.json")
            self.assertEqual([e["repository"] for e in result["events"]], ["null/library"])

    def test_search_cap_aborts_without_writing_state_or_output(self):
        class Capped(FakeGitHub):
            def search_repositories(self, query):
                raise monitor.GitHubError("search query exceeds GitHub 1,000-result cap")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            baseline = self.fixture(root)
            state, output = root / "state.json", root / "out.json"
            state.write_text('{"schema":1,"repositories":{}}', encoding="utf-8")
            output.write_text("previous", encoding="utf-8")
            with self.assertRaises(monitor.GitHubError):
                monitor.run(Capped([], {}), baseline, state, output)
            self.assertEqual(state.read_text(), '{"schema":1,"repositories":{}}')
            self.assertEqual(output.read_text(), "previous")

    def test_api_failure_does_not_replace_state_or_output(self):
        class Broken(FakeGitHub):
            def search_repositories(self, query):
                raise monitor.GitHubError("network down")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            baseline = self.fixture(root)
            state, output = root / "state.json", root / "out.json"
            state.write_text('{"schema":1,"repositories":{}}', encoding="utf-8")
            output.write_text("previous", encoding="utf-8")
            with self.assertRaises(monitor.GitHubError):
                monitor.run(Broken([], {}), baseline, state, output)
            self.assertEqual(state.read_text(), '{"schema":1,"repositories":{}}')
            self.assertEqual(output.read_text(), "previous")

    def test_invalid_state_fails_closed(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "state.json"
            path.write_text('{"schema":9}', encoding="utf-8")
            with self.assertRaises(ValueError):
                monitor.load_state(path)


if __name__ == "__main__":
    unittest.main()
