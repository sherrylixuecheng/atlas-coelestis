#!/usr/bin/env python3
"""Incrementally watch public Lean repositories and known-library releases."""
import argparse
import csv
import datetime as dt
import json
import re
import tomllib
import subprocess
import sys
import urllib.parse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_BASELINE = ROOT / "census/survey"


class GitHubError(RuntimeError):
    pass


class GitHub:
    def get(self, path, params):
        proc = subprocess.run(["gh", "api", path + "?" + urllib.parse.urlencode(params)],
                              capture_output=True, text=True, timeout=60)
        if proc.returncode:
            raise GitHubError(proc.stderr.strip()[:300])
        return json.loads(proc.stdout)

    def search_repositories(self, query):
        total = None
        page = 1
        while True:
            data = self.get("/search/repositories", {"q": query, "per_page": 100, "page": page})
            if data.get("incomplete_results"):
                raise GitHubError(f"Incomplete search: {query}")
            items = data.get("items")
            if not isinstance(items, list):
                raise GitHubError("GitHub search response has no items list")
            total = data.get("total_count")
            if not isinstance(total, int):
                raise GitHubError("GitHub search response has no total_count")
            if total > 1000:
                raise GitHubError(f"search query exceeds GitHub's 1,000-result cap: {query!r} ({total})")
            yield from items
            if len(items) < 100 or page * 100 >= total:
                break
            page += 1

    def latest_releases(self, names):
        """Fetch latest releases in GraphQL batches, using gh authentication."""
        for offset in range(0, len(names), 20):
            batch = names[offset:offset + 20]
            aliases = []
            for i, name in enumerate(batch):
                owner, repo = name.split("/", 1)
                aliases.append(f'r{i}:repository(owner:{json.dumps(owner)},name:{json.dumps(repo)})'
                               '{nameWithOwner isPrivate latestRelease{tagName url}}')
            query = "query { " + " ".join(aliases) + " }"
            proc = subprocess.run(["gh", "api", "graphql", "-f", "query=" + query],
                                  capture_output=True, text=True, timeout=60)
            if proc.returncode:
                raise GitHubError("gh GraphQL request failed: " + proc.stderr.strip()[:300])
            try:
                response = json.loads(proc.stdout)
                if response.get("errors"):
                    raise GitHubError("GraphQL response contains errors")
                data = response.get("data")
            except json.JSONDecodeError as exc:
                raise GitHubError("invalid GraphQL response") from exc
            if not isinstance(data, dict):
                raise GitHubError("GraphQL response has no data object")
            for i, name in enumerate(batch):
                repo = data.get("r" + str(i))
                if repo and not repo.get("isPrivate"):
                    yield name, repo.get("latestRelease")


def baseline_repositories(directory):
    search = directory / "search-hits.csv"
    inventory = directory / "inventory.csv"
    if not search.is_file() or not inventory.is_file():
        raise ValueError(f"baseline must contain {search.name} and {inventory.name}")
    names = set()
    tags = {}
    terms = set()
    with search.open(newline="", encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            name = row.get("repository (unscreened)", "").strip().lower()
            if name:
                names.add(name)
                tag = re.search(r"/releases/tag/(.+)$", row.get("latest release URL", ""))
                if tag:
                    tags[name] = urllib.parse.unquote(tag.group(1))
            for term in row.get("search terms (public Lean nonfork)", "").split("|"):
                term = term.strip()
                if term:
                    terms.add(term)
    known = set()
    unresolved = set()
    with inventory.open(newline="", encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            name = row.get("canonical repository", "").strip().lower()
            if not name:
                unresolved.add(row.get("local URL key", "").lower())
            if name:
                known.add(name)
                if "/releases/tag/" in row.get("latest release URL", ""):
                    tags[name] = urllib.parse.unquote(row["latest release URL"].split("/releases/tag/", 1)[1])
    libraries = directory.parent / "libraries.toml"
    if libraries.exists():
        for lib in tomllib.loads(libraries.read_text())["library"]:
            if match := re.fullmatch(r"https://github.com/([\w.-]+/[\w.-]+)/?", lib["repo"]):
                name = match[1].lower()
                if name not in unresolved:
                    known.add(name)
    known.discard("sherrylixuecheng/atlas-coelestis")
    return names, known, tags, sorted(terms)


def load_state(path):
    if not path.exists():
        return {"schema": 1, "repositories": {}}
    data = json.loads(path.read_text(encoding="utf-8"))
    if data.get("schema") != 1 or not isinstance(data.get("repositories"), dict):
        raise ValueError(f"unsupported or malformed state file: {path}")
    return data


def run(client, baseline, state_path, output_path):
    candidate_names, known_names, baseline_tags, terms = baseline_repositories(baseline)
    state = load_state(state_path)
    previous = state["repositories"]
    now = dt.datetime.now(dt.timezone.utc).isoformat()
    observed = {}
    events = []
    # Split discovery into the reviewed baseline query terms: GitHub caps each
    # search query at 1,000 results. Do not write state if any query is capped.
    found = {}
    for term in terms:
        query = f'{term} language:Lean fork:false is:public archived:false'
        for repo in client.search_repositories(query):
            name = repo.get("full_name", "").lower()
            if name and name != "sherrylixuecheng/atlas-coelestis" and not repo.get("private") and not repo.get("fork") and not repo.get("archived"):
                found[name] = repo
    names = sorted(known_names | {n for n in found if n not in candidate_names})
    releases = dict(client.latest_releases(names))
    observed = dict(previous)
    for name in names:
        release = releases.get(name)
        release_tag = release.get("tagName") if release else None
        release_url = release.get("url") if release else None
        old = previous.get(name, {})
        is_known = name in known_names
        base_tag = baseline_tags.get(name)
        old_tag = old.get("release_tag", base_tag)
        is_new_candidate = name not in candidate_names and not is_known and bool(release_tag) and not old_tag
        changed_release = is_known and bool(release_tag) and old_tag != release_tag
        if is_new_candidate:
            events.append({"kind": "new_release_candidate", "repository": name,
                           "release_tag": release_tag, "release_url": release_url})
        if changed_release:
            events.append({"kind": "known_library_release_changed", "repository": name,
                           "previous_tag": old_tag, "release_tag": release_tag,
                           "release_url": release_url})
        observed[name] = {"release_tag": release_tag or old_tag, "release_url": release_url or old.get("release_url"),
                          "checked_at": now, "known_library": is_known}
    result = {"checked_at": now, "events": events}
    output_path.parent.mkdir(parents=True, exist_ok=True)
    state_path.parent.mkdir(parents=True, exist_ok=True)
    atomic_write(output_path, json.dumps(result, indent=2, sort_keys=True) + "\n")
    atomic_write(state_path, json.dumps({"schema": 1, "repositories": observed}, indent=2, sort_keys=True) + "\n")
    return result


def atomic_write(path, content):
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(content, encoding="utf-8")
    temp.replace(path)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, default=DEFAULT_BASELINE)
    parser.add_argument("--state", type=Path, default=ROOT / "build/survey-monitor-state.json")
    parser.add_argument("--output", type=Path, default=ROOT / "build/survey-monitor-latest.json")
    args = parser.parse_args(argv)
    try:
        result = run(GitHub(), args.baseline, args.state, args.output)
    except (GitHubError, OSError, ValueError, subprocess.TimeoutExpired) as exc:
        print(f"survey monitor: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
