"""Collect bibliographic leads. Nothing here writes to the scientific catalogue."""
import argparse
from collections import defaultdict
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
import unicodedata

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_catalog
from literature import providers

CACHE = check_catalog.ROOT / "build/literature"


def identifiers(record):
    """Match persistent IDs only. Keep original version strings in the observations."""
    doi = providers.normalize_doi(record.get("doi"))
    if doi and re.fullmatch(r"10\.\d{4,9}/\S+", doi):
        yield "doi", doi
    arxiv = providers.normalize_arxiv(record.get("arxiv") or record.get("eprint") or doi)
    if arxiv:
        yield "arxiv", re.sub(r"v\d+$", "", arxiv.lower())
    work = providers.normalize_openalex(record.get("openalex"))
    if work:
        yield "openalex", work


def catalogue_index():
    bib, errors = check_catalog.load_bib()
    if errors:
        raise ValueError("\n".join(errors))
    owners = defaultdict(list)
    for _, direction in check_catalog.load():
        for theory in direction.get("theory", []):
            for key in theory.get("ref", []):
                owners[key].append(theory["id"])
    index = defaultdict(list)
    for key, fields in bib.items():
        for identifier in identifiers(fields):
            index[identifier].append((key, owners[key]))
    return index


def group_records(records, index):
    # Connected components let an observation carrying both DOI and arXiv join two feeds.
    links = defaultdict(list)
    for i, row in enumerate(records):
        for key in identifiers(row):
            links[key].append(i)
    seen = set()
    titles = defaultdict(set)
    groups = []
    for i in range(len(records)):
        if i in seen:
            continue
        pending = [i]
        members = []
        ids = defaultdict(set)
        while pending:
            j = pending.pop()
            if j in seen:
                continue
            seen.add(j)
            members.append(j)
            for kind, value in identifiers(records[j]):
                ids[kind].add(value)
                pending.extend(links.pop((kind, value), []))
        # A conflicting component is quarantined intact for inspection, never counted as one work.
        conflict = any(len(values) > 1 for values in ids.values())
        flags = []
        if conflict:
            flags.append("identifier_conflict")
        if not ids:
            flags.append("no_identifier")
        if any(records[j].get("is_retracted") for j in members):
            flags.append("retraction_reported")
        matches = {}
        for j in members:
            row = records[j]
            title = unicodedata.normalize("NFKC", row["title"]).casefold()
            title = re.sub(r"[\W_]+", "", title)
            if title:
                titles[title].add(len(groups))
            for key in identifiers(row):
                matches.update(index.get(key, []))
        groups.append(dict(observations=sorted(members), flags=flags,
                           identifiers={k: sorted(v) for k, v in ids.items()},
                           bibliography_hits=matches))
    for hits in titles.values():
        if len(hits) > 1:
            for i in hits:
                previous = groups[i].get("same_title_groups", [])
                groups[i]["same_title_groups"] = sorted(set(previous) | (hits - {i}))
    return groups


def collect(request, refresh=False, cache=CACHE):
    digest = hashlib.sha256(json.dumps(request, sort_keys=True).encode()).hexdigest()
    path = cache / f"{digest}.json"
    if refresh or not path.exists():
        if "relation" in request:
            rows = providers.citations(request["seed"], request["relation"], request["limit"])
        else:
            rows = providers.search(request["provider"], request["query"], request["limit"])
        batch = dict(request=request, retrieved_at=datetime.now(timezone.utc).isoformat(), records=rows)
        cache.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=cache, delete=False, mode="w", encoding="utf8") as f:
            tmp = Path(f.name)
            try:
                json.dump(batch, f, ensure_ascii=False)
                f.close()
                tmp.replace(path)
            finally:
                tmp.unlink(missing_ok=True)
    return path


def report(paths):
    batches, records, edges = [], [], set()
    for path in dict.fromkeys(paths):
        batch = json.loads(path.read_text(encoding="utf8"))
        request = batch["request"]
        for row in batch["records"]:
            if "relation" in request:
                source, target = request["seed"], row["openalex"]
                if request["relation"] == "cited_by":
                    source, target = target, source
                edges.add((source, target))
            records.append({**row, "batch": len(batches)})
        batches.append(dict(file=path.name, request=request, retrieved_at=batch["retrieved_at"]))
    return dict(batches=batches, observations=records, citation_edges=sorted(edges),
                groups=group_records(records, catalogue_index()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    search = commands.add_parser("search")
    search.add_argument("query")
    search.add_argument("--provider", choices=["crossref", "openalex", "arxiv"], required=True)
    citations = commands.add_parser("citations")
    citations.add_argument("seed", help="OpenAlex work ID, e.g. W123")
    citations.add_argument("--relation", choices=["references", "cited_by"], required=True)
    for command in (search, citations):
        command.add_argument("--limit", type=int, default=5)
        command.add_argument("--refresh", action="store_true")
    commands.add_parser("merge").add_argument("paths", type=Path, nargs="+")
    args = vars(parser.parse_args())
    command = args.pop("command")
    try:
        if command == "merge":
            paths = args["paths"]
        else:
            refresh = args.pop("refresh")
            if command == "citations":
                args["provider"] = "openalex"
                if not re.fullmatch(r"W\d+", args["seed"]):
                    raise ValueError("expected OpenAlex ID W followed by digits")
            paths = [collect(args, refresh)]
            print(f"cache {paths[0]}", file=sys.stderr)
        print(json.dumps(report(paths), ensure_ascii=False, indent=2))
    except (OSError, ValueError, KeyError, TypeError, providers.ProviderError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
