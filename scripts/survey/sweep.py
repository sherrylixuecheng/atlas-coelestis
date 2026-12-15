"""Read-only, resumable GitHub discovery. Run with Python 3.11+ and authenticated gh."""
import argparse
import concurrent.futures
import datetime as dt
import hashlib
import json
import os
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(os.environ.get("ATLAS_SURVEY_DIR", ROOT / "build/github-sweep"))
FIELDS = "id nameWithOwner isPrivate isFork isArchived description"
BASE = "is:public fork:false language:Lean"


def api(args):
    for delay in (2, 6, 20, 60, None):
        try:
            p = subprocess.run(["gh", "api", *args], capture_output=True, text=True, timeout=95)
            if not p.returncode:
                data = json.loads(p.stdout)
                if not data.get("errors") and not data.get("incomplete_results"):
                    return data
            error = p.stderr[:200] or "incomplete GitHub response"
        except (subprocess.TimeoutExpired, ValueError) as exc:
            error = type(exc).__name__
        if delay is None:
            raise RuntimeError(error)
        time.sleep(delay)


def stamp(t):
    return dt.datetime.fromtimestamp(t, dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def split(lo, hi):
    if lo >= hi:
        raise ValueError("Cannot subdivide GitHub search further")
    mid = (lo + hi) // 2
    return [(lo, mid), (mid + 1, hi)]


def fetch(task):
    query, cursor = task
    file = OUT / "cache" / (hashlib.sha256(json.dumps(task).encode()).hexdigest() + ".json")
    if file.exists():
        return json.loads(file.read_text())
    body = (f'search(query:{json.dumps(query)},type:REPOSITORY,first:100,after:{json.dumps(cursor)})'
            '{repositoryCount pageInfo{endCursor hasNextPage} nodes{... on Repository{'+FIELDS+'}}}')
    item = api(["graphql", "-f", "query={" + body + "}"])["data"]["search"]
    item["nodes"] = [r for r in item["nodes"] if r and not r["isPrivate"]]
    file.with_suffix(".tmp").write_text(json.dumps(item))
    file.with_suffix(".tmp").replace(file)
    return item


def discover(end, queries, label):
    start = int(dt.datetime(2008, 1, 1, tzinfo=dt.timezone.utc).timestamp())
    # Monthly seed intervals keep recent, denser searches independent.
    bounds = [start] + [t for y in range(2022, dt.datetime.fromtimestamp(end,dt.timezone.utc).year+1)
                        for m in range(1,13)
                        if (t := int(dt.datetime(y,m,1,tzinfo=dt.timezone.utc).timestamp())) < end]
    if label != "lean":
        bounds = [start]
    bounds.append(end+1)
    todo = [(q, a, b-1, None) for q in queries for a,b in zip(bounds,bounds[1:])]
    rows, counts, seen = {}, {}, {}
    refine = set()
    (OUT / "cache").mkdir(parents=True, exist_ok=True)
    pending = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=7) as pool:
        while todo or pending:
            while todo and len(pending)<7:
                q,lo,hi,cursor = todo.pop()
                query = f"{q} created:{stamp(lo)}..{stamp(hi)}"
                pending[pool.submit(fetch,(query,cursor))] = (query,q,lo,hi,cursor)
            done,_ = concurrent.futures.wait(pending, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in done:
                query,q,lo,hi,cursor = pending.pop(future)
                page = future.result()
                n = page["repositoryCount"]
                if n > 950 or ((q,lo,hi) in refine and n > 100 and lo < hi):
                    if (q,lo,hi) in refine:
                        refine.update((q,a,b) for a,b in split(lo,hi))
                    todo.extend((q,a,b,None) for a,b in split(lo,hi))
                    continue
                counts[query] = n
                for r in page["nodes"]:
                    seen.setdefault(query,set()).add(r["id"])
                    rows[r["id"]] = r
                info = page["pageInfo"]
                if info["hasNextPage"]:
                    if not info["endCursor"] or cursor == info["endCursor"]:
                        raise ValueError("Missing or repeated cursor")
                    todo.append((q,lo,hi,info["endCursor"]))
                elif len(seen.get(query,())) < n and n > 100 and lo < hi:
                    # Moving relevance order can duplicate records across pages.
                    # Recheck only this interval in single-page slices.
                    counts.pop(query)
                    seen.pop(query, None)
                    for a,b in split(lo,hi):
                        refine.add((q,a,b))
                        todo.append((q,a,b,None))
                else:
                    print(label,len(rows),"unique,",len(todo)+len(pending),"shards queued",flush=True)
    complete = set().union(*seen.values())
    rows = {k:r for k,r in rows.items() if k in complete}
    stats = [{"query": k, "reported": n, "retrieved": len(seen.get(k, ()))} for k,n in counts.items()]
    for name, data in [(label, list(rows.values())), (label+"-coverage", stats)]:
        (OUT / (name+".json")).write_text(json.dumps(data, ensure_ascii=False))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--until", required=True, help="UTC cutoff, e.g. 2026-12-15T05:45:00Z")
    parser.add_argument("--readmes", action="store_true")
    args = parser.parse_args()
    until = int(dt.datetime.fromisoformat(args.until).timestamp())
    if args.readmes:
        OUT = OUT / "supplement"
        terms = ["quantum", "physics", "chemistry", '"materials science"', '"solid state"',
                 '"quantum computing"', '"density functional"', '"chemical reaction"', '"quantum circuit"',
                 '"quantum error correction"', '"crystal structure"', '"molecular dynamics"']
        discover(until, ['is:public fork:false in:readme "Lean 4" '+term for term in terms], "readmes")
    else:
        discover(until, [BASE], "lean")
