"""Batch-read public repository metadata, never checkout or run external code."""
import concurrent.futures
import json
from sweep import OUT, api
from screen import candidates

FIELDS = """nameWithOwner isPrivate isArchived isFork parent{nameWithOwner isPrivate}
latestRelease{tagName url} primaryLanguage{name} licenseInfo{spdxId}
languages(first:30){edges{size node{name}}}
defaultBranchRef{target{oid}}
root:object(expression:"HEAD:"){...on Tree{entries{name type}}}"""


def probe(group):
    aliases = []
    for i,name in enumerate(group):
        owner,repo = name.split("/")
        aliases.append(f'r{i}:repository(owner:{json.dumps(owner)},name:{json.dumps(repo)})'+'{'+FIELDS+'}')
    try:
        data = api(["graphql","-f","query={"+" ".join(aliases)+"}"])["data"]
    except RuntimeError:
        if len(group) == 1:
            raise RuntimeError(f"Metadata unavailable for {group[0]}")
        half = len(group)//2
        probe(group[:half])
        probe(group[half:])
        return
    for i,name in enumerate(group):
        r = data.get(f"r{i}")
        if not r or r["isPrivate"]:
            continue
        if (r.get("parent") or {}).get("isPrivate"):
            r["parent"] = None
        file = OUT/"metadata"/(name.replace("/","+")+".json")
        file.write_text(json.dumps(r))


def main():
    (OUT/"metadata").mkdir(exist_ok=True)
    # Use reconciled results, not abandoned parent shards or cached searches.
    rows = {r["nameWithOwner"].lower(): r
            for f in (OUT/"supplement/readmes.json", OUT/"lean.json")
            for r in json.loads(f.read_text())}
    files = {n.lower():{} for p in (OUT/"code").glob("*.json")
             for n,_ in json.loads(p.read_text())["items"]}
    names = [r[0].lower() for r in candidates(rows,files) if not (OUT/"metadata"/(r[0].lower().replace("/","+")+".json")).exists()]
    print("Inspecting",len(names),flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(probe, [names[i:i+12] for i in range(0,len(names),12)]))


if __name__ == "__main__":
    main()
