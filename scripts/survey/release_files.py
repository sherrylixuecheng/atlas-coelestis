"""Find Lean modules in selected public release trees. Never execute project code."""
import concurrent.futures
import csv
import json
import subprocess
from urllib.parse import quote,unquote
from sweep import OUT

FOLDER = OUT / "trees"


def inspect(row):
    repo = row["repository"]
    url = row["latest release"]
    tag = unquote(url.split("/releases/tag/",1)[1])
    path = FOLDER/(repo.lower().replace("/","+")+".json")
    if path.exists() and json.loads(path.read_text()).get("release")==url:
        return
    endpoint = f"repos/{repo}/git/trees/{quote(tag,safe='')}?recursive=1"
    for _ in range(2):
        try:
            proc = subprocess.run(["gh","api",endpoint,"--jq",
              '{sha,truncated,files:[.tree[]|select(.type=="blob" and (.path|endswith(".lean")))|.path]}'],
              capture_output=True,text=True,timeout=60)
            if proc.returncode:
                continue
            data = json.loads(proc.stdout)
            data["release"] = url
            path.write_text(json.dumps(data))
            return
        except (subprocess.TimeoutExpired,ValueError):
            continue
    raise RuntimeError(f"Cannot verify release tree for {repo} at {tag}")


if __name__ == "__main__":
    FOLDER.mkdir(exist_ok=True)
    with (OUT/"screen.csv").open() as f:
        rows = [r for r in csv.DictReader(f) if r["latest release"]]
    print("Checking",len(rows),"release trees",flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
        list(pool.map(inspect,rows))
