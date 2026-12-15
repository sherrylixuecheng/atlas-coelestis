"""Retry discrepant GraphQL result counts via public repository REST search."""
from urllib.parse import urlencode
import json
from sweep import OUT,api


def reconcile(folder,label):
    path = folder/(label+".json")
    coverage = folder/(label+"-coverage.json")
    stats = json.loads(coverage.read_text())
    rows = {r["id"]:r for r in json.loads(path.read_text())}
    for s in stats:
        if s["reported"] == s["retrieved"] or s["reported"] > 100:
            continue
        q = urlencode({"q":s["query"],"per_page":100})
        result = api(["search/repositories?"+q])
        items = [r for r in result["items"] if not r["private"]]
        s["rest_count"] = result["total_count"]
        s["rest_public"] = len(items)
        before = len(rows)
        for r in items:
            rows.setdefault(r["node_id"],dict(id=r["node_id"],nameWithOwner=r["full_name"],
                isPrivate=False,isFork=r["fork"],isArchived=r["archived"],description=r["description"]))
        s["added_by_rest"] = len(rows)-before
    print(label,len(rows),"after REST reconciliation",flush=True)
    path.write_text(json.dumps(list(rows.values()),ensure_ascii=False))
    coverage.write_text(json.dumps(stats))


if __name__ == "__main__":
    reconcile(OUT,"lean")
    reconcile(OUT/"supplement","readmes")
