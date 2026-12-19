"""Build the four Atlas projections against one committed input revision."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from kg_export import ROOT, resolve_revision


def run(rev, directory):
    rev = resolve_revision(rev)
    directory = directory.resolve()
    directory.mkdir(parents=True, exist_ok=False)
    tasks = {"export": "validation.json", "structure": "structure.json",
             "compare": "summary.json", "explore": "exploration.json"}
    results = {}
    for task, filename in tasks.items():
        script = ROOT / "scripts" / f"kg_{task}.py"
        subprocess.run([sys.executable, str(script), "--rev", rev, "--out", str(directory / task)], check=True)
        data = json.loads((directory / task / filename).read_text())
        if data["revision"] != rev:
            raise ValueError(f"Revision mismatch in {task}")
        results[task] = data
    graph, structure, comparison = (results[k] for k in ("export", "structure", "compare"))
    if (graph["node_counts"]["theory"] != structure["nodes"] or structure["nodes"] != comparison["theories"]
            or len(graph["theories_without_curated_theory_links"]) != structure["isolates"]
            or comparison["mapped_theories"] != results["explore"]["retrieval"]["mapped_parents"]
            or structure["missing_targets"] or structure["hierarchy"]["unresolved"]):
        raise ValueError("The graph projections disagree or have unresolved targets")
    report = dict(revision=rev, outputs={k:f"{k}/{v}" for k,v in tasks.items()},
                  theories=structure["nodes"], isolates=structure["isolates"],
                  calls=comparison["direct_declaration_calls"], warnings=graph["warnings"])
    (directory / "run.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rev", default="HEAD")
    parser.add_argument("--out", type=Path, required=True, help="New run directory")
    args = parser.parse_args()
    print(run(args.rev, args.out))
