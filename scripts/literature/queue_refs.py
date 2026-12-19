"""Generate local reference worklists, keeping each catalogue and its .bib together."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_catalog

# Stable assignment across refreshes, including while another worker is writing.
LANES = {
    "A": (1, 35, 2, 3, 5, 6, 7, 10, 36, 37, 38, 39, 45),
    "B": (40, 46, 41, 42, 47, 48, 52, 53),
    "C": (28, 20, 30, 31, 29, 18, 22, 16, 15, 32, 33, 43, 44),
}


def worklists(catalogues):
    missing = {int(path.name[:2]): (path, [t for t in data["theory"] if not t.get("ref")])
               for path, data in catalogues}
    lanes = {name: list(numbers) for name, numbers in LANES.items()}
    assigned = [n for numbers in lanes.values() for n in numbers]
    if len(assigned) != len(set(assigned)):
        raise ValueError("Overlapping reference assignments")
    for n in sorted(missing.keys() - set(assigned)):
        lanes["ABC"[(n - 1) % 3]].append(n)
    return {name: [(missing[n][0], t) for n in numbers if n in missing for t in missing[n][1]]
            for name, numbers in lanes.items()}


if __name__ == "__main__":
    out = check_catalog.ROOT / "build/reference-queue"
    out.mkdir(parents=True, exist_ok=True)
    for name, entries in worklists(check_catalog.load()).items():
        lines = [f"# Reference queue {name} · {len(entries)}", "",
                 "Recheck ref before editing. Follow literature/README.md#admission-criteria. Defer unsupported claims.", ""]
        for path, t in entries:
            lines.append(f"- {t['id']} · {path.name} · {t['name']}")
        target = out / f"{name}.md"
        target.write_text("\n".join(lines) + "\n", encoding="utf8")
        print(name, len(entries), target)
