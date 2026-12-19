"""Inventory inline DOI and arXiv leads, including uncatalogued local Lean files."""
from collections import defaultdict
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from literature.run import identifiers
from check_catalog import ROOT


def inline_ids(text):
    for doi in re.findall(r"(?:doi:\s*|doi\.org/)(10\.\d{4,9}/[^\s,;>`]+)", text, re.I):
        doi = doi.rstrip(".,]")
        while doi.endswith(")") and doi.count(")") > doi.count("("):
            doi = doi[:-1]
        yield "doi", doi.lower()
    for identifier in re.findall(r"(?:arxiv:\s*|arxiv\.org/(?:abs|pdf)/)((?:\d{4}\.\d{4,5}|[a-z.-]+/\d{7}))", text, re.I):
        yield "arxiv", identifier.lower()


def inventory(theories, bib, declarations):
    owners = defaultdict(set)
    for tid, theory in theories.items():
        if theory.get("module"):
            rel = theory["module"].replace(".", "/") + ".lean"
            for tree in ("Coelestis", "CoelestisStatements", "CoelestisTest"):
                owners[Path(tree) / rel].add(tid)
    for _, theory, _, evidence in declarations.values():
        owners[Path(evidence.split("#L")[0])].add(theory["id"])
    local = {p.relative_to(ROOT) for tree in ("Coelestis", "CoelestisStatements", "CoelestisTest")
             for p in (ROOT / tree).rglob("*.lean")}
    for path in sorted(local | owners.keys()):
        if not (ROOT / path).is_file():
            continue
        text = (ROOT / path).read_text()
        ids = owners[path]
        hints = set(re.findall(r"\b[A-Z]{2,4}-\d{2,}\b", text)) & theories.keys() if not ids else set()
        known = {identifier for tid in ids for key in theories[tid].get("ref", [])
                 for identifier in identifiers(bib[key])}
        yield dict(path=str(path), owners=sorted(ids), hints=sorted(hints),
                   unmatched=sorted(set(inline_ids(text)) - known))
