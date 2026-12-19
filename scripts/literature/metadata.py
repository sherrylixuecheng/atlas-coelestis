"""Record conservative bibliographic matches from a local JSON array of provider records."""
import argparse
from datetime import date
import html
import json
from pathlib import Path
import re
import sys
import unicodedata
from urllib.parse import urlparse

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from literature.run import identifiers
from literature.verify import REVIEWS, check_catalog, digest


def title_key(text):
    # Historic journals sometimes prefix a title with a Roman article number.
    text = re.sub(r"^\s*[IVXLCDM]+[.]\s*[.—–-]*", "", text)
    text = re.sub(r"<[^>]+>", "", html.unescape(text))
    return "".join(c for c in unicodedata.normalize("NFKD", text).lower() if c.isalnum())


def matches(entry, record):
    if record.get("is_retracted") or not record.get("title") or not record.get("year"):
        return False
    if not title_key(record["title"]) or title_key(record["title"]) != title_key(entry["title"]):
        return False
    if str(record["year"]) != entry.get("year"):
        return False
    if not entry.get("doi") and not entry.get("openalex") and not entry.get("eprint"):
        return bool(entry.get("isbn")) and entry["isbn"] == record.get("isbn")
    primary = next(identifiers(entry), None)
    if primary not in set(identifiers(record)):
        return False
    if primary[0] == "arxiv" and re.search(r"v\d+$", entry["eprint"]):
        return entry["eprint"] == record.get("arxiv")
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="run.py report or array of bibliographic observations")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    rows = data["observations"] if isinstance(data, dict) else data
    bib, errors = check_catalog.load_bib()
    if errors:
        raise ValueError(errors)
    path = REVIEWS / "metadata.json"
    saved = json.loads(path.read_text()) if path.exists() else {}
    added = 0
    for key, entry in bib.items():
        if saved.get(key, {}).get("fingerprint") == digest(entry):
            continue
        for row in rows:
            url = row.get("url") or ""
            if urlparse(url).scheme == "https" and matches(entry, row):
                saved[key] = dict(fingerprint=digest(entry), source=url, checked=date.today().isoformat())
                added += 1
                break
    path.write_text(json.dumps(saved, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
    print(f"Recorded {added} new title/year/identifier matches")


if __name__ == "__main__":
    main()
