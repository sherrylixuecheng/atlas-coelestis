#!/usr/bin/env python3
"""Export catalog/*.toml and the ROADMAP direction list to site/sky.json for the star map,
plus collections.json, concepts.json, sources.gz, formalchem.gz and the explanation drafts in explain.json.

Usage: python3 scripts/export_sky.py [--out site/sky.json]
"""
import argparse
import gzip
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from collections_data import collections_data
import reference_roles
import sandbox_receipts
from comparator import theory_config
from export_concepts import write_concepts
from build_census import ROW
from check_catalog import (EXPLAIN, EXPLAIN_PARTS, Registry, declaration_line, draft_sources, formalchem_registry,
                           imported_libraries, libraries, load, upstream_path, upstream_line, lake_packages, load_bib, port_credits,
                           proposition_source_file, proposition_declaration_line, local_declaration)

ROOT = Path(__file__).resolve().parent.parent

PHASES = [
    {"id": 1, "en": "Theoretical chemistry", "zh": "理论化学", "range": [1, 20]},
    {"id": 2, "en": "General chemistry", "zh": "普通化学", "range": [21, 31]},
    {"id": 3, "en": "Physics", "zh": "物理", "range": [32, 47]},
    {"id": 4, "en": "Materials science", "zh": "材料科学", "range": [48, 55]},
]

ZH = {
    1: "量子力学基础", 2: "二次量子化与多体基础", 3: "平均场理论", 4: "电子关联方法",
    5: "密度泛函与约化密度矩阵泛函", 6: "量子嵌入", 7: "相对论量子化学", 8: "响应理论与分子性质",
    9: "激发态与非绝热动力学", 10: "量子动力学", 11: "化学键与概念化学", 12: "分子间作用与溶剂化",
    13: "对称性与群论", 14: "化学图论", 15: "统计力学", 16: "化学动力学与反应网络",
    17: "反应速率理论", 18: "热力学与溶液", 19: "分子振动与转动", 20: "分子模拟与经典动力学",
    21: "化学基础", 22: "电化学", 23: "表面科学与催化", 24: "光谱与光物理", 25: "分析化学",
    26: "有机化学理论", 27: "无机与配位化学", 28: "生化网络", 29: "核化学与放射化学",
    30: "环境与地球化学", 31: "化学工程与传递", 32: "经典力学", 33: "电磁学与光学",
    34: "狭义相对论", 35: "广义相对论与引力", 36: "量子力学（进阶）", 37: "量子场论",
    38: "粒子物理", 39: "核物理", 40: "原子、分子与光物理", 41: "统计物理与临界现象",
    42: "非平衡与随机物理", 43: "凝聚态物理", 44: "流体力学与连续介质力学", 45: "等离子体物理",
    46: "量子信息与计算", 47: "天体物理与宇宙学", 48: "晶体学与固体结构", 49: "固体电子结构",
    50: "缺陷与扩散", 51: "相平衡与相变", 52: "晶体弹性与缺陷", 53: "高分子与软物质",
    54: "材料的电子与光学响应", 55: "微结构动力学",
}

def phase_of(n):
    return next(p["id"] for p in PHASES if p["range"][0] <= n <= p["range"][1])


def cite(keys, bib):
    """Format each title, year and preferred identifier as a display string."""
    if not keys:
        return None
    out = []
    for k in keys:
        b = bib.get(k, {})
        title = b.get("title", k).replace("{", "").replace("}", "")
        citation = f"{title} ({b['year']})" if b.get("year") else title
        for field, prefix in (("doi", "doi:"), ("eprint", "arXiv:"), ("isbn", "ISBN "),
                              ("openalex", "OpenAlex:")):
            if b.get(field):
                citation += f", {prefix}{b[field]}"
                break
        out.append(citation)
    return "; ".join(out)


# Upstream repository and commit of each imported library: census/libraries.toml for a copied library,
# lake-manifest.json for a required one (Mathlib).
LIBRARIES = libraries()
UPSTREAM = {l["id"]: (l["repo"], l["commit"]) for l in LIBRARIES if "commit" in l}
UPSTREAM.update({l["id"]: (l["repo"], lake_packages()[l["id"].lower()]["rev"])
                 for l in LIBRARIES if l["plan"] == "require" and l["id"].lower() in lake_packages()})
FOLDERS = imported_libraries()
FORMAL_PIN = UPSTREAM["FormalChem"][1]
FIXES = port_credits()


def fix_credit(library, path, state=None):
    model = FIXES.get(f"{library}/{path}")
    if state == "unchanged" and model:
        raise ValueError(f"Stale port credit: {library}/{path}")
    return {"fixed_by": model or "unknown"} if model or state == "modified" else {}


def formalchem_snapshot():
    """Compare the actual bytes with the pinned Git tree, offline."""
    vendor = ROOT / "vendor/FormalChem"
    manifest = json.loads((ROOT / "docs/generated/formalchem-blobs.json").read_text())
    if manifest["commit"] != FORMAL_PIN:
        raise ValueError("Refresh docs/generated/formalchem-blobs.json for the new FormalChem pin")
    files = {}
    for path in sorted(vendor.rglob("*.lean")):
        rel = path.relative_to(vendor).as_posix()
        raw = path.read_bytes()
        blob = hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest()
        original = manifest["blobs"].get(rel)
        state = "unverified" if not original else "unchanged" if blob == original else "modified"
        files[rel] = {"state": state, "text": raw.decode(), **fix_credit("FormalChem", rel, state)}
    missing = manifest["blobs"].keys() - files.keys()
    if missing:
        raise ValueError(f"Missing vendored Lean files: {sorted(missing)}")
    return {"files": files, "commit": FORMAL_PIN,
            "notices": {name: (vendor / name).read_text() for name in
                        ("LICENSE", "CITATION.cff", "PORTING.md", "vendor/openai-math-persistence/LICENSE",
                         "vendor/openai-math-persistence/NOTICE", "vendor/openai-math-persistence/ATTRIBUTION.md")}}


def write_archive(path, data):
    packed = bytearray(gzip.compress(json.dumps(data, ensure_ascii=False).encode(), compresslevel=6, mtime=0))
    packed[9] = 255  # Normalize the gzip OS byte across hosts and Python versions.
    path.write_bytes(packed)


def source_links(t, registry, files):
    links = []
    if t.get("module") and t["status"] in ("proved", "proved-partial", "stated"):
        base = "CoelestisStatements" if t["status"] == "stated" else "Coelestis"
        path = base + "/" + t["module"].replace(".", "/") + ".lean"
        text = (ROOT / path).read_text()
        line = 1
        if t.get("lean"):
            name = t["lean"][0]
            declaring, line = local_declaration(t, name, base)
            if line is None:
                raise ValueError(f"Cannot locate {name} in {path}")
            if declaring != ROOT / path:
                path = declaring.relative_to(ROOT).as_posix()
                text = declaring.read_text()
        links.append({"name": path, "text": text, "line": line})
    # A bare module may back several children alongside a specific parent anchor.
    # Keep the anchored parent link once in the folio.
    refs = t.get("port_sources", t.get("from", []))
    anchored = {src.split("#", 1)[0] for src in refs if "#" in src}
    for src in refs:
        if src in anchored:
            continue
        library, _, entry = src.partition(":")
        entry, _, decl = entry.partition("#")
        if library == "FormalChem":
            path, folder = registry[entry], ROOT / "vendor" / library
        elif library in UPSTREAM:  # imported libraries keep upstream's layout; an entry is a module or a directory
            path = entry.replace(".", "/")
            folder = next((d for d in FOLDERS[library] if (d / path).with_suffix(".lean").is_file()), None)
            if folder:
                path += ".lean"
        else:
            continue
        repo, pin = UPSTREAM[library]
        kind = "blob" if path.endswith(".lean") else "tree"
        anchor = ""
        if decl:  # the file holds several catalogue results; point at this one
            line = declaration_line(folder / path, decl)
            if line is None:
                raise ValueError(f"{src}: {path} declares no theorem or lemma {decl}")
            anchor = f"#L{upstream_line(library, path, line)}"
        link = {"name": f"{library}:{entry}", "url": f"{repo}/{kind}/{pin}/{upstream_path(library, path)}{anchor}", "state": "external"}
        if library == "FormalChem":
            members = [path] if kind == "blob" else [f for f in files if f.startswith(path + "/")]
            if not members:
                raise ValueError(f"No Lean files for {src}")
            states = {files[f]["state"] for f in members}
            state = "unverified" if "unverified" in states else "modified" if "modified" in states else "unchanged"
            link.update(state=state, path=path, count=len(members))
            if anchor:
                link["line"] = line
        if kind == "blob":
            link.update(fix_credit(library, path, link["state"]))
        if t.get("status") == "port-pending":
            link.update(state="port-pending", declaration=decl)
        links.append(link)
    # Append drafts after admitted sources so existing source indices stay stable.
    if "draft_modules" in t:
        for path in draft_sources(t):
            links.append({"name": path.relative_to(ROOT).as_posix(), "text": path.read_text(),
                          "draft": True})
    return links



def explanations():
    """Collect bilingual explanations and their independent review records."""
    out = {}
    for path in sorted(EXPLAIN.glob("*/*.md")):
        head, _, body = path.read_text().removeprefix("---\n").partition("\n---\n")
        meta = dict(line.split(": ", 1) for line in head.splitlines())
        sections = [body.partition(heading)[2].partition("\n## ")[0].strip() for heading in EXPLAIN_PARTS]
        out[meta["id"]] = {"en": sections[0], "zh": sections[1], "reviewed": meta["reviewed"].strip('"') or None}
    return out


def proposition_links(theory, registry, files, sources=None):
    result = []
    indices = {s["name"]: i for i, s in enumerate(sources or []) if "text" in s}
    for prop in theory["propositions"]:
        if prop.get("retired"):
            continue
        if "source" not in prop:
            base = "CoelestisStatements" if theory["status"] == "stated" else "Coelestis"
            path = ROOT / base / (theory["module"].replace(".", "/") + ".lean")
            declaring, line = local_declaration(theory, prop["lean"], base)
            if line is None:
                raise ValueError(f"Cannot locate {prop['lean']} in {path}")
            link = {**prop, "line": line}
            if declaring != path:
                link["file"] = declaring.relative_to(ROOT).as_posix()
            if sources is not None:
                # The first target can itself live outside the catalogue module.
                name = declaring.relative_to(ROOT).as_posix()
                if name not in indices:
                    indices[name] = len(sources)
                    sources.append({"name": name, "text": declaring.read_text(), "component": True})
                if indices[name]:
                    link["sourceIndex"] = indices[name]
            result.append(link)
        else:
            library, _, entry = prop["source"].partition(":")
            entry, _, anchor = entry.partition("#")
            source = proposition_source_file(FOLDERS, registry, library, entry, prop.get("file"))
            if source is None:
                raise ValueError(f"Cannot resolve proposition source {prop['source']}")
            line = proposition_declaration_line(source, prop["lean"], anchor=anchor or None,
                                                kind=prop.get("kind", "theorem"))
            if line is None:
                raise ValueError(f"Cannot locate {prop['lean']} in {source}")
            roots = [registry.folder] if library == "FormalChem" else FOLDERS[library]
            path = next(source.relative_to(root).as_posix() for root in roots if source.is_relative_to(root))
            repo, pin = UPSTREAM[library]
            result.append({**prop, **fix_credit(library, path, files.get(path, {}).get("state") if library == "FormalChem" else None),
                           "url": f"{repo}/blob/{pin}/{upstream_path(library, path)}#L{upstream_line(library, path, line)}"})
    return result


def sandbox_record(theory, ledger):
    """Only attach a historical result to matching files and exact declarations."""
    record = ledger["verified"].get(theory["id"])
    if not record or theory["status"] not in ("proved", "proved-partial") or "module" not in theory or not sandbox_receipts.matches(record, theory_config(theory)):
        return {}
    return {"sandbox": {"bundle": record["input_sha256"], "toolchain": record["toolchain"],
                        "receipt": record["receipt_sha256"], "checkedAt": record["checked_at"],
                        "declarations": theory["lean"]}}


def input_fingerprint():
    """Hash source files whose contents feed the generated site snapshot."""
    roots = ("ROADMAP.md", "catalog", "Coelestis", "CoelestisStatements", "CoelestisShared",
             "lean-toolchain", "lake-manifest.json", "lakefile.toml", "vendor", "docs/explain", "docs/generated/formalchem-blobs.json",
             "census/libraries.toml")
    paths = []
    for name in roots:
        path = ROOT / name
        if path.is_file():
            paths.append(path)
        elif path.is_dir():
            paths.extend(p for p in path.rglob("*") if p.is_file())
    digest = hashlib.sha256()
    for path in sorted(paths):
        digest.update(path.relative_to(ROOT).as_posix().encode())
        digest.update(path.read_bytes())
    return digest.hexdigest()


def main():
    # Keep one committed source revision across the complete multi-file export.
    # Dirty worktrees remain supported, while a branch move during generation is rejected.
    revision = subprocess.check_output(
        ["git", "rev-parse", "--verify", "HEAD"], cwd=ROOT, text=True
    ).strip()
    source_fingerprint = input_fingerprint()
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(ROOT / "site" / "sky.json"))
    args = ap.parse_args()

    directions = {}
    shared = {}
    topics = {}
    for line in (ROOT / "ROADMAP.md").read_text().splitlines():
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) == 2 and " + " in cells[0]:
            for number in cells[1].split(","):
                n = int(number)
                assert n not in shared
                shared[n] = cells[0].split(" + ")
        if len(cells) == 3 and re.fullmatch(r"\d+\.\d+", cells[0]):
            parent, index = map(int, cells[0].split("."))
            en, zh = cells[1].split(" / ")
            items = topics.setdefault(parent, [])
            assert index == len(items) + 1, cells[0]
            items.append({"en": en, "zh": zh})
        m = ROW.match(line)
        if m:
            n = int(m[1])
            directions[n] = {"n": n, "en": m[2], "zh": ZH[n], "scope": m[3],
                             "phase": phase_of(n), "charted": m[4] == "yes", "namespace": None}

    fields = ["Chemistry", "Physics", "Materials"]
    assert shared.keys() <= directions.keys()
    assert topics.keys() == set(range(32, 56))
    for n, d in directions.items():
        primary = fields[max(0, d["phase"] - 2)]
        d["fields"] = shared.get(n, [primary])
        assert primary in d["fields"] and set(d["fields"]) <= set(fields)
        d["topics"] = topics.get(n, [])

    registry = Registry(formalchem_registry())
    registry.folder = ROOT / "vendor" / "FormalChem"
    snapshot = formalchem_snapshot()
    ledger = json.loads(sandbox_receipts.LEDGER.read_text())
    theories, bib = [], load_bib()[0]
    references = {}
    for f, d in load():
        n = d["direction"]
        directions[n]["namespace"] = d.get("namespace")
        directions[n]["catalog"] = f"catalog/{f.name}"
        for t in d["theory"]:
            citations = reference_roles.references(t)
            for key in t.get("ref", []):
                references.setdefault(key, []).append(t["id"])
            sources = source_links(t, registry, snapshot["files"])
            theories.append({
                "id": t["id"], "name": t["name"], "dir": n,
                "who": t.get("who") or None, "year": t.get("year") or None,
                "setting": t["setting"], "status": t["status"],
                "sources": sources,
                **sandbox_record(t, ledger),
                **({"propositions": proposition_links(t, registry, snapshot["files"], sources)} if t.get("propositions") else {}),
                **{k: t[k] for k in ("contribution", "by", "reviewed", "crosslist", "coverage", "extensions") if k in t},
                "depends": t.get("depends", []), "from": t.get("from"),
                **{rel: t[rel] for rel in ("generalizes", "approximates", "equivalent") if rel in t},
                "note": t.get("note"), "ref": cite(t.get("ref"), bib),
                "references": [{**link, "citation": cite([link["key"]], bib)} for link in citations],
                # Publication of the earliest cited work, not historical priority.
                "referenceYear": min((int(bib[key]["year"]) for key in t.get("ref", [])
                                      if re.fullmatch(r"[0-9]{4}", bib.get(key, {}).get("year", ""))),
                                     default=None),
            })

    assert len(directions) == 55, len(directions)
    out = {"directions": [directions[k] for k in sorted(directions)],
           "theories": theories}
    target = Path(args.out)
    target.parent.mkdir(parents=True, exist_ok=True)
    # Build every related artifact in a sibling staging directory. A failed export
    # therefore cannot leave a mixed generation in the destination directory.
    staging = Path(tempfile.mkdtemp(prefix=f".{target.stem}.", dir=target.parent))
    try:
        staged_out = staging / target.name
        notes = explanations()
        concepts = write_concepts(staging / "concepts.json")
        by_theory = {}
        for concept in concepts:
            parents = {pid.split(".")[0] for pid in concept["propositions"]}
            for tid in parents.union(concept["theories"]):
                by_theory.setdefault(tid, []).append(concept["id"])
        local_files = {}
        for theory in theories:
            for source in theory["sources"]:
                if "text" in source:
                    text = source.pop("text")
                    digest = hashlib.sha256(text.encode()).hexdigest()
                    source["sha256"] = digest
                    local_files[digest] = text
            tid = theory["id"]
            if tid in notes:
                theory["explained"] = True
            if tid in by_theory:
                theory["conceptIds"] = by_theory[tid]
        staged_out.write_text(json.dumps(out, ensure_ascii=False, separators=(",", ":")))
        (staging / "collections.json").write_text(json.dumps(
            collections_data(theories, references, bib), ensure_ascii=False, separators=(",", ":")))
        write_archive(staging / "sources.gz", local_files)
        write_archive(staging / "formalchem.gz", snapshot)
        (staging / "explain.json").write_text(json.dumps(notes, ensure_ascii=False, separators=(",", ":")))
        current_revision = subprocess.check_output(
            ["git", "rev-parse", "--verify", "HEAD"], cwd=ROOT, text=True
        ).strip()
        if current_revision != revision:
            raise RuntimeError(f"source revision changed during export: {revision} -> {current_revision}")
        if input_fingerprint() != source_fingerprint:
            raise RuntimeError("source files changed during export")
        names = (target.name, "collections.json", "concepts.json", "sources.gz", "formalchem.gz", "explain.json")
        backup = staging / "backup"
        backup.mkdir()
        existed = {}
        for name in names:
            destination = target.parent / name
            existed[name] = destination.is_file()
            if existed[name]:
                shutil.copy2(destination, backup / name)
        published = []
        try:
            for name in names:
                staged = staging / name
                if not staged.is_file():
                    raise RuntimeError(f"export did not produce {name}")
                staged.replace(target.parent / name)
                published.append(name)
        except BaseException:
            for name in published:
                destination = target.parent / name
                if existed[name]:
                    shutil.copy2(backup / name, destination)
                elif destination.exists():
                    destination.unlink()
            raise
        charted = sum(d["charted"] for d in directions.values())
        print(f"{len(theories)} theories, {charted}/55 charted directions -> {args.out}")
    finally:
        shutil.rmtree(staging, ignore_errors=True)


if __name__ == "__main__":
    main()
