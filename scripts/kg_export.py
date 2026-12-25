#!/usr/bin/env python3
"""Export the committed Atlas knowledge graph with typed evidence."""
import argparse
import csv
import gzip
import io
import json
import re
import subprocess
import tempfile
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def resolve_revision(rev):
    return git("rev-parse", "--verify", "--end-of-options", f"{rev}^{{commit}}").decode().strip()


def load_snapshot(rev):
    """Return published catalogue and compiled-reference data at one commit."""
    revision = resolve_revision(rev)
    sky = read_json(git("show", f"{revision}:site/sky.json"))
    proof = read_json(gzip.decompress(git("show", f"{revision}:site/interior.gz")))
    return sky, proof


# Relationship directions follow the wording of the original record.
THEORY_RELATIONS = ("depends", "generalizes", "approximates", "equivalent")
PROOF_BACKED = {"proved", "imported", "imported-improved", "imported-partial", "imported-statement", "imported-statement-extended"}
PROOF_PATH = "site/interior.gz"
SKY_PATH = "site/sky.json"


def read_json(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON key {key!r}")
            result[key] = value
        return result

    return json.loads(raw, object_pairs_hook=unique)


def find_cycle_remainder(pairs):
    """Return the nodes blocked by cycles, including downstream nodes."""
    children, incoming = defaultdict(list), Counter()
    for source, target in pairs:
        children[source].append(target)
        incoming[target] += 1
        incoming.setdefault(source, 0)
    queue = deque(node for node, count in incoming.items() if count == 0)
    while queue:
        for child in children.get(queue.popleft(), ()):
            incoming[child] -= 1
            if incoming[child] == 0:
                queue.append(child)
    return sorted(node for node, count in incoming.items() if count)


class KnowledgeGraph:
    def __init__(self):
        self.nodes = {}
        self.edges = {}
        self.warnings = []

    def node(self, kind, key, label, evidence, **attributes):
        node_id = f"{kind}:{key}"
        if key is None or not str(key).strip() or node_id in self.nodes:
            raise ValueError(f"missing or duplicate node ID {node_id!r} at {evidence}")
        self.nodes[node_id] = dict(id=node_id, kind=kind, label=label,
                                   evidence=evidence, **attributes)
        return node_id

    def edge(self, source, kind, target, evidence, *, directed=True):
        if not directed:
            source, target = sorted((source, target))
        key = (source, kind, target)
        row = self.edges.setdefault(
            key, dict(source=source, kind=kind, target=target, directed=directed, evidence=[])
        )
        if evidence in row["evidence"]:
            raise ValueError(f"duplicate edge {key} at {evidence}")
        row["evidence"].append(evidence)

    def validate(self, proof):
        theory_pairs = set()
        for edge in self.edges.values():
            if edge["kind"] in THEORY_RELATIONS:
                pair = tuple(sorted((edge["source"], edge["target"])))
                if pair in theory_pairs or len(edge["evidence"]) != 1:
                    raise ValueError(f"duplicate curated theory pair {pair}")
                theory_pairs.add(pair)
            for end in (edge["source"], edge["target"]):
                if end not in self.nodes:
                    raise ValueError(f"missing node {end!r} for edge {edge}")
                if self.nodes[end].get("retired") and edge["kind"] != "has_proposition":
                    raise ValueError(f"edge {edge} targets retired node {end}")
        derivation = (
            (a, b) if rel == "generalizes" else (b, a)
            for a, rel, b in self.edges if rel in THEORY_RELATIONS[:-1]
        )
        prerequisites = ((a, b) for a, rel, b in self.edges if rel == "proposition_depends")
        references = ((a, b) for a, node in proof["nodes"].items() for b in node["deps"])
        for name, pairs in (("theory derivation", derivation),
                            ("proposition prerequisites", prerequisites),
                            ("compiled references", references)):
            if blocked := find_cycle_remainder(pairs):
                raise ValueError(f"{name}: cycle blocks {len(blocked)} nodes, including {blocked[:10]}")
        for name, node in proof["nodes"].items():
            if missing := {dep for dep in node["deps"] if dep not in proof["nodes"]}:
                raise ValueError(f"{name}: missing compiled reference targets {sorted(missing)}")
            if len(node["deps"]) != len(set(node["deps"])):
                raise ValueError(f"{name}: duplicate compiled reference targets")


def read_blob(revision, path):
    return git("show", f"{revision}:{path}")


def tree_paths(revision, path):
    return git("ls-tree", "-r", "--name-only", revision, path).decode().splitlines()


def source_node(graph, name, url, evidence, **metadata):
    # URL anchors identify selections rather than entire modules or libraries.
    key = url or name
    node_id = f"source:{key}"
    if node_id not in graph.nodes:
        graph.node("source", key, name, evidence, url=url, **metadata)
    return node_id


def build_graph(revision, sky, proof):
    import tomllib

    graph = KnowledgeGraph()
    published = {}
    for theory in sky["theories"]:
        tid = theory["id"]
        if not tid or tid in published:
            raise ValueError(f"missing or duplicate published theory {tid!r}")
        published[tid] = theory
    for direction in sky["directions"]:
        graph.node("direction", direction["n"], direction["en"], SKY_PATH,
                   **{k: v for k, v in direction.items() if k not in ("n", "en")})
    for name, declaration in sorted(proof["nodes"].items()):
        graph.node("declaration", name, name, PROOF_PATH,
                   declaration_kind=declaration["kind"], module=declaration["module"],
                   truncated=declaration["truncated"], compiled=True)
    catalog_paths = [
        path for path in tree_paths(revision, "catalog")
        if Path(path).parent.as_posix() == "catalog" and Path(path).name[:2].isdigit()
        and path.endswith(".toml")
    ]
    # BibTeX keys may repeat across direction files, so use Atlas's merged
    # bibliographic index and its existing consistency checks.
    bib, bib_paths = load_literature(revision)
    propositions = {}
    expected_roots = set()
    for path in catalog_paths:
        catalog = tomllib.loads(read_blob(revision, path).decode())
        for theory in catalog["theory"]:
            tid = theory["id"]
            record = f"{path}#{tid}"
            sky_props = check_sky(theory, catalog["direction"], published.get(tid, {}), record)
            props = theory.get("propositions", [])
            attributes = {k: v for k, v in theory.items()
                          if k not in (*THEORY_RELATIONS, "id", "name", "propositions", "ref", "lean")}
            parent = graph.node("theory", tid, theory["name"], record, **attributes)
            graph.edge(parent, "in_direction", f"direction:{catalog['direction']}", record)
            for relation in THEORY_RELATIONS:
                for other in theory.get(relation, []):
                    if tid == other:
                        raise ValueError(f"{record}: {relation} links to itself")
                    graph.edge(parent, relation, f"theory:{other}", record,
                               directed=relation != "equivalent")
            for pid in theory.get("crosslist", []):
                graph.edge(parent, "crosslists", f"proposition:{pid}", f"{record}:crosslist")
            for key in theory.get("ref", []):
                if key not in bib:
                    raise ValueError(f"{record}: missing bibliography key {key!r}")
                target = f"literature:{key}"
                if target not in graph.nodes:
                    graph.node("literature", key, bib[key].get("title", key),
                               bib_paths[key], bibtex_key=key, fields=bib[key])
                graph.edge(parent, "cites", target, f"{record}:ref")
            for source in published.get(tid, {}).get("sources", []):
                node = source_node(graph, source["name"], source.get("url"), SKY_PATH,
                                   **{k: v for k, v in source.items() if k not in ("name", "url", "text")})
                graph.edge(parent, "source", node,
                           f"{SKY_PATH}#{tid}/sources/{source['name']}:{source.get('url', '')}")
            for name in theory.get("lean", []):
                candidates = set(proof["roots"].get(tid, []))
                candidates.update(prop["lean"] for prop in props if not prop.get("retired"))
                name = name.removeprefix("_root_.")
                if "." not in name and name not in candidates:
                    matches = sorted(value for value in candidates if value.endswith("." + name))
                    if len(matches) != 1:
                        raise ValueError(f"{record}: unqualified Lean declaration {name!r} resolves to {matches}")
                    name = matches[0]
                link_declaration(graph, parent, name, f"{record}:lean")
            for prop in props:
                pid = prop["id"]
                if not re.fullmatch(re.escape(tid) + r"\.[1-9][0-9]*", pid):
                    raise ValueError(f"{record}: invalid proposition ID {pid!r}")
                evidence = f"{path}#{pid}"
                node = graph.node("proposition", pid, prop.get("name", pid), evidence,
                                  **{k: v for k, v in prop.items() if k not in ("id", "name", "lean", "kind", "depends")},
                                  proposition_kind=prop.get("kind", "theorem"))
                propositions[pid] = prop
                graph.edge(parent, "has_proposition", node, evidence)
                if prop.get("retired"):
                    continue
                if (theory["status"] in PROOF_BACKED or (theory["status"] == "proved-partial" and "module" in theory)) and prop.get("kind", "theorem") == "theorem":
                    expected_roots.add(pid)
                for other in prop.get("depends", []):
                    graph.edge(node, "proposition_depends", f"proposition:{other}", evidence)
                link_declaration(graph, node, prop["lean"], f"{evidence}:lean")
                if prop.get("source"):
                    url = sky_props.get(pid, {}).get("url")
                    source = source_node(graph, prop["source"], url, evidence)
                    graph.edge(node, "source", source, f"{evidence}:source")
    catalog_theories = {node.removeprefix("theory:") for node in graph.nodes if node.startswith("theory:")}
    if catalog_theories != published.keys():
        raise ValueError("catalogue and published theory IDs differ: "
                         f"{sorted(catalog_theories ^ published.keys())}")
    if missing := expected_roots - proof["propositionRoots"].keys():
        raise ValueError(f"missing compiled roots for active theorem propositions: {sorted(missing)}")
    add_compiled_roots(graph, proof, propositions)
    add_editorial_layers(graph, revision, propositions)
    graph.validate(proof)
    return graph



def check_sky(theory, direction, published, evidence):
    if not published:
        raise ValueError(f"{evidence}: theory missing from {SKY_PATH}")
    for field in ("status", "name", "setting", "from", "crosslist", "coverage", "extensions", *THEORY_RELATIONS):
        default = [] if field in THEORY_RELATIONS or field in ("crosslist", "extensions") else None
        if theory.get(field, default) != published.get(field, default):
            raise ValueError(f"{evidence}: {field} differs from {SKY_PATH}")
    if direction != published["dir"]:
        raise ValueError(f"{evidence}: direction differs from {SKY_PATH}")
    sky_props, catalog_props = {}, {}
    for props, index, source in (
        (published.get("propositions", []), sky_props, SKY_PATH),
        (theory.get("propositions", []), catalog_props, evidence),
    ):
        for prop in props:
            if prop["id"] in index:
                raise ValueError(f"{source}: duplicate proposition ID {prop['id']!r}")
            index[prop["id"]] = prop
    active = {key for key, prop in catalog_props.items() if not prop.get("retired")}
    if active != sky_props.keys():
        raise ValueError(f"{evidence}: active propositions differ from {SKY_PATH}")
    for pid in sorted(active):
        for key, value in catalog_props[pid].items():
            if sky_props[pid].get(key) != value:
                raise ValueError(f"{evidence}: {pid} {key} differs from {SKY_PATH}")
    return sky_props


def load_literature(revision):
    from check_catalog import load_bib

    paths = defaultdict(list)
    with tempfile.TemporaryDirectory() as tmp:
        for path in tree_paths(revision, "catalog/refs"):
            if not path.endswith(".bib"):
                continue
            raw = read_blob(revision, path)
            (Path(tmp) / Path(path).name).write_bytes(raw)
            for key in re.findall(rb"^@[^\n{]*\{([^\n,]+)", raw, re.M):
                name = key.decode().strip()
                paths[name].append(f"{path}#{name}")
        bibliography, errors = load_bib(Path(tmp))
    if errors:
        raise ValueError("\n".join(errors))
    return bibliography, dict(paths)


def link_declaration(graph, source, name, evidence):
    name = name.removeprefix("_root_.")
    target = f"declaration:{name}"
    if target not in graph.nodes:
        graph.node("declaration", name, name, evidence, compiled=False)
    graph.edge(source, "declares", target, evidence)


def add_compiled_roots(graph, proof, propositions):
    for tid, declarations in sorted(proof["roots"].items()):
        for name in declarations:
            if name not in proof["nodes"]:
                raise ValueError(f"{tid}: compiled root {name!r} missing from snapshot")
            graph.edge(f"theory:{tid}", "compiled_root", f"declaration:{name}", f"{PROOF_PATH}#roots/{tid}")
    for pid, name in sorted(proof["propositionRoots"].items()):
        if name not in proof["nodes"]:
            raise ValueError(f"{pid}: compiled root {name!r} missing from snapshot")
        if name != propositions.get(pid, {}).get("lean", "").removeprefix("_root_."):
            raise ValueError(f"{pid}: compiled root {name!r} differs from catalogue declaration")
        parent = pid.rpartition(".")[0]
        if name not in proof["roots"].get(parent, []):
            raise ValueError(f"{pid}: compiled root {name!r} missing from theory {parent} roots")
        graph.edge(f"proposition:{pid}", "compiled_root", f"declaration:{name}",
                   f"{PROOF_PATH}#propositionRoots/{pid}")


def add_editorial_layers(graph, revision, propositions):
    concepts_path = "site/concepts.json"
    for concept in read_json(read_blob(revision, concepts_path)):
        cid = concept["id"]
        evidence = f"{concepts_path}#{cid}"
        node = graph.node("concept", cid, concept["en"], evidence,
                          **{k: v for k, v in concept.items() if k not in ("id", "propositions", "theories")})
        for field, kind in (("theories", "theory"), ("propositions", "proposition")):
            for target in concept[field]:
                graph.edge(node, "indexes", f"{kind}:{target}", evidence)
    for path in tree_paths(revision, "docs/proposition-review"):
        if not Path(path).name.startswith("directions-") or not path.endswith(".json"):
            continue
        for note in read_json(read_blob(revision, path)):
            pid = note["id"]
            evidence = f"{path}#{pid}"
            if note["lean"] != propositions.get(pid, {}).get("lean"):
                graph.warnings.append(f"{evidence}: no matching active catalogue declaration")
                continue
            node = graph.node("assumption_note", pid, pid, evidence,
                              **{k: v for k, v in note.items() if k not in ("id", "evidence")},
                              lean_evidence=note["evidence"], review_status="preliminary")
            graph.edge(f"proposition:{pid}", "has_assumption_note", node, evidence)


def compiled_edges(proof):
    for name, node in sorted(proof["nodes"].items()):
        for dependency in sorted(node["deps"]):
            yield dict(source=f"declaration:{name}", kind="compiled_references",
                       target=f"declaration:{dependency}", directed=True,
                       evidence=[f"{PROOF_PATH}#nodes/{name}/deps"])


def json_string(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def build_report(revision, graph, proof, include_compiled):
    used = {end for edge in graph.edges.values() for end in (edge["source"], edge["target"])}
    used_compiled = {
        f"declaration:{name}" for source, node in proof["nodes"].items()
        for name in ([source] + node["deps"] if node["deps"] else ())
    }
    compiled_count = sum(len(node["deps"]) for node in proof["nodes"].values())
    edge_counts = Counter(edge["kind"] for edge in graph.edges.values())
    edge_counts["compiled_references"] = compiled_count
    linked_theories = {
        end for source, kind, target in graph.edges if kind in THEORY_RELATIONS
        for end in (source, target)
    }
    return {
        "schema_version": 1,
        "revision": revision,
        "compiled_snapshot_toolchain": proof["version"],
        "node_counts": dict(Counter(node["kind"] for node in graph.nodes.values())),
        "edge_counts": dict(edge_counts),
        "embedded_compiled_references": include_compiled,
        "compiled_reference_file": "compiled-references.csv.gz",
        "compiled_snapshot_truncated_declarations": sum(row["truncated"] for row in proof["nodes"].values()),
        "isolated_nodes": sorted(graph.nodes.keys() - used - used_compiled),
        "theories_without_curated_theory_links": sorted(
            node["id"].removeprefix("theory:") for node in graph.nodes.values()
            if node["kind"] == "theory" and node["id"] not in linked_theories
        ),
        "warnings": graph.warnings,
    }


def attributes(row, fields):
    return {key: value for key, value in row.items() if key not in fields}


def write_csv(out, rows, fields):
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(fields + ("attributes",))
    for row in rows:
        writer.writerow([json_string(row[key]) if isinstance(row[key], (list, dict, bool))
                         else row[key] for key in fields] + [json_string(attributes(row, fields))])


def graphml_item(out, tag, xml_attributes, values):
    item = ET.Element(tag, xml_attributes)
    for key, value in values.items():
        data = ET.SubElement(item, "data", key=key)
        data.text = value if isinstance(value, str) else json_string(value)
    out.write(ET.tostring(item, encoding="unicode") + "\n")


def write_graphml(out, report, nodes, edges):
    out.write('<?xml version="1.0" encoding="UTF-8"?>\n'
              '<graphml xmlns="http://graphml.graphdrawing.org/xmlns">\n')
    for key, scope in (("report", "graph"), ("node_id", "node"), ("kind", "all"),
                       ("label", "node"), ("evidence", "all"), ("attributes", "node")):
        element = ET.Element("key", id=key, attrib={"for": scope, "attr.name": key, "attr.type": "string"})
        out.write(ET.tostring(element, encoding="unicode") + "\n")
    out.write('<graph id="atlas" edgedefault="directed">\n')
    metadata = ET.Element("data", key="report")
    metadata.text = json_string(report)
    out.write(ET.tostring(metadata, encoding="unicode") + "\n")
    node_ids = {}
    for index, node in enumerate(nodes):
        node_ids[node["id"]] = xml_id = f"n{index}"
        graphml_item(out, "node", {"id": xml_id}, {
            "node_id": node["id"], "kind": node["kind"], "label": node["label"],
            "evidence": node["evidence"],
            "attributes": attributes(node, ("id", "kind", "label", "evidence")),
        })
    for edge in edges:
        graphml_item(out, "edge", {
            "source": node_ids[edge["source"]], "target": node_ids[edge["target"]],
            "directed": json_string(edge["directed"]),
        }, {"kind": edge["kind"], "evidence": edge["evidence"]})
    out.write("</graph>\n</graphml>\n")


def export(revision, output, graph, proof, include_compiled=False):
    report = build_report(revision, graph, proof, include_compiled)
    nodes = [graph.nodes[key] for key in sorted(graph.nodes)]

    def edges():
        for key in sorted(graph.edges):
            yield graph.edges[key]
        if include_compiled:
            yield from compiled_edges(proof)

    output.mkdir(parents=True, exist_ok=True)
    node_fields = ("id", "kind", "label", "evidence")
    edge_fields = ("source", "target", "kind", "directed", "evidence")
    with tempfile.TemporaryDirectory(prefix=".kg-", dir=output) as tmp:
        staging = Path(tmp)
        with (staging / "graph.json").open("w", encoding="utf-8", newline="\n") as out:
            out.write('{"metadata":' + json_string(report) + ',"nodes":[')
            out.write(",\n".join(map(json_string, nodes)))
            out.write('],"edges":[')
            for index, edge in enumerate(edges()):
                out.write((",\n" if index else "") + json_string(edge))
            out.write("]}\n")
        with (staging / "graph.graphml").open("w", encoding="utf-8", newline="\n") as out:
            write_graphml(out, report, nodes, edges())
        for filename, rows, fields in (("nodes.csv", nodes, node_fields), ("edges.csv", edges(), edge_fields)):
            with (staging / filename).open("w", encoding="utf-8", newline="") as out:
                write_csv(out, rows, fields)
        with (staging / "compiled-references.csv.gz").open("wb") as raw:
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=6) as zipped:
                with io.TextIOWrapper(zipped, encoding="utf-8", newline="") as out:
                    write_csv(out, compiled_edges(proof), edge_fields)
        (staging / "validation.json").write_text(json_string(report) + "\n", encoding="utf-8")
        for path in sorted(staging.iterdir()):
            path.replace(output / path.name)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rev", default="HEAD", help="committed Git revision")
    parser.add_argument("--out", type=Path, required=True, help="directory for exported files")
    parser.add_argument("--include-compiled-references", action="store_true",
                        help="also embed every compiled reference in JSON, GraphML and edges.csv")
    args = parser.parse_args()
    try:
        revision = resolve_revision(args.rev)
        sky, proof = load_snapshot(revision)
        graph = build_graph(revision, sky, proof)
        report = export(revision, args.out, graph, proof, args.include_compiled_references)
    except (OSError, subprocess.CalledProcessError, KeyError, ValueError) as error:
        parser.exit(1, f"kg_export: {error}\n")
    print(f"{report['revision'][:12]}: {sum(report['node_counts'].values()):,} nodes, "
          f"{sum(report['edge_counts'].values()):,} edges, {len(report['warnings'])} warnings. "
          f"Exports written to {args.out}.")


if __name__ == "__main__":
    main()
