"""Stage an unchanged upstream Lean import, then verify or apply a reviewed proposal."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import check_catalog as catalog  # noqa: E402
from vendor_declaration_census import scan_file, uncomment  # noqa: E402

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load_recipe(path):
    r = tomllib.loads(path.read_text())
    libs = tomllib.loads((ROOT / "census/libraries.toml").read_text())["library"]
    lib = next((item for item in libs if item["id"] == r["library"]), None)
    if not lib and "upstream" in r:
        source = r["upstream"]
        url = source["repo"]
        require(
            not any(
                item["repo"].rstrip("/").lower() == url.rstrip("/").lower()
                or item["id"].lower() == r["library"].lower()
                for item in libs
            ),
            "Upstream already listed. Reuse its existing library ID.",
        )
        lib = dict(
            id=r["library"],
            name=url.split("/")[-1],
            repo=url,
            license=source["license"],
            pin=source["pin"],
            directions=[r["direction"]],
            covers=r["name"],
            tier=3,
            plan="new",
            census=url,
        )
    require(lib and lib["plan"] in ("reference", "vendored", "new"), "Register or resolve the library first")
    require(lib["license"] in ("MIT", "Apache-2.0"), "Unsupported or unresolved licence")
    require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", lib["id"]), "Invalid library id")
    require(re.fullmatch(r"https://github.com/[\w.-]+/[\w.-]+", lib["repo"]), "Unsupported repository")
    repo = lib["repo"].split("github.com/")[1]
    pin = r["commit"]
    require(re.fullmatch(r"(?:[0-9a-f]{40}|[0-9a-f]{64})", pin), "Use a full commit ID")
    if lib.get("commit"):
        require(pin == lib["commit"], "Vendored commit mismatch")
    elif lib["plan"] == "reference":
        audited = set()
        for filename, col in [("audit.csv", "commit"), ("review-audit.csv", "release_commit")]:
            with (ROOT / "census/survey" / filename).open() as f:
                audited.update(
                    row[col]
                    for row in csv.DictReader(f)
                    if row["repository"].lower() == repo.lower()
                    and row.get("archive_status", "scanned") == "scanned"
                    and row["license_metadata"] == lib["license"]
                )
        require(pin in audited, "No matching scanned release and licence")
    modules = r["modules"]
    require(
        isinstance(modules, list)
        and modules
        and all(NAME.fullmatch(x) for x in modules)
        and len(set(modules)) == len(modules),
        "List unique Lean modules in dependency order",
    )
    require(type(r["direction"]) is int and 1 <= r["direction"] <= 55, "Invalid direction")
    require(r["direction"] in lib["directions"], "Direction not in library census")
    require(r["status"] in ("imported", "imported-partial"), "Expected imported or imported-partial")
    require(r["setting"] in catalog.SETTING, "Bad setting")
    require(r["note"].strip() and r["name"].strip(), "Describe the physical model and limitations")
    require(re.fullmatch(r"[A-Z]+-\d{2,}", r["id"]), "Invalid theory ID")
    require(isinstance(r["proposition"], list) and r["proposition"], "Select at least one theorem")
    for field in ("id", "lean"):
        require(len({p[field] for p in r["proposition"]}) == len(r["proposition"]), "Duplicate " + field)
    for p in r["proposition"]:
        require(re.fullmatch(re.escape(r["id"]) + r"\.[1-9]\d*", p["id"]), "Invalid proposition ID")
        require(
            p["module"] in modules and NAME.fullmatch(p["lean"]) and p["name"].strip(),
            "Invalid module, declaration or title",
        )
    return r, lib


def remote(lib, pin, path):
    repo = lib["repo"].split("github.com/")[1]
    return subprocess.check_output(
        [
            "gh",
            "api",
            f"repos/{repo}/contents/{path}?ref={pin}",
            "-H",
            "Accept: application/vnd.github.raw+json",
        ],
        timeout=90,
    )


def module_path(name):
    return name.replace(".", "/") + ".lean"


def selected_modules(r):
    return list(dict.fromkeys(p["module"] for p in r["proposition"]))


def collect(r, lib, cache=None):
    # Never execute a downloaded lakefile, CI workflow or install script.
    files = {}
    if lib["plan"] != "vendored" and cache is None:
        repo = lib["repo"].split("github.com/")[1]

        def metadata(endpoint):
            return json.loads(subprocess.check_output(["gh", "api", "repos/" + repo + endpoint], timeout=90))

        info = metadata("")
        require(
            not info["private"] and info.get("fork") is False and not info.get("parent")
            and info["full_name"].lower() == repo.lower(),
            "Check repository identity, visibility and fork status",
        )
        license_info = metadata("/license?ref=" + r["commit"])
        require(
            license_info["path"] == "LICENSE" and license_info["license"]["spdx_id"] == lib["license"],
            "Pinned licence does not match the recipe",
        )
        root = metadata("/contents?ref=" + r["commit"])
        notices = {x["name"] for x in root if x["name"].upper().startswith(("NOTICE", "LICENSE", "COPYING"))}
        require(
            notices <= {"LICENSE", *r.get("notices", [])}, "Inspect and include all notices: " + str(notices)
        )
    paths = ["LICENSE"]
    if lib["plan"] == "new":
        paths.append("lean-toolchain")
    for name in r.get("notices", []):
        require(re.fullmatch(r"(?:NOTICE|COPYING|LICENSE)(?:[.-][\w.-]+)?", name), "Unsafe notice name")
        paths.append(name)

    own = ROOT / "vendor" / lib["id"]
    folders = module_folders(ROOT) if lib["plan"] == "vendored" else set()

    def read(path, module=None):
        upstream = catalog.upstream_path(lib["id"], path) if path.endswith(".lean") or path == "lean-toolchain" else path
        local = own / path
        if folders and module and not local.exists() and module not in selected_modules(r):
            local = existing_module(module, folders)
            require(local is not None, "Missing dependency: " + module)
        if cache:
            data = (local if cache == own else cache / path).read_bytes()
        else:
            data = remote(lib, r["commit"], upstream)
        if lib["plan"] == "vendored":
            require(local.read_bytes() == data, "Local source differs: " + path)
        files[path] = data

    for path in paths:
        read(path)
    # Traverse only explicitly allowed local imports. Lean checks external imports at verification.
    order = {module: i for i, module in enumerate(r["modules"])}
    allowed = set(order)
    needed = set(selected_modules(r))
    for module in reversed(r["modules"]):
        if module not in needed:
            continue
        path = module_path(module)
        read(path, module)
        for line in uncomment(files[path].decode().splitlines()):
            if not line.strip() or line.strip() in {"module", "prelude"}:
                continue
            match = re.fullmatch(r"\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.']+)\s*", line)
            if not match:
                break
            dep = match[1]
            if dep in allowed:
                require(order[dep] < order[module], "Dependency must precede importer: " + dep)
                needed.add(dep)
    require(needed == allowed, "Remove unrelated or unresolved modules: " + ", ".join(sorted(allowed - needed)))
    if lib["plan"] == "new":
        require(
            files["lean-toolchain"].decode().strip().split(":")[-1] == lib["pin"],
            "Upstream toolchain mismatch",
        )
    marker = "MIT License" if lib["license"] == "MIT" else "Apache License"
    require(marker in files["LICENSE"].decode(), "Licence text needs manual inspection")
    for path, data in files.items():
        if path.endswith(".lean"):
            code = "\n".join(uncomment(data.decode().splitlines()))
            require(
                not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", code),
                "Needs manual proof audit: " + path,
            )
    for p in r["proposition"]:
        path = module_path(p["module"])
        decls = scan_file(ROOT / "vendor" / lib["id"] / path, lib["id"], files[path].decode())
        matches = [
            d
            for d in decls
            if not d["private"] and d["kind"] in ("theorem", "lemma") and d["name"] == p["lean"]
        ]
        require(len(matches) == 1, "Missing or ambiguous public declaration: " + p["lean"])
        p["line"] = matches[0]["line"]
        line = files[path].decode().splitlines()[p["line"] - 1]
        anchor = re.match(r"^(?:(?:public|protected|nonrec)\s+)*(?:theorem|lemma)\s+([\w'.]+)", line)
        require(anchor, "Declaration cannot be linked by the catalogue")
        p["source"] = f"{lib['id']}:{p['module']}#{anchor[1]}"
    return files


def verify(r, folder):
    env = os.environ.copy()
    env["LEAN_PATH"] = (
        str(folder)
        + os.pathsep
        + subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    )
    binary = (
        Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()) / "bin/lean"
    )

    def lean(*args):
        result = subprocess.run(
            [binary, "-DautoImplicit=false", *args],
            cwd=folder,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        require(not result.returncode and "uses 'sorry'" not in result.stdout, result.stdout[-3000:])
        return result.stdout

    for name in r["modules"]:
        file = Path(module_path(name))
        lean("-o", str(file.with_suffix(".olean")), str(file))
    check = folder / "AtlasImportCheck.lean"
    require(not check.exists(), "Reserved check module name")
    check.write_text(
        "".join("import " + m + "\n" for m in r["modules"])
        + "".join("#print axioms " + p["lean"] + "\n" for p in r["proposition"])
    )
    output = lean(check.name)
    for p in r["proposition"]:
        name = re.escape(p["lean"])
        hit = re.search(r"^'" + name + r"' depends on axioms: \[([^\]]*)\]", output, re.M)
        clean = re.search(r"^'" + name + r"' does not depend on any axioms$", output, re.M)
        require(
            clean or (hit and set(map(str.strip, hit[1].split(","))) <= ALLOWED),
            "Unverified axioms for " + p["lean"] + "\n" + output[-600:],
        )
    return output


def inline(value):
    if isinstance(value, dict):
        return "{" + ", ".join(k + "=" + inline(v) for k, v in value.items()) + "}"
    if isinstance(value, list):
        return "[" + ", ".join(map(inline, value)) + "]"
    return json.dumps(value, ensure_ascii=False)


def module_folders(root):
    targets = tomllib.loads((root / "lakefile.toml").read_text())["lean_lib"]
    folders = {root / t.get("srcDir", ".") for t in targets}
    folders.update(root / ".lake/packages" / p["name"] for p in catalog.lake_packages().values())
    return folders


def existing_module(module, folders):
    path = module_path(module)
    matches = [folder / path for folder in folders if (folder / path).is_file()]
    require(len(matches) <= 1, "Ambiguous local module: " + module)
    return matches[0] if matches else None


def reusable_modules(r, files, root, own=None):
    """Resolve exact dependency matches only. Never shadow an existing declaration."""
    folders = module_folders(root)
    reused = {}
    for module in r["modules"]:
        path = module_path(module)
        match = existing_module(module, folders)
        if not match or (own and match == own / path):
            continue
        local = match.relative_to(root)
        require(module not in selected_modules(r), f"Index the existing source for {module}: {local}")
        require(module.split(".")[0] not in {"CoelestisStatements", "CoelestisTest", "CoelestisImports"},
                "Invalid proof dependency: " + module)
        require(match.read_bytes() == files[path],
                f"Different source for {module} at {local}. Review the dependency before porting.")
        reused[module] = local.as_posix()
    return reused


def proposal(r, lib, files):
    name, tid = lib["id"], r["id"]
    groups = catalog.load()
    path, group = next((f, g) for f, g in groups if g["direction"] == r["direction"])
    theories = {t["id"]: t for _, g in groups for t in g["theory"]}
    require(
        any(t["id"].split("-")[0] == tid.split("-")[0] for t in group["theory"]), "Wrong direction prefix"
    )
    require(tid not in catalog.retired_ids(), "Retired theory ID")
    props = [{k: p[k] for k in ("id", "name", "lean", "source")} for p in r["proposition"]]
    entry = {k: r[k] for k in ("id", "name", "setting", "status", "note")}
    entry.update({"from": [p["source"] for p in props], "propositions": props})
    existing = theories.get(tid)
    if lib["plan"] == "vendored":
        require(
            existing and all(existing.get(k) == v for k, v in entry.items()), "Replay differs from catalogue"
        )
        return {}
    require(not (ROOT / "vendor" / name).exists(), "Never overwrite an existing vendor directory")
    reused = reusable_modules(r, files, ROOT)
    copied = [m for m in r["modules"] if m not in reused]
    for t in theories.values():
        require(
            not any(p.get("lean") in {x["lean"] for x in props} for p in t.get("propositions", [])),
            "Declaration already indexed in " + t["id"],
        )
        if t["id"] != tid:
            require(t["name"].casefold() != entry["name"].casefold(), "Duplicate title: " + t["id"])
    text = path.read_text()
    if existing:
        require(
            existing in group["theory"]
            and existing["status"] == "todo"
            and not any(k in existing for k in ("from", "propositions", "module", "lean", "reviewed"))
            and all(existing[k] == entry[k] for k in ("name", "setting")),
            "Conflicting existing theory",
        )
        lines = text.splitlines(keepends=True)
        match = [i for i, line in enumerate(lines) if line.lstrip().startswith('{id="' + tid + '",')]
        require(len(match) == 1 and lines[match[0]].rstrip().endswith("},"), "Expected a single-line todo")
        lines[match[0]] = "  " + inline({**existing, **entry}) + ",\n"
        text = "".join(lines)
    else:
        require(text.rstrip().endswith("]"), "Unexpected catalogue layout")
        text = text.rstrip()[:-1] + "  " + inline({**entry, "who": "", "year": 0}) + ",\n]\n"
    require(
        next(t for t in tomllib.loads(text)["theory"] if t["id"] == tid)["propositions"] == props,
        "Invalid generated catalogue",
    )
    result = {path.relative_to(ROOT).as_posix(): text.encode()}
    libfile = "census/libraries.toml"
    parts = (ROOT / libfile).read_text().split("[[library]]")
    if lib["plan"] == "new":
        newlib = {**lib, "tier": 0, "plan": "vendored", "commit": r["commit"]}
        parts[-1] = parts[-1].rstrip() + "\n\n"
        parts.append("\n" + "".join(f"{k} = {inline(v)}\n" for k, v in newlib.items()))
        rawfile = f"census/raw/upstream_{name}.json"
        require(not (ROOT / rawfile).exists(), "Survey record already exists")
        entry = dict(
            name=lib["name"],
            url=lib["repo"],
            kind="library",
            license=lib["license"],
            lean_version=lib["pin"],
            last_push="unknown",
            size="unknown",
            sorry="unchecked",
            directions=[{"n": r["direction"], "items": [r["name"]]}],
            paper=None,
            evidence=[f"{lib['repo']}/blob/{r['commit']}/{catalog.upstream_path(name, module_path(m))}" for m in r["modules"]],
            notes="Selected declarations only. " + r["note"],
        )
        raw = dict(area=name, searched="Pinned upstream module inspection", entries=[entry], gaps=[])
        result[rawfile] = (json.dumps(raw, ensure_ascii=False, indent=2) + "\n").encode()
    else:
        (index,) = [i for i, s in enumerate(parts) if re.search(r'^id = "' + name + r'"$', s, re.M)]
        parts[index] = re.sub(r"^tier = \d+$", "tier = 0", parts[index], flags=re.M).replace(
            'plan = "reference"', 'plan = "vendored"\ncommit = "' + r["commit"] + '"'
        )
    updated = "[[library]]".join(parts)
    require(
        {**lib, "plan": "vendored", "tier": 0, "commit": r["commit"]} in tomllib.loads(updated)["library"],
        "Unexpected library layout",
    )
    result[libfile] = updated.encode()
    omitted = {"lean-toolchain", *(module_path(m) for m in reused)}
    for path, data in files.items():
        if path not in omitted:
            result[f"vendor/{name}/{path}"] = data
    selected = selected_modules(r)
    provenance = "\n".join(
        (f"- Reused from `{reused[m]}` · " if m in reused else
         f"- {'Selected' if m in selected else 'Dependency'} · ") +
        f"[{module_path(m)}]({lib['repo']}/blob/{r['commit']}/{catalog.upstream_path(name, module_path(m))})"
        for m in r["modules"]
    )
    note = (
        f"### {tid} · {name}\n\n[{lib['name']}]({lib['repo']}/tree/{r['commit']}), "
        f"{lib['license']}, upstream {lib['pin']}. Unchanged files, no porting edits.\n\n" + r["note"] + "\n"
    )
    result[f"vendor/{name}/PORTING.md"] = (note + "\n" + provenance + "\n").encode()
    result["docs/imports.md"] = ((ROOT / "docs/imports.md").read_text().rstrip() + "\n\n" + note).encode()
    lake = (ROOT / "lakefile.toml").read_text()
    require(all(item["name"] != name for item in tomllib.loads(lake)["lean_lib"]), "Lake target collision")
    lake += f'\n[[lean_lib]]\nname = "{name}"\nsrcDir = "vendor/{name}"\nroots = {inline(copied)}\n'
    tomllib.loads(lake)
    result["lakefile.toml"] = lake.encode()
    # A stable per-theory entry lets Lake finish other imports during parallel admission.
    entry = "CoelestisImports/Admissions/" + tid.replace("-", "_") + ".lean"
    require(not (ROOT / entry).exists(), f"Import entry already exists: {entry}")
    result[entry] = "".join("import " + m + "\n" for m in selected).encode()
    start = (r["direction"] - 1) // 20 * 20 + 1
    for batch, suffix in [(f"directions-{start:02}-{min(55, start + 19):02}", "notes"), ("titles", "titles")]:
        file = "docs/proposition-review/" + batch + ".json"
        rows = []
        for p in r["proposition"]:
            require(
                p["role"] in ("result", "conditional", "supporting", "uncertain"), "Invalid scientific role"
            )
            if suffix == "notes":
                keys = ("id", "lean", "assumptions", "conclusion", "gap", "role")
                require(all(p[k].strip() for k in keys), "Missing scientific scope")
                rows.append(
                    {
                        **{k: p[k] for k in keys},
                        "evidence": f"vendor/{name}/{module_path(p['module'])}#L{p['line']}",
                    }
                )
            else:
                require(p["title"] == "accurate", "Resolve title discrepancies before admission")
                rows.append({"id": p["id"], "title": p["title"]})
        # Public checkouts omit the private review ledger. Validate the recipe
        # above in either case, and fail on an incomplete local ledger.
        if not (ROOT / "docs/proposition-review").exists():
            continue
        original = (ROOT / file).read_text()
        old = json.loads(original)
        require(not ({x["id"] for x in old} & {x["id"] for x in rows}), "Duplicate review ID")
        result[file] = (
            original.rstrip()[:-1].rstrip()
            + ",\n"
            + json.dumps(rows, ensure_ascii=False, indent=2)[2:]
            + "\n"
        ).encode()
    return result


def make_patch(changes, tmp):
    if not changes:
        return b""
    for path, data in changes.items():
        old, new = tmp / "old" / path, tmp / "new" / path
        require((ROOT / path).resolve().is_relative_to(ROOT.resolve()), "Path outside repository")
        if (ROOT / path).exists():
            old.parent.mkdir(parents=True, exist_ok=True)
            old.write_bytes((ROOT / path).read_bytes())
        new.parent.mkdir(parents=True, exist_ok=True)
        new.write_bytes(data)
    proc = subprocess.run(
        ["git", "diff", "--no-index", "--no-prefix", "--binary", "--", "old", "new"],
        cwd=tmp,
        stdout=subprocess.PIPE,
    )
    require(proc.returncode == 1, "No import diff")
    subprocess.run(["git", "apply", "--check", "-p1", "-"], input=proc.stdout, cwd=ROOT, check=True)
    return proc.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("recipe", type=Path)
    parser.add_argument("--verify", metavar="DIGEST", help="compile the inspected source proposal locally")
    parser.add_argument("--apply", action="store_true", help="apply only after successful verification")
    args = parser.parse_args()
    require(not args.apply or args.verify, "--apply requires --verify DIGEST")
    r, lib = load_recipe(args.recipe)
    cache = None
    if args.verify:
        require(re.fullmatch("[a-f0-9]{64}", args.verify), "Invalid digest")
        cache = ROOT / "build" / "imports" / lib["id"] / args.verify
    files = collect(r, lib, cache)
    changes = proposal(r, lib, files)
    with tempfile.TemporaryDirectory() as d:
        patch = make_patch(changes, Path(d))
    digest = hashlib.sha256(patch + json.dumps(r, sort_keys=True).encode())
    for path, data in sorted(files.items()):
        digest.update(hashlib.sha256(data).digest())
    token = digest.hexdigest()
    dest = ROOT / "build" / "imports" / lib["id"] / token
    if args.verify:
        require(args.verify == token, "Source or worktree changed. Prepare and inspect again.")
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "proposal.patch").write_bytes(patch)
    for path, data in files.items():
        file = dest / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(data)
    print("Proposal:", dest, flush=True)
    if not args.verify:
        print("Inspect the source and patch before compiling. No repository edits.")
        return

    reused = reusable_modules(r, files, ROOT, None if changes else ROOT / "vendor" / lib["id"])
    if reused:
        subprocess.run(["lake", "build", *["+" + m + ":olean" for m in reused]], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as d:
        for path, data in files.items():
            if path in {module_path(m) for m in reused}:
                continue
            file = Path(d) / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(data)
        output = verify({**r, "modules": [m for m in r["modules"] if m not in reused]}, Path(d))
    print(output)
    (dest / "axioms.txt").write_text(output)
    if not changes:
        print("Already indexed. No changes.")
    elif args.apply:
        with tempfile.TemporaryDirectory() as d:
            require(
                patch == make_patch(proposal(r, lib, files), Path(d)),
                "Concurrent edits detected. Re-stage the proposal.",
            )
        subprocess.run(["git", "apply", "-p1", "-"], cwd=ROOT, input=patch, check=True)
        print(
            "Applied locally. If an integration check fails, the changes remain uncommitted for inspection.",
            flush=True,
        )
        for cmd in (
            ["lake", "build", lib["id"], "CoelestisImports"],
            [sys.executable, "scripts/check_proposition_history.py", "--base", "HEAD"],
            ["bash", "scripts/check.sh"],
        ):
            subprocess.run(cmd, cwd=ROOT, check=True)
    else:
        print("Verified only. No repository edits.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, StopIteration, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"Import stopped: {error}")
