"""Join a public Lean sweep and source search to Atlas, without auto-admission."""
import csv
import json
import re
import tomllib
from collections import Counter, defaultdict
from pathlib import Path

from sweep import ROOT, OUT

# Require specific physical terms. A graph, lattice, group, PDE or Hilbert space
# on its own is not evidence for a physical-science entry.
TERMS = {
    "chemistry": r"catalysis|chemical physics|chemical kinetics|kinetic resolution|biomolecul\w*|molar|molecule|reaction rates?|chemis\w*|chemical\w*|molecul\w*|hartree\s*fock|roothaan|kohn\s*sham|hohenberg|density functional|quantum chem\w*|coupled cluster|born oppenheimer|reaction (network|kinetic)\w*|stoichiometr\w*|cataly(?:sis|sts?)|electrochem\w*|thermochem\w*|spectroscop\w*|crnt|formalchem\w*|lean dft|dft lean|biochem\w*|enzyme\w*|lennard\s*jones",
    "materials": r"material science|superalloy\w*|solid mechanic\w*|dislocation\w*|graphene|point defect\w*|piezoelectric\w*|metallic|mechanics of materials|condensedmatter|lean solid|condensed matter|solid state|crystall\w*|quasicrystal\w*|crystal\w*|fracture|elasticity|plasticity|elastic tensor|phonon\w*|brillouin|bravais|superconduct\w*|ferro\w*|magneti\w*|semiconduct\w*|graphene|dislocation\w*|grain boundar\w*|materials science|phase field|phase diagram|band (structure|theory|gap)|flat\s*band\w*|bloch\w*|hubbard\w*|spin glass\w*|metallurg\w*|solid mechanics|topological insulator\w*|spintronics|piezo\w*|lattice dynamics|nanomaterial\w*|polymer\w*",
    "statistical": r"statistical (physics|mechanics)|thermaliz\w*|thermodynam\w*|boltzmann\w*|ising\w*|gibbs (state|measure|ensemble|energy)\w*|bose einstein|fermi dirac|potts|spin (model|system|lattice|chain)\w*|phase transition\w*|kinetic theory|brownian particle\w*|nonequilibrium|non equilibrium|heat (conduction|engine|capacity)|partition function\w*|renormalization group|langevin dynamics|landauer\w*",
    "quantum computing": r"quantum (algorithm|gate|circuit|computation|computing|computer|information|channel|code|processor|programming|simulation|network|error correction|teleportation)\w*|quantum (comput\w*|algorithms?|circuits?|error correction|codes?|gates?|information|channels?|program\w*|query|cryptograph\w*|complexity|teleportation|fourier|walks?|software|compil\w*|networks?|simulation|verification|memory|processor\w*|hardware|communication)|qubits?|qudits?|qec\w*|qkd|qasm|qaoa|vqe|qiskit|grover(?: s)? algorithm|shor(?: s)? algorithm|stabilizer codes?|surface codes?|toric codes?|zx calculus|quantumalg|quantumlib|quantumlean|leanqec|qile\w*|量子计算|量子計算|量子信息|量子纠错",
    "quantum": r"quantum|quantummechanics|quantumphysics|schr[oö]dinger\w*|schroedinger\w*|heisenberg\w*|dirac equation\w*|bell (inequalit\w*|theorem)|bell chsh|chsh|photons?|qubits?|spinor\w*|entanglement|pauli exclusion|wave\s*function\w*|many body|atomic physics|hydrogen atom|harmonic oscillator\w*|decoherence|open quantum systems|planck\w*|qft|qed|qcd|fermion\w*|boson\w*|physlib|leanquantum\w*",
    "fields": r"general relativity|special relativity|relativistic|relativity|black holes?|gravity|gravitational|cosmolog\w*|astrophys\w*|lorentz\w*|spacetime|space time|einstein (field|equation)\w*|yang mills|lattice gauge|gauge (field|theory)\w*|particle physics|higgs\w*|neutrino\w*|nuclear physics|nucleosynthesis|nuclear magnetic|stellar\w*|supernova\w*|schwarzschild\w*|klein gordon|scalar field theory|electroweak|standard model of particle\w*",
    "mechanics and waves": r"classical mechanics|hamiltonian mechanics|lagrangian mechanics|newtonian|celestial mechanics|kepler\w*|n body|three body|fluid\w*|navier stokes|plasma\w*|vlasov\w*|magnetohydrodynam\w*|electromagnet\w*|electrodynam\w*|electrostat\w*|coulomb\w*|electroly\w*|faraday\w*|optics|optical|diffraction|acoustic\w*|continuum mechanics|noether theorem|rigid body|maxwell\w*|mechanical systems|pendulum|viscosity|vorticity|turbulence|aerodynam\w*|hydrodynam\w*|wave propagation",
    "general": r"physics|physlean|leanphysics|physproof|physical sciences?|theoretical physics|physical law\w*|physical model\w*",
}
PATTERNS = {k:re.compile(r"\b(?:"+v+r")\b") for k,v in TERMS.items()}
OTHER = re.compile(r"物理|化学|量子|材料科学|凝聚态|熱力学|天体力学|相対論|相对论|电磁|流体力学|力学系|물리학|физик|квантов|physique|química|física")
NOISE = re.compile(r"discrete fourier transform|exact dft bound|crystalline cohomology|bloch constant|bloch zygmund|spherical codes?|blockchain|affine crystalline|fork of|post quantum|quantum resistant|quantum safe|quantum latin|physics engine|profunctor|game engine|prime counting|navier stokes millennium|millennium prize|proof of the riemann|theory of everything|unified theory|grand unification of|yang mills mass gap|p vs np|game theory|quantum sudoku")
SELF = "sherrylixuecheng/atlas-coelestis"


def screen(name, desc):
    text = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", name.split("/")[-1]+" "+(desc or ""))
    text = re.sub(r"[^\w]+|_", " ", text.lower())
    hits = {k:m.group() for k,pat in PATTERNS.items() if (m:=pat.search(text))}
    if m := OTHER.search(text):
        hits[{"化学":"chemistry","材料科学":"materials","凝聚态":"materials","química":"chemistry"}.get(m.group(),"general")] = m.group()
    return hits, bool(NOISE.search(text))


def local():
    def key(url):
        m = re.match(r"https?://github.com/([\w.-]+/[\w.-]+)",url)
        return m[1].lower().removesuffix(".git") if m else ""
    def read(name):
        with (ROOT/"census/survey"/name).open() as f:
            return list(csv.DictReader(f))
    known = {key(e["url"]):"census" for e in json.loads((ROOT/"census/sources.json").read_text())["sources"]}
    mapped = Counter()
    for f in (ROOT/"catalog").glob("*.toml"):
        for t in tomllib.loads(f.read_text()).get("theory",[]):
            mapped.update({s.partition(":")[0] for s in t.get("from",[])})
    for lib in tomllib.loads((ROOT/"census/libraries.toml").read_text())["library"]:
        known[key(lib["repo"])] = "mapped" if mapped[lib["id"]] else lib["plan"]
    for r in read("inventory.csv"):
        if name := r["canonical repository"].lower():
            known.setdefault(name, known.get(r["local URL key"], "census"))
    for row in read("triage.csv"):
        known.setdefault(row["repository"].lower(),"prior-"+row["decision"])
    for doc in (ROOT/"census/raw").glob("*.json"):
        for name in re.findall(r"(?<![\w./-])([\w.-]+/[\w.-]+)",doc.read_text().lower()):
            if name not in known or known[name].startswith("prior-"):
                known[name] = "mentioned only"
    return known


def original_public(meta):
    """Fail closed even for source-only discoveries and historical fork-inclusive caches."""
    return (meta.get("isFork") is False and meta.get("isPrivate") is False
            and not meta.get("parent"))


def candidates(rows, files):
    known = local()
    for name in sorted(rows.keys() | files.keys()):
        r = rows.get(name,{})
        if name == SELF or r.get("isPrivate") or r.get("isFork"):
            continue
        desc = r.get("description") or ""
        hits, noisy = screen(name if not r else r["nameWithOwner"],desc)
        paths = files.get(name,{})
        if not hits and not paths:
            continue
        state = known.get(name, "unlisted")
        if r.get("isFork") or r.get("isArchived"):
            bucket = "fork/archive"
        elif noisy or not hits:
            bucket = "needs context"
        elif paths:
            bucket = "topic and source"
        else:
            bucket = "metadata only"
        yield [r.get("nameWithOwner",name),state,bucket,", ".join(hits),", ".join(hits.values()),
               ", ".join(sorted(paths)),next(iter(paths.values()),""),desc[:240]]


def domains(areas):
    labels = []
    if "chemistry" in areas:
        labels.append("化学")
    if set(areas) - {"chemistry", "materials"}:
        labels.append("物理")
    if "materials" in areas:
        labels.append("材料科学")
    return labels


def report():
    def index(path):
        return {r["nameWithOwner"].lower():r for r in json.loads(path.read_text())}
    indexed = index(OUT/"lean.json")
    extra = index(OUT/"supplement/readmes.json")
    rows = {**extra, **indexed}
    paths = defaultdict(dict)
    stats = {}
    for p in sorted((OUT/"code").glob("*.json")):
        data = json.loads(p.read_text())
        term = data["term"]
        stat = stats.setdefault(term,[0,0,0])
        stat[0] = max(stat[0], data["reported"])
        stat[1] += 1
        stat[2] += len(data["items"])
        for name, url in data["items"]:
            if "/.lake/" not in url and "/vendor/" not in url:
                paths[name.lower()].setdefault(term,url)
    results = []
    context = []
    for row in candidates(rows,paths):
        name = row[0].lower()
        path = OUT/"metadata"/(name.replace("/","+")+".json")
        meta = json.loads(path.read_text()) if path.exists() else {}
        if not original_public(meta):
            continue
        langs = {e["node"]["name"]:e["size"] for e in (meta.get("languages") or {}).get("edges",[])}
        root = [x["name"] for x in (meta.get("root") or {}).get("entries",[]) if x["type"]=="tree"
                or x["name"].endswith(".lean")]
        # A mixed-language README is not enough. Require a Lean index hit, language
        # bytes, a root Lean file or an indexed public Lean source URL.
        if name not in indexed and not (langs.get("Lean") or row[6] or any(x.endswith(".lean") for x in root)):
            continue
        hints, _ = screen("root/root", " ".join(root[:100]))
        areas = sorted(set(filter(None,row[3].split(", "))) | hints.keys())
        release = (meta.get("latestRelease") or {}).get("url","")
        parent = (meta.get("parent") or {}).get("nameWithOwner","")
        if parent or meta.get("isArchived") or meta.get("isFork"):
            row[2] = "fork/archive"
        if name not in rows and meta:
            row[0] = meta["nameWithOwner"]
        if row[2]=="metadata only" and (hints or row[5]):
            row[2]="topic and module"
        tree = OUT/"trees"/(name.replace("/","+")+".json")
        status, count, sample = "unchecked" if release else "", "", ""
        info = json.loads(tree.read_text()) if tree.exists() and release else None
        if info and info.get("release") == release:
            files = [f for f in info["files"] if f.split("/")[-1]!="lakefile.lean"
                     and not set(f.split("/")) & {".lake","vendor","node_modules","third_party"}]
            status = "partial" if info["truncated"] else "checked"
            count = len(files)
            for file in sorted(files,key=len):
                if screen("file/file", file)[0]:
                    sample = file
                    break
            if not sample and files:
                sample = min(files,key=len)
            if status=="checked" and not files:
                row[2]="release lacks Lean"
        groups = domains(areas)
        combined = [row[0],row[1],row[2],"/".join(groups),", ".join(areas),row[4],
                    row[5],row[6],release,parent,(meta.get("licenseInfo") or {}).get("spdxId",""),
                    langs.get("Lean",""),((meta.get("defaultBranchRef") or {}).get("target") or {}).get("oid",""),
                    "https://github.com/"+row[0],row[7],status,count,sample]
        if not groups or row[2] in ("needs context","fork/archive","release lacks Lean"):
            context.append(combined)
        else:
            results.append(combined)

    head = ["repository","atlas","evidence","domains","areas","terms","source queries",
            "sample indexed file","latest release","fork parent","GitHub license","Lean bytes",
            "default commit","GitHub URL","GitHub description","release tree","release Lean files","sample release path"]
    def write(name,header,items):
        with (OUT/name).open("w", newline="") as f:
            w = csv.writer(f,lineterminator="\n")
            w.writerow(header)
            for item in items:
                w.writerow(["'"+v if isinstance(v,str) and v.startswith(("=","+","-","@")) else v for v in item])
    write("screen.csv",head,results)
    write("context.csv",head,context)
    for key,label in [("chemistry","化学"), ("physics","物理"), ("materials","材料科学")]:
        write(key+".csv",head,[r for r in results if label in r[3].split("/")])
    write("quantum-computing.csv",head,[r for r in results if "quantum computing" in r[4]])

    write("source-coverage.csv",["term","largest result count","pages","public hits"],[[k,*v] for k,v in stats.items()])
    focus = [r for r in results if r[1] in {"unlisted","prior-exclude"} and r[2] in {"topic and source","topic and module"}]
    write("shortlist.csv",head,focus)
    write("releases.csv",head,[r for r in results if r[16] and r[8]])
    write("revisit.csv",head,[r for r in results if "quantum computing" in r[4] and r[1] in {"prior-exclude","mentioned only","unlisted"}])
    coverage = json.loads((OUT/"lean-coverage.json").read_text())
    print("Indexed",len(indexed),"discrepant shards",sum(x["reported"]!=x["retrieved"] for x in coverage))
    print("Supplement",len(extra),"context",len(context))
    print("Source terms",len(stats),"capped",sum(v[0]>1000 for v in stats.values()),"repos",len(paths))
    print("Screen",len(results),Counter(r[1] for r in results))
    print("Unlisted",Counter(r[2] for r in results if r[1]=="unlisted"))


if __name__ == "__main__":
    report()
