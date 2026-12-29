"""Validate catalog/*.toml and print per-direction coverage.

    python3 scripts/check_catalog.py [--formalchem PATH/TO/formalization.yaml]

`from` entries are `FormalChem:<registry id>` or `<library>:<Module.Path>` (a module or a directory) for a
library whose plan in census/libraries.toml is vendored, require or porting, optionally followed by
`#<theorem>` (a `theorem` or `lemma` declared in that file) when the file holds several catalogue results; paths are checked under vendor/<id>/ or
.lake/packages/<package>/ (the package name lake-manifest.json gives for that id).
FormalChem ids are checked against vendor/FormalChem/formalization.yaml (or --formalchem): each must exist and the registry entries no catalogue imports are
listed.  Exits non-zero on any error.

Active propositions record `id`, `name` and `lean`, with optional `name_zh`, `role`, `kind`, `source`, `file`, `reviewed` and
`depends`. `file` specifies an exact file within a directory-backed source, relative to its library
root. Each review and prerequisite list applies only to its own proposition. A retired proposition
keeps its id with `retired = true` and a `note`. Use a theory-level `crosslist` of active
proposition IDs to index another theory’s declarations without re-registering them.
"""
import argparse
import hashlib
import json
import re
import sys
import tomllib
from collections import Counter
from datetime import date
from functools import lru_cache
from pathlib import Path, PurePosixPath

import graph
from reference_roles import check_references

ROOT = Path(__file__).resolve().parent.parent
STATUS = {"todo", "port-pending", "proof-written", "proved-partial", "stated", "proved", "disputed", "imported", "imported-improved", "imported-partial", "imported-statement", "imported-statement-extended"}
SETTING = {"finite-dim", "discrete", "continuum", "assumption-based"}
# How closely the Lean statement matches the named theory; independent of `status` (see AGENTS.md).
FIDELITY = {"faithful", "labelled-version", "narrowed-unlabelled", "key-step-assumed",
            "conclusion-in-definition", "vacuous", "mismatch", "uncertain"}
REQUIRED = {"id", "name", "who", "year", "setting", "status"}
OPTIONAL = {"port_sources", "draft_modules", "coverage", "extensions", "crosslist", "propositions", "contribution", "from", "depends", "generalizes", "approximates", "equivalent", "note", "ref", "ref_roles", "module", "lean", "reviewed", "by", "fidelity"}
PROPOSITION_REQUIRED = {"id", "name", "lean"}
PROPOSITION_OPTIONAL = {"kind", "source", "file", "reviewed", "depends", "role", "name_zh"}
# A `proved` entry names its module (`QuantumFoundations.Variational`) and theorems (`lean`). The statement
# is CoelestisStatements/<module>.lean, the proof Coelestis/<module>.lean, with the same theorem names;
# `lake comparator` (scripts/comparator.py) checks that the proofs prove exactly the statements.


def load_bib(folder=ROOT / "catalog" / "refs"):
    """key -> fields from catalog/refs/*.bib. One `field = {value},` per line, as the files are written."""
    bib, errors = {}, []
    for f in sorted(folder.glob("*.bib")):
        for chunk in re.split(r"^@", f.read_text(), flags=re.M)[1:]:
            head, _, body = chunk.partition("\n")
            key = head.partition("{")[2].rstrip(",").strip()
            fields = {k.lower(): v.strip() for k, v in
                      re.findall(r"^\s*(\w+)\s*=\s*[{\"](.*)[}\"],?\s*$", body, re.M)}
            # `openalex = {W...}` is for pre-DOI works (old journals and books) that OpenAlex indexes.
            if not any(fields.get(k) for k in ("doi", "eprint", "isbn", "openalex")):
                errors.append(f"{f.name}:{key}: needs a doi, eprint (arXiv), isbn or openalex id")
            if fields.get("openalex") and not re.fullmatch(r"W\d+", fields["openalex"]):
                errors.append(f"{f.name}:{key}: openalex must be a work id like W2288095892")
            if key in bib and bib[key] != fields:
                errors.append(f"{f.name}:{key}: defined twice with different fields")
            bib[key] = fields
    return bib, errors


# A library can be named in `from` once its code is here: vendored, required, or being ported.
IMPORTED = {"vendored", "require", "porting"}
# Vendored libraries that are not default build targets (lakefile.toml): `lake build` compiles a module of
# theirs only if something imports it, so every module the catalogue names must be imported here.
BUILT_ON_IMPORT = {"physlib", "LiebThirring"}


def import_roots(root):
    """Lake builds each CoelestisImports.* file in its own environment."""
    return [root / "CoelestisImports.lean", *sorted((root / "CoelestisImports").rglob("*.lean"))]


def lake_packages():
    """Lowercased library id -> Lake package name from lake-manifest.json (Lake writes `.lake/packages/mathlib`
    for the library we call `Mathlib`; Linux file systems are case-sensitive)."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    return {p["name"].lower(): p for p in manifest["packages"]}


def upstream_line(library, path, line):
    """Map a retained declaration through a recorded unified source patch."""
    folder = ROOT / "vendor" / library
    paths = {path, upstream_path(library, path)}
    paths |= {"b/" + p for p in paths}
    matches = []
    for patch_file in sorted(folder.glob("*.patch")):
        for section in re.split(r"(?m)(?=^--- )", patch_file.read_text()):
            header = section.splitlines()[:2]
            if len(header) == 2 and header[1].startswith("+++ ") and header[1][4:] in paths:
                matches.append(section)
    if not matches:
        return line  # This file was retained unchanged.
    if len(matches) != 1:
        raise ValueError(f"Ambiguous source patches for {library}/{path}")
    section = matches[0]
    local = (folder / path).read_text().splitlines()
    hunks = []
    rows = section.splitlines()
    i = 2
    while i < len(rows):
        match = re.match(r"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", rows[i])
        if not match:
            i += 1
            continue
        old, old_count, new, new_count = (int(match[1]), int(match[2] or 1),
                                          int(match[3]), int(match[4] or 1))
        start_old, start_new, mapping = old, new, {}
        i += 1
        while old < start_old + old_count or new < start_new + new_count:
            if i >= len(rows) or not rows[i] or rows[i][0] not in " +-":
                raise ValueError(f"Invalid source patch for {library}/{path}")
            mark, content = rows[i][0], rows[i][1:]
            if mark != "-":
                if new > len(local) or local[new - 1] != content:
                    raise ValueError(f"Stale source patch for {library}/{path}:{new}")
                mapping[new] = old if mark == " " else None
                new += 1
            if mark != "+":
                old += 1
            i += 1
        hunks.append((start_new, new, old - new, mapping))
    offset = 0
    for start, end, offset_after, mapping in hunks:
        if line < start:
            return line + offset
        if line < end:
            original = mapping.get(line)
            if original is None:
                raise ValueError(f"No upstream line for added text in {library}/{path}:{line}")
            return original
        offset = offset_after
    return line + offset


def upstream_path(library, path):
    if library == "KrennGu" and path.endswith(".lean"):
        return "formal/all-orders/" + ("Solution.lean" if path == "KrennGu/Solution.lean" else path)
    if library == "NullConeCornerClock" and (path.endswith(".lean") or path == "lean-toolchain"):
        return "formal/QGFormal/" + path
    if library == "GravityWilsonHolonomy" and (path.endswith(".lean") or path == "lean-toolchain"):
        return "docs/mass-gap/formal/" + path
    if library == "DynamicTheoryFEP" and path.endswith(".lean"):
        return "code/lean/" + path
    if library == "DynamicTheoryGRSM" and path.endswith(".lean"):
        return "Layer2/Lean/" + path
    if library == "CallensBGK":
        return "03_Lean4_Topological_Censorship/src/" + path
    if library == "LSIWindowedDoob":
        return "lean/" + path
    if library == "SuperchannelOrderTwo":
        return "artifact/lean/" + path
    if library == "GarryNS3D":
        return "formal_proofs_mathlib/" + path
    if library == "LgtGaugeIncidence":
        return "lean/" + path
    if library == "KrylovJacobiChain":
        return "formalization/" + path
    if library == "FSDDiscrimination":
        return "papers/discrimination-rank/formal/modules/" + path
    if library == "YangMillsTorusPeriodicity":
        return "Phase3/" + path
    if library == "SpinAlignment":
        return "lean/" + path
    if library == "FepStationaryCurrent":
        return "lean/" + path
    if library == "PaulTrap3D":
        return "lean/" + path
    if library == "PerronSliceVacuum":
        return "lean/" + path
    if library == "SupportLeakageSSH":
        return "lean/" + path
    if library in {"ChiralWeylWitness", "ConstLinkSU2", "FiveQubitPauliWitness",
                   "NonAbelianEnvelope4D", "AllDNonAbelianEnvelope"}:
        return "lean/" + path
    if library == "LoomSciPhys":
        return "lean/" + path
    if library == "BlockDiffusionCore":
        return "src/lean/" + path
    if library == "StabRankH3":
        return "lean_proofs/" + path
    if library == "CDFTPlanarNull":
        return "theory/cDFT_Lean/" + path
    if library == "DaviesTwoLevelBalance":
        return "lean/" + path
    if library in {"Z2OpenGaugeIncidence", "Z2RectGaugeIncidence"}:
        return "lean/" + path
    if library == "PairMotion":
        return "bloch_math/lean/" + path
    if library in ("IsingFourthCumulant", "BalabanDimockFiniteLattice", "NestedFlow",
                   "GravBootstrap", "DobrushinIsingState", "IsingSliceOSGap",
                   "IsingStripOSGap", "LatticeGaugeBlockCoercivity",
                   "CovariantQECGeometry", "QuantumWassersteinQEC", "PassiveQuantumFilter"):
        return "lean/" + path
    if library == "CGLMPBounds":
        return "oqp27-cglmp-inequalities/lean/" + path
    if library == "SU2ThreeCube":
        return "lean/m4-3cube-lean/" + path
    if library == "SUNThreeCube":
        return "lean/m4-sun-3cube/" + path
    if library == "YbeCircuitAtlas":
        return "lean/" + path
    if library == "QuantumLatinDesign":
        return "lean/" + path
    if library == "QuantumLatinSpectrum":
        return "lean/" + path
    if library == "mag_hk":
        return "lean_gpt/" + path
    if library == "SingleRowIsingPermanent" and path == "Frontier/Ising.lean":
        return "lean/" + path
    if library == "BinaryResetEntropy" and path == "FullReset.lean":
        return "verification/lean/" + path
    if library == "FiniteShellReset" and path == "Reset.lean":
        return "verification/parts/law/lean/" + path
    if library == "ModemSchwarzschild" and path == "SchwarzschildLapse.lean":
        return "src/lean/Physics/Gravity/TwoRulesGiveSchwarzschild.lean"
    if library == "TrineDiscriminationBound":
        return "quantum-trine-discrimination-bound/lean/" + path
    if library == "CodeTablesPropagation":
        return "lean/QecCert/" + path
    if library == "PlumbPhotonFlux":
        return "examples/cosmology/formal/etherington/" + path
    if library == "MubDimensionBound":
        return {'MubBound.lean': 'solves/quantum-mub-ame-obstructions/QuantumMubAmePhase2.lean'}.get(path, path)
    if library == "CyclicFueterStress":
        return {'EYMStress.lean': 'CFT/AlphaII_EYM.lean'}.get(path, path)
    if library == "QleisliQft":
        prefix = "lean-kernel/" if path.startswith("QleisliKernel/") else "lean/"
        return prefix + path
    if library == "UniversalPhysicsTensor" and path == "UniversalPhysicsTensor/BrillouinShift.lean":
        return "lean/BrillouinShift.lean"
    if library == "ExactPhysicsThermo" and path == "ExactPhysicsThermo.lean":
        return "07-additional-lean4-modules/physics-and-monographs/vol1_g5_unified_thermo_bridge.lean"
    if library == "A4BFB":
        if path in ("SpecBridge.lean", "ManuscriptSpec.lean"):
            return "formal/checks/" + path
        return "formal/" + path
    if library == "StatisticalKineticResolution":
        return "lean/" + path.removeprefix("StatisticalKineticResolution/")
    if library == "LongRange1D" and path.startswith(("Thm1/", "Thm2/", "Thm3/")):
        return "Proofs/" + path
    if library == "RotorBondCovariance":
        return "proof/lean/" + path
    prefixes = {"CertifiedGaps": "code/lean/",
                "KineticBalanceDirac": "formalization/",
                "WindingRidgeLaw": "formal-framework/lean/",
                "GeometryAdhesiveContact": "verification/lean/",
                "CertBoundsSingleton": "lean/",
                "FivePointHeatStencil": "lean/",
                "QIRMat2": "proofs/",
                "IncommensurateCut": "lean/",
                "QuadBBH": "lean/",
                "PauliDoilyBridge": "lean/",
        "MatrixSplitDSP": "lean/",
        "YangMillsPlaquetteCovariance": "lean/",
        "YangMillsLatticeCoulomb": "yang-mills-lattice/lean/",
        "IsingDfinite": "lean/",
        "QEDTransferAnnulus": "lean/",
        "UniversalDistillation": "lean/",
        "ComplexnessNetworks": "lean/",
        "YeeAxialBenchmark": "lean/",
                "GoldstoneMatching": "certificates/lean/",
                "FiniteHamiltonianTimeScaling": "W2aR/",
                "LeanBioPassiveRC": "lean/",
                "SelfCorrectingQuantumMemory": "lean/",
                "PPTThreeQubit": "lean/",
                "ElasticBB84": "lean/",
                "TokenThermoSchottky": "lean/",
                "QuarticQueryModel": "lean/",
                "TzapLean": "lean/",
                "SzlVerifiedFrontier": "lean-mathlib/",
                "PositiveGeometryEmergentSpaceTime": "PositiveGeometryEmergentSpaceTime/lean/",
                "HeavyFermionKondoFlow": "shared/formal/analytic/",
                "CertifiedDFTRDMCertificate": "CertifiedDFT/",
                "D4TrialityCert": "lean/",
                "AncillaCollapseRicci": "lean/",
                "NonTracialAncillaCollapse": "lean/",
                "SchurClifford": "lean/",
                "DampedPendulumExactSeries": "lean-proof/Mechanics/",
                "NSKeyEstimate": "lean/",
                "SpinWignerPurityBounds": "lean/",
                "MK1": "lean/",
                "ContactLensOptics": "lean/",
                "SSHFiniteWitness": "formal/lean/",
                "TearFilmOptics": "lean/",
                "HosomuraFluxTags": "lean/ym-flux-network-blocking/",
                "SpinWigner": "lean/",
                "EnzymeOccupancy": "lean/", "BranchingConvergence": "lean/",
                "FormalChemLab": "lean/", "NonlocalMagic": "lean/", "QPRigidity": "lean/",
                "HubbardMoments": "lean/",
                "AtomsLean": "lean/",
                "FrameBus": "lean/",
                "ThreeQubitMubEntropy": "Proof/",
                "DoubleSlitPhase": "lean_project/",
                "QuantumStorage": "lean/",
                "ThermalizingUnitaries": "lean/",
                "CliffordRadon": "lean/",
                "WeylMagic": "lean/",
                "GaugeGapLean": "formal/lean/",
                "TorusLatticePhysics": "lean4/",
                "PhysicsPRAudit": "lean/",
                "ZeroOneCRNT": "formal/",
                "openmaterials-ai": "lean/bridge/",
                "EnglundPhysics": "papers/arxiv/2206.03670/lean/"}
    return prefixes.get(library, "") + path


def imported_libraries():
    """library id -> source folders to look for modules in (vendor/<id>, .lake/packages/<package>)."""
    libs = libraries()
    packages = lake_packages()
    return {l["id"]: [ROOT / "vendor" / l["id"],
                      ROOT / ".lake" / "packages" / packages.get(l["id"].lower(), {"name": l["id"]})["name"]]
            for l in libs if l["plan"] in IMPORTED}


def modules_under(folders, entry):
    """The module `entry`, or every module in the directory `entry`."""
    rel = entry.replace(".", "/")
    for d in folders:
        if (d / rel).with_suffix(".lean").is_file():
            return [entry]
        if (d / rel).is_dir():
            return sorted(".".join(f.relative_to(d).with_suffix("").parts) for f in (d / rel).rglob("*.lean"))
    return []


def module_exists(folders, module):
    rel = module.replace(".", "/")
    return any((d / rel).with_suffix(".lean").is_file() or (d / rel).is_dir() for d in folders)


# Attributes and modifiers that may precede a Lean declaration keyword.
DECL_PREFIX = r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|nonrec|unsafe|partial|noncomputable)\s+)*"


def declaration_line(file, decl):
    """Line (from 1) where `file` declares the theorem or lemma `decl`, or None."""
    pattern = re.compile(DECL_PREFIX + rf"(?:theorem|lemma)\s+{re.escape(decl)}(?:\s|$)")
    return next((i for i, row in enumerate(file.read_text().splitlines(), 1) if pattern.match(row)), None)


class Registry(dict):
    """FormalChem registry id -> path, plus `folder`, the directory the paths are relative to."""


# FormalChem also registers project metadata files.  They are part of the
# upstream library record, but they are not scientific catalogue entries and
# should not be forced into a theory direction merely to silence this check.
FORMALCHEM_NON_THEORY = {"CORE-META-01"}


def formalchem_registry(path=ROOT / "vendor" / "FormalChem" / "formalization.yaml"):
    """FormalChem registry id -> path (a .lean file or a directory), in registry order."""
    return dict(re.findall(r"^  - id: (\S+)\n(?:    .*\n)*?    path: (\S+)", path.read_text(), re.M))


def load(root=ROOT):
    files = sorted((root / "catalog").glob("[0-9][0-9]_*.toml"))
    return [(f, tomllib.loads(f.read_text(encoding="utf-8"))) for f in files]


def libraries(root=ROOT):
    """The [[library]] records of census/libraries.toml."""
    return tomllib.loads((root / "census" / "libraries.toml").read_text(encoding="utf-8"))["library"]


def retired_ids(path=ROOT / "catalog" / "retired" / "theories.toml"):
    """Theory id -> id it was merged into, for entries removed from the catalogue."""
    if not path.exists():
        return {}
    return {t["id"]: t["merged_into"] for t in tomllib.loads(path.read_text())["theory"]}


def check_port(t, sources):
    """Keep unverified vendor anchors separate from admitted sources."""
    if t.get("status") != "port-pending":
        return "port_sources requires port-pending" if "port_sources" in t else None
    if t.keys() & {"from", "propositions", "module", "lean", "reviewed", "draft_modules"}:
        return "pending ports cannot carry admission or local draft fields"
    refs = t.get("port_sources")
    if not isinstance(refs, list) or not refs or not all(isinstance(r, str) for r in refs):
        return "port-pending requires a non-empty port_sources list"
    if len(set(refs)) != len(refs):
        return "duplicate port source"
    for ref in refs:
        lib, _, anchor = ref.partition(":")
        module, _, decl = anchor.partition("#")
        if lib not in sources or not re.fullmatch(r"\w+(?:\.\w+)*", module) or not decl:
            return f"invalid port source {ref!r}, expected library:Module#theorem"
        folder = ROOT / "vendor" / lib
        file = folder / (module.replace(".", "/") + ".lean")
        if not file.is_file() or not file.resolve().is_relative_to(folder.resolve()) or not declaration_line(file, decl):
            return f"missing vendored declaration for {ref!r}"
    return None


def draft_sources(t):
    """Resolve only explicit draft records. Never infer admission from a build artifact."""
    if t.get("status") not in ("proof-written", "proved-partial", "imported-partial") and not (
            t.get("status") == "imported-improved" and t.get("coverage") == "partial"):
        raise ValueError("draft_modules requires a draft or partial status")
    modules = t.get("draft_modules", [])
    if not isinstance(modules, list) or not modules or not all(
            isinstance(m, str) and re.fullmatch(r"[A-Za-z_]\w*\.[A-Za-z_]\w*", m) for m in modules):
        raise ValueError("draft_modules must list local Direction.Module names")
    if len(modules) != len(set(modules)):
        raise ValueError("duplicate draft module")
    paths = []
    for module in modules:
        for tree in ("CoelestisStatements", "CoelestisTest", "Coelestis"):
            base = ROOT / tree
            path = base / (module.replace(".", "/") + ".lean")
            if not path.is_file() or not path.resolve().is_relative_to(base.resolve()):
                raise ValueError(f"missing or invalid draft file {path.relative_to(ROOT)}")
        code = re.sub(r'/-.*?-/|--[^\n]*|"(?:\\.|[^"\\])*"', '', path.read_text(), flags=re.S)
        if not re.search(r"(?m)^\s*(?:theorem|lemma)\s+", code) or re.search(
                r"\b(?:sorry|admit|sorryAx|axiom)\b", code):
            raise ValueError(f"{module} needs a theorem or lemma without proof placeholders")
        paths.append(path)
    return paths


def check_fidelity(t):
    """Problem with the optional `fidelity` field, or None."""
    if "fidelity" in t and t["fidelity"] not in FIDELITY:
        return f"fidelity {t['fidelity']!r} not in {sorted(FIDELITY)}"
    return None


def owns_local_proof(t):
    """A proved entry, or a proved-partial entry that owns an assembly module of its proved parts."""
    return t.get("status") == "proved" or (t.get("status") == "proved-partial" and "module" in t)


@lru_cache(maxsize=4096)
def _local_index(path, modified, size):
    """Index each source once per file revision."""
    from comparator import declarations
    index = {}
    for name, line, private in declarations(path):
        if not private:
            index.setdefault(name, []).append(line)
    return index


def _declaring_file(theory, lean, tree):
    from comparator import imported_files
    folder = ROOT / tree
    module = folder / (theory["module"].replace(".", "/") + ".lean")
    if not module.is_file():
        return None, None
    try:
        files = imported_files(module, folder)
    except ValueError:
        return None, None
    matches = []
    for path in [module, *files]:
        stat = path.stat()
        index = _local_index(path, stat.st_mtime_ns, stat.st_size)
        matches.extend((path, line) for line in index.get(lean.removeprefix("_root_."), []))
    return matches[0] if len(matches) == 1 else (None, None)


def local_declaration(theory, lean, tree):
    """Resolve a unique public declaration in the module's same-tree import closure."""
    path, line = _declaring_file(theory, lean, tree)
    if path and owns_local_proof(theory):
        other = "CoelestisStatements" if tree == "Coelestis" else "Coelestis"
        twin, _ = _declaring_file(theory, lean, other)
        if twin != ROOT / other / path.relative_to(ROOT / tree):
            return None, None
    return path, line


def check_proved(where, t):
    """Both trees expose each listed theorem from matching source files."""
    errors = []
    if not t.get("module") or not t.get("lean"):
        return [f"{where}: a proved entry needs `module` and `lean`"]
    for lib in ("CoelestisStatements", "Coelestis"):
        path = ROOT / lib / (t["module"].replace(".", "/") + ".lean")
        if not path.is_file():
            errors.append(f"{where}: missing {path.relative_to(ROOT)}")
            continue
        for name in t["lean"]:
            if local_declaration(t, name, lib)[0] is None:
                errors.append(f"{where}: {path.relative_to(ROOT)} has no unique matching public theorem {name} in its import closure")
    return errors


def anchored_file(sources, registry, repo, entry):
    """The .lean file a `from` entry with `#decl` points into; None if there is none, False if unknown
    (FormalChem without its registry)."""
    if repo == "FormalChem":
        if registry is None or entry not in registry:
            return False
        file = registry.folder / registry[entry]
        return file if file.suffix == ".lean" and file.is_file() else None
    rel = entry.replace(".", "/")
    return next((f for d in sources[repo] if (f := (d / rel).with_suffix(".lean")).is_file()), None)


def proposition_source_file(sources, registry, repo, entry, file=None):
    """Resolve a module or an explicitly chosen file under a source directory."""
    if file is not None:
        if not isinstance(file, str) or any(part in ("", ".", "..") for part in file.split("/")):
            return None
        if "\\" in file or "\0" in file or PurePosixPath(file).suffix != ".lean":
            return None
    if repo == "FormalChem":
        locations = [(registry.folder, registry[entry])] if registry is not None and entry in registry else []
    else:
        if not entry or any(part in ("", ".", "..") for part in entry.replace(".", "/").split("/")):
            return None
        locations = [(folder, entry.replace(".", "/")) for folder in sources.get(repo, [])]

    for folder, relative in locations:
        path = folder / relative
        module = path if repo == "FormalChem" else path.with_suffix(".lean")
        if module.suffix == ".lean" and module.is_file():
            if (module.resolve().is_relative_to(folder.resolve()) and
                    (file is None or file == module.relative_to(folder).as_posix())):
                return module
        if path.is_dir():
            if file is None:
                return None
            member = folder / file
            if (member.is_file() and path.resolve().is_relative_to(folder.resolve())
                    and member.is_relative_to(path) and member.resolve().is_relative_to(path.resolve())):
                return member
            return None
    return None


def proposition_declaration_line(file, lean, anchor=None, *, kind="theorem"):
    """Find a theorem/lemma, or an explicitly marked, parameter-free Prop definition."""
    parts = lean.split(".")
    spellings = ["_root_." + lean, *(".".join(parts[i:]) for i in range(len(parts)))]
    if anchor:
        if anchor not in spellings:
            return None
        spellings = [anchor]
    names = "(" + "|".join(map(re.escape, spellings)) + ")"
    if kind == "statement":
        pattern = re.compile(r"^\s*def\s+" + names + r"\s*:\s*Prop\s*:=")
    elif kind == "theorem":
        pattern = re.compile(DECL_PREFIX + r"(?:theorem|lemma)\s+"
                             + names + r"(?=\s|[:({\[⦃]|$)")
    else:
        return None
    matches = {}
    for number, row in enumerate(file.read_text().splitlines(), 1):
        if match := pattern.match(row):
            matches.setdefault(match[1], []).append(number)
    lines = next((matches[name] for name in spellings if name in matches), [])
    if len(lines) <= 1:
        return lines[0] if lines else None
    # Repeated short names in distinct namespaces need a qualified match.
    from vendor_declaration_census import scan_file
    exact = [row["line"] for row in scan_file(file, "")
             if row["name"] == lean and row["line"] in lines]
    return exact[0] if len(exact) == 1 else None


def valid_proposition_review(value):
    if not isinstance(value, str):
        return False
    name, _, stamp = value.rpartition(" ")
    if not name or name.strip() != name or "\r" in name or "\n" in name:
        return False
    try:
        return date.fromisoformat(stamp).isoformat() == stamp
    except ValueError:
        return False


def check_proposition_source(theory, prop, where, sources, registry):
    lean, src = prop["lean"], prop.get("source")
    kind = prop.get("kind", "theorem")
    if kind not in ("theorem", "statement"):
        return [f"{where}: kind must be theorem or statement"]
    if kind == "statement" and ("source" not in prop or theory.get("status") not in ("imported-statement", "imported-statement-extended")):
        return [f"{where}: a Prop definition requires an imported-statement source"]
    if "source" not in prop:
        if "file" in prop:
            return [f"{where}: file requires an upstream source"]
        if lean not in theory.get("lean", []):
            return [f"{where}: {lean} is not a local declaration"]
        if not theory.get("module") or not (owns_local_proof(theory) or theory.get("status") == "stated"):
            return [f"{where}: a local proposition needs a module and a proved, proved-partial or stated theory"]
        lib = "Coelestis" if owns_local_proof(theory) else "CoelestisStatements"
        path = ROOT / lib / (theory["module"].replace(".", "/") + ".lean")
        if local_declaration(theory, lean, lib)[0] is None:
            return [f"{where}: {lean} not found in {path.relative_to(ROOT)}"]
        return []
    if not isinstance(src, str) or src not in theory.get("from", []):
        return [f"{where}: proposition source must be in from"]
    repo, _, entry = src.partition(":")
    entry, _, anchor = entry.partition("#")
    path = proposition_source_file(sources, registry, repo, entry, prop.get("file"))
    if path is None:
        return [f"{where}: no module or valid Lean file within proposition source {src}"]
    if anchor and lean != anchor.removeprefix("_root_.") and not lean.endswith("." + anchor):
        return [f"{where}: source anchor does not match {lean}"]
    if proposition_declaration_line(path, lean, anchor, kind=kind) is None:
        return [f"{where}: {lean} not found in {src} ({path.name})"]
    return []


def check_propositions(theory, where, sources, registry):
    propositions = theory["propositions"]
    if not isinstance(propositions, list) or not propositions:
        return [f"{where}: propositions must be a nonempty list"]

    errors, seen, mapped = [], set(), set()
    for prop in propositions:
        pid = prop.get("id") if isinstance(prop, dict) else None
        if not isinstance(theory.get("id"), str) or not graph.is_proposition_id(pid, theory["id"]) or pid in seen:
            errors.append(f"{where}: invalid or duplicate proposition id {pid!r}")
            continue
        seen.add(pid)
        loc = f"{where}:{pid}"
        if "retired" in prop:
            note = prop.get("note")
            if prop.keys() != {"id", "retired", "note"} or prop["retired"] is not True or not isinstance(note, str) or not note.strip():
                errors.append(f"{loc}: a retired proposition needs retired = true and a nonempty note")
            continue
        if missing := PROPOSITION_REQUIRED - prop.keys():
            errors.append(f"{loc}: missing proposition fields {sorted(missing)}")
        if extra := prop.keys() - PROPOSITION_REQUIRED - PROPOSITION_OPTIONAL:
            errors.append(f"{loc}: unknown proposition fields {sorted(extra)}")
        if "role" in prop and prop["role"] not in ("step", "support"):
            errors.append(f"{loc}: role must be step or support")
        if "name_zh" in prop and (not isinstance(prop["name_zh"], str) or not prop["name_zh"].strip()):
            errors.append(f"{loc}: name_zh must be a nonempty string")
        if "reviewed" in prop and not valid_proposition_review(prop["reviewed"]):
            errors.append(f'{loc}: reviewed must be "<name> YYYY-MM-DD"')
        name, lean = prop.get("name"), prop.get("lean")
        if not isinstance(name, str) or not name.strip() or not isinstance(lean, str) or not lean.strip():
            errors.append(f"{loc}: proposition needs a name and Lean declaration")
            continue
        if "file" in prop and not isinstance(prop["file"], str):
            errors.append(f"{loc}: file must be a library-relative Lean path")
            continue
        if lean in mapped:
            errors.append(f"{loc}: duplicate Lean mapping {lean}")
        mapped.add(lean)
        errors += check_proposition_source(theory, prop, loc, sources, registry)
    return errors


PROOF_MODELS = {"Claude Opus 5.5 medium", "GPT-6.2 Sol medium", "GPT-6 Luna"}


PORT_MODELS = PROOF_MODELS | {"GPT-6.1 Sol medium", "GPT-6.1 Sol high", "GPT-6 Luna high", "unknown"}


def port_credits():
    credits = tomllib.loads((ROOT / "catalog/ports/fixes.toml").read_text())["fixed_by"]
    for path, model in credits.items():
        rel = Path(path)
        if (rel.is_absolute() or ".." in rel.parts or rel.suffix != ".lean"
                or not (ROOT / "vendor" / rel).is_file() or model not in PORT_MODELS):
            raise ValueError(f"Invalid port credit: {path} = {model!r}")
    return credits


def vendor_pins(credits):
    """A vendored library with a file-level source manifest must match its pinned upstream commit,
    except for files that carry a recorded porting edit."""
    errors = []
    for manifest in sorted((ROOT / "vendor").glob("*/source-manifest.json")):
        data = json.loads(manifest.read_text())
        if not isinstance(data, dict) or "files" not in data:
            continue  # module-level manifests (no file hashes) are documentation only
        lib = manifest.parent
        if not re.fullmatch("[0-9a-f]{40}", data.get("commit", "")):
            errors.append(f"{manifest.relative_to(ROOT)}: commit must be a full 40-character hash")
        porting = (lib / "PORTING.md").read_text() if (lib / "PORTING.md").is_file() else ""
        present = {p.relative_to(lib).as_posix() for p in lib.rglob("*") if p.is_file()}
        for rel in sorted(present - set(data["files"]) - {"PORTING.md", "source-manifest.json"}):
            errors.append(f"vendor/{lib.name}/{rel}: not in source-manifest.json")
        for rel, entry in data["files"].items():
            path = lib / rel
            if not path.is_file():
                errors.append(f"vendor/{lib.name}/{rel}: listed in source-manifest.json but missing")
                continue
            raw = path.read_bytes()
            if "sha256" in entry:
                if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
                    errors.append(f"vendor/{lib.name}/{rel}: changed since its recorded porting edit; "
                                  "update PORTING.md and source-manifest.json together")
                if f"`{rel}`" not in porting:
                    errors.append(f"vendor/{lib.name}/{rel}: porting edit not described in PORTING.md")
                if rel.endswith(".lean") and f"{lib.name}/{rel}" not in credits:
                    errors.append(f"vendor/{lib.name}/{rel}: porting edit has no catalog/ports/fixes.toml credit")
            elif hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() != entry["upstream_blob"]:
                errors.append(f"vendor/{lib.name}/{rel}: differs from upstream {data['commit'][:8]} "
                              "without a recorded porting edit")
    return errors


def check_declaration_ownership(theories):
    """One active record per Lean constant. Other theories link to that record."""
    errors, owners, active = [], {}, {}
    local_results = set()
    for tid, theory in sorted(theories.items()):
        for prop in theory.get("propositions", []):
            if prop.get("retired"):
                continue
            pid = prop["id"]
            name = prop["lean"].removeprefix("_root_.")
            if name in owners:
                errors.append(f"{pid}: {name} already registered as {owners[name]}. "
                              "Use crosslist for another theory.")
            owners.setdefault(name, pid)
            if prop.get("kind") != "statement":
                active[pid] = tid
                if (theory.get("status") == "proved" and theory.get("contribution") in ("direct", "derived")
                        and not prop.get("source") and prop["lean"] in theory.get("lean", [])):
                    local_results.add(pid)
    for tid, theory in sorted(theories.items()):
        statement_extended = theory.get("status") == "imported-statement-extended"
        improved = theory.get("status") == "imported-improved" or statement_extended
        if improved:
            if theory.get("coverage") not in ("partial", "full"):
                errors.append(f"{tid}: improved imports need partial or full coverage")
            if not any(p.get("source") and not p.get("retired") and
                       (statement_extended or p.get("kind") != "statement")
                       for p in theory.get("propositions", [])):
                errors.append(f"{tid}: extended imports need an active upstream declaration")
            if any(k in theory for k in ("by", "module", "lean")):
                errors.append(f"{tid}: keep local proof credits on the extension owner")
        elif "coverage" in theory or "extensions" in theory:
            errors.append(f"{tid}: coverage and extensions require an extended import")
        refs = theory.get("crosslist", [])
        if not isinstance(refs, list) or not all(isinstance(pid, str) for pid in refs):
            errors.append(f"{tid}: crosslist must be a list of proposition IDs")
            continue
        if theory.get("status") == "proved-partial" and "module" not in theory and not any(
                pid in active and active[pid] != tid and theories[active[pid]]["status"] == "proved"
                for pid in refs):
            errors.append(f"{tid}: proved-partial requires a crosslisted local proof")
        if len(set(refs)) != len(refs):
            errors.append(f"{tid}: duplicate crosslist entry")
        if improved:
            ext = theory.get("extensions")
            if not isinstance(ext, list) or not ext or not all(isinstance(p, str) for p in ext):
                errors.append(f"{tid}: extensions must be a nonempty list of proposition IDs")
            elif len(ext) != len(set(ext)) or not set(ext) <= set(refs):
                errors.append(f"{tid}: extensions must be distinct members of crosslist")
            else:
                for pid in sorted(set(ext) - local_results):
                    errors.append(f"{tid}: {pid} must identify a direct or derived Atlas proof")
        for pid in refs:
            if pid not in active or active[pid] == tid:
                errors.append(f"{tid}: crosslist target {pid} must be an active theorem or lemma in another theory")
    return errors


def check(catalogs, registry=None):
    errors, ids, entries, unbuilt = [], {}, [], []
    sources = imported_libraries()
    bib, bib_errors = load_bib()
    errors += bib_errors
    for f, cat in catalogs:
        if cat.get("direction") != int(f.name[:2]):
            errors.append(f"{f.name}: direction {cat.get('direction')} does not match the file name")
        if cat.get("phase") not in (1, 2, 3, 4):
            errors.append(f"{f.name}: phase must be 1-4 (see ROADMAP.md)")
        for key in ("title", "namespace", "theory"):
            if key not in cat:
                errors.append(f"{f.name}: missing {key}")
        for t in cat.get("theory", []):
            where = f"{f.name}:{t.get('id', '?')}"
            if missing := REQUIRED - t.keys():
                errors.append(f"{where}: missing {sorted(missing)}")
            if extra := t.keys() - REQUIRED - OPTIONAL:
                errors.append(f"{where}: unknown keys {sorted(extra)}")
            if t.get("id") in ids:
                errors.append(f"{where}: duplicate id (also in {ids[t['id']]})")
            ids[t.get("id")] = f.name
            if t.get("status") not in STATUS:
                errors.append(f"{where}: status {t.get('status')!r} not in {sorted(STATUS)}")
            if owns_local_proof(t) and t.get("by") not in PROOF_MODELS:
                errors.append(f"{where}: missing or invalid proof model in by")
            if not owns_local_proof(t) and "by" in t:
                errors.append(f"{where}: by is only for local proofs")
            if "reviewed" in t and not valid_proposition_review(t["reviewed"]):
                errors.append(f'{where}: reviewed must be "<name> YYYY-MM-DD"')
            if problem := check_fidelity(t):
                errors.append(f"{where}: {problem}")
            if t.get("setting") not in SETTING:
                errors.append(f"{where}: setting {t.get('setting')!r} not in {sorted(SETTING)}")
            if str(t.get("status", "")).startswith("imported") and not t.get("from"):
                errors.append(f"{where}: an imported status needs a non-empty `from`")
            if t.get("from") and not (str(t.get("status", "")).startswith("imported") or t.get("status") == "proved"):
                errors.append(f"{where}: `from` is only for imported entries or proofs built on the source")
            if problem := check_port(t, sources):
                errors.append(f"{where}: {problem}")
            if t.get("status") == "proof-written" or "draft_modules" in t:
                try:
                    draft_sources(t)
                except ValueError as exc:
                    errors.append(f"{where}: {exc}")
            if t.get("status") == "proof-written" and ("module" in t or "lean" in t):
                errors.append(f"{where}: keep admitted declarations on their proved owner")
            if t.get("status") == "proved-partial" and ("module" in t) != ("lean" in t):
                errors.append(f"{where}: a proved-partial assembly needs both `module` and `lean`")
            if "contribution" in t:
                if t.get("status") != "proved" or t["contribution"] not in ("direct", "derived", "wrapper", "prior-project"):
                    errors.append(f"{where}: invalid local proof contribution")
                if t["contribution"] == "wrapper" and not t.get("from"):
                    errors.append(f"{where}: a wrapper needs its upstream source")
            if "propositions" in t:
                errors += check_propositions(t, where, sources, registry)
            if owns_local_proof(t):
                errors += check_proved(where, t)
            errors += check_references(t, bib, where)
            for src in t.get("from", []):
                repo, _, entry = src.partition(":")
                entry, _, decl = entry.partition("#")
                if repo not in sources or not entry:
                    errors.append(f"{where}: `from` entry {src!r} is not <library>:<Module> for a library "
                                  "imported per census/libraries.toml (FormalChem uses its registry ids)")
                elif repo != "FormalChem" and not module_exists(sources[repo], entry):
                    errors.append(f"{where}: {repo} has no module or directory {entry}")
                elif repo == "FormalChem" and registry is not None and entry not in registry:
                    errors.append(f"{where}: {entry} is not in the FormalChem registry")
                elif decl and (file := anchored_file(sources, registry, repo, entry)) is not False and (
                        file is None or declaration_line(file, decl) is None):
                    errors.append(f"{where}: `#{decl}` needs a module file of {repo}:{entry} declaring "
                                  f"`theorem {decl}` or `lemma {decl}`")
                elif repo in BUILT_ON_IMPORT:
                    unbuilt += [(where, repo, m) for m in modules_under(sources[repo], entry)]
            entries.append((cat.get("direction"), cat.get("title"), t, cat.get("phase")))
    imported = set()
    for entry in import_roots(ROOT):
        # A module docstring ends the Lean import header.
        before, _, after = (entry.read_text() if entry.is_file() else "").partition("/-!")
        if re.search(r"^import ", after, re.M):
            errors.append(f"{entry.name}: move the module docstring after all imports or use a plain comment")
        imported.update(re.findall(r"^import (\S+)", before, re.M))
    errors += [f"{where}: {repo} module {m} is not imported by CoelestisImports, so `lake build` does not compile it"
               for where, repo, m in unbuilt if m not in imported]
    if not errors:  # links between theories: see scripts/graph.py
        theories = {t["id"]: {**t, "dir": d} for d, _, t, _ in entries}
        errors += check_declaration_ownership(theories)
        errors += graph.check_links(theories)[0]
        errors += graph.check_proposition_links(theories)
    return errors, entries


EXPLAIN = ROOT / "catalog" / "explain"
# Each explanation is catalog/explain/<catalogue stem>/<ID>.md: front matter with `id` and `reviewed`
# ("<name> YYYY-MM-DD" once a person has checked it), then `## English` and `## 中文`, each with the
# three bold parts below. References, links and Lean status come from the catalogue, not from this file.
EXPLAIN_PARTS = {"## English": ("**Statement.**", "**Why it matters.**", "**Assumptions and limits.**"),
                 "## 中文": ("**内容。**", "**意义。**", "**适用条件与局限。**")}


def check_explanations(catalogs, folder=EXPLAIN):
    """Errors, number of explanations, and the ids whose explanation has a `reviewed` record."""
    home = {t["id"]: f.stem for f, cat in catalogs for t in cat["theory"]}
    errors, count, reviewed = [], 0, []
    for path in sorted(folder.glob("*/*.md")) if folder.is_dir() else []:
        where = f"explain/{path.parent.name}/{path.name}"
        count += 1
        meta = re.match(r"---\nid: (\S+)\nreviewed: \"(.*)\"\n---\n", path.read_text(encoding="utf-8"))
        if not meta:
            errors.append(f"{where}: front matter must be `id:` and `reviewed: \"...\"` between --- lines")
            continue
        tid, review = meta.groups()
        if tid != path.stem or home.get(tid) != path.parent.name:
            errors.append(f"{where}: id {tid} must match the file name and its catalogue {home.get(tid)}")
        text = path.read_text(encoding="utf-8")
        # A complete English explanation is sufficient.  Existing bilingual
        # explanations remain valid, while new entries need not duplicate
        # prose solely to satisfy the catalogue format.
        headings = ["## English"] if "## 中文" not in text else list(EXPLAIN_PARTS)
        for heading in headings:
            parts = EXPLAIN_PARTS[heading]
            section = text.partition(heading)[2].partition("\n## ")[0]
            if not section or any(part not in section for part in parts):
                errors.append(f"{where}: `{heading}` needs {', '.join(parts)}")
        if review and not re.fullmatch(r".+ \d{4}-\d{2}-\d{2}", review):
            errors.append(f"{where}: reviewed must be \"<name> YYYY-MM-DD\"")
        elif review:
            reviewed.append(tid)
    return errors, count, reviewed


def verified_count(proved, ledger):
    import comparator
    import sandbox_receipts

    if not ledger.is_file():
        return 0
    records = json.loads(ledger.read_text())["verified"]
    read = sandbox_receipts.tree_reader()
    return sum(sandbox_receipts.matches(records[t["id"]], comparator.theory_config(t), read)
               for t in proved if t["id"] in records and t.get("module") and t.get("lean"))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--formalchem", type=Path, help="FormalChem formalization.yaml (default: the vendored copy)")
    args = ap.parse_args()
    registry = None
    formalchem = args.formalchem or ROOT / "vendor/FormalChem/formalization.yaml"
    if formalchem.is_file():
        registry = Registry(formalchem_registry(formalchem))
        registry.folder = formalchem.parent
    catalogs = load()
    credits = port_credits()
    errors, entries = check(catalogs, registry)
    errors += vendor_pins(credits)
    explain_errors, explained, explain_reviewed = check_explanations(catalogs)
    errors += explain_errors
    live = {t["id"] for _, _, t, _ in entries}
    for old, new in retired_ids().items():
        if old in live:
            errors.append(f"retired/theories.toml:{old}: retired id is in use again; assign a fresh id")
        if new not in live:
            errors.append(f"retired/theories.toml:{old}: merged_into {new} is not a catalogue entry")

    totals = Counter(t["status"] for _, _, t, _ in entries)
    print("Ports pending:", totals["port-pending"], "Local drafts:", totals["proof-written"], "Partial local coverage:", totals["proved-partial"])
    print(f"{'ph':>2} {'dir':>3}  {'title':45} {'total':>5} {'proved':>6} {'imported':>8} {'draft':>5} {'partial':>7} {'ports':>5} {'todo':>4}")
    by_dir = {}
    for d, title, t, ph in entries:
        by_dir.setdefault((ph, d, title), Counter())[t["status"]] += 1
    for (ph, d, title), c in sorted(by_dir.items()):
        imported = sum(v for k, v in c.items() if k.startswith("imported"))
        print(f"{ph:>2} {d:>3}  {title:45} {sum(c.values()):>5} {c['proved']:>6} {imported:>8} {c['proof-written']:>5} {c['proved-partial']:>7} {c['port-pending']:>5} {c['todo']:>4}")
    unlinked = sum(1 for _, _, t, _ in entries if not t.get("ref"))
    print(f"\n{len(entries)} theories; {unlinked} without a bibliography link.")
    print(f"Explanations: {explained}/{len(entries)} written, {len(explain_reviewed)} reviewed.")
    reviewed_theories = sum(bool(t.get("reviewed")) for _, _, t, _ in entries)
    reviewed_local = sum(bool(t.get("reviewed")) for _, _, t, _ in entries if t.get("status") == "proved")
    reviewed_imported = sum(bool(t.get("reviewed")) for _, _, t, _ in entries if str(t.get("status", "")).startswith("imported"))
    print(f"Human statement reviews: {reviewed_theories}/{len(entries)} theories "
          f"({reviewed_local} proved, {reviewed_imported} imported).")
    proved = [t for _, _, t, _ in entries if t.get("status") == "proved"]
    count = verified_count(proved, ROOT / "catalog/verification/linux.json")
    print(f"Linux sandbox comparator receipts: {count}/{len(proved)} proved entries; "
          "this receipt is separate from local status and human review.")
    if registry is not None:
        used = {s.partition(":")[2].partition("#")[0] for _, _, t, _ in entries for s in t.get("from", []) if s.startswith("FormalChem:")}
        unmapped = [r for r in registry if r not in used and r not in FORMALCHEM_NON_THEORY]
        excluded = [r for r in registry if r in FORMALCHEM_NON_THEORY]
        print(f"FormalChem registry: {len(registry)} entries, {len(unmapped)} not imported by any catalogue:")
        for r in unmapped:
            print(f"  {r}")
        if excluded:
            print(f"FormalChem metadata excluded from theory intake: {', '.join(excluded)}")
    awaiting = [t["id"] for _, _, t, _ in entries if t["status"] in ("stated", "proved") and not t.get("reviewed")]
    if awaiting:
        print(f"Awaiting statement review ({len(awaiting)}): {', '.join(awaiting)}")
    if not errors:
        awaiting = [p["id"] for _, _, t, _ in entries for p in t.get("propositions", [])
                    if not p.get("retired") and not p.get("reviewed")]
        if awaiting:
            print(f"Awaiting proposition review ({len(awaiting)}): {', '.join(awaiting)}")
    for e in errors:
        print(f"ERROR {e}", file=sys.stderr)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
