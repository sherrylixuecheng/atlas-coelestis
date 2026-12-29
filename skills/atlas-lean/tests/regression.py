"""Offline smoke tests. Substitute fake Lake and comparator executables in a temporary checkout."""

from pathlib import Path
import tempfile, os, subprocess, sys, re

SKILL = Path(__file__).resolve().parents[1]
S = SKILL / "scripts"
for f in SKILL.rglob("*.md"):
    for link in re.findall(r"\]\(([^)]+)\)", f.read_text()):
        if not link.startswith("https://"):
            path, _, anchor = link.partition("#")
            target = f.parent / path if path else f
            assert target.exists(), (f, link)
            if anchor:
                assert f'<a id="{anchor}"></a>' in target.read_text(), (f, link)
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    for marker in ("Coelestis.lean", "lean-toolchain"):
        (root / marker).touch()
    env = dict(
        os.environ,
        ATLAS_ROOT=tmp,
        HOME=tmp,
        ATLAS_SLOT_DIR=tmp + "/slots",
        PATH=tmp + ":/usr/bin:/bin",
    )
    # Keep fake builds independent of the host's current memory pressure.
    probe = root / "slot_test.py"
    probe.write_text("""import sys, os
from pathlib import Path
sys.path.insert(0, str(Path(sys.argv[1]).parent))
from slot_admission import reserve
slot = reserve(Path(sys.argv[2]), int(sys.argv[3]), int(os.environ.get("LIMIT", "6")),
               wait=os.environ.get("ATLAS_NO_WAIT") != "1")
if slot: print(slot)
""")
    env.update(REAL_PYTHON=sys.executable, SLOT_TEST=str(probe))
    for name in ["lake", "python3.11"]:
        stub = root / name
        stub.write_text(
            """#!/bin/sh
if [ "$1" = -B ]; then
  exec "$REAL_PYTHON" -B "$SLOT_TEST" "$2" "$3" "$4"
fi
echo "$@" >> calls
if [ "$1" = scripts/check_proposition_review.py ]; then exit "${REVIEW_RC:-0}"; fi
if [ "$1" = build ]; then exit "${BUILD_RC:-0}"; fi
if [ "$CHANGE" = yes ]; then echo "-- edited" >> Coelestis/D/X.lean; fi
if [ "$CHANGE" = shared ]; then echo "-- edited" >> CoelestisShared/D/S.lean; fi
echo "$OUTPUT"
exit "${RC:-0}"
"""
        )
        stub.chmod(0o755)
    files = [
        root / t / "D" / "X.lean" for t in ["Coelestis", "CoelestisStatements", "CoelestisTest"]
    ]
    for f in files:
        f.parent.mkdir(parents=True)

    def run(rc, *args, **opts):
        r = subprocess.run(args, env={**env, **opts}, text=True, capture_output=True, timeout=30)
        assert r.returncode == rc, (r, args)
        return r

    cmd = [sys.executable, "-B", S / "verify_module.py", "D/X"]
    proof, stmt, test = files
    # An equation-style definition must not hide the theorem that follows it.
    src = ("/- /- sorry -/ -- axiom -/\nnamespace N\n"
           "def f : Nat → Nat\n  | n => n\ntheorem t : True := by trivial\nend N")
    proof.write_text(src)
    stmt.write_text(src.replace("by trivial", "sorry"))
    run(1, *cmd)
    test.write_text("import Coelestis.D.X")
    run(1, *cmd, "--static")
    test.write_text('example : "sorry" = "sorry" := rfl')
    run(0, *cmd, "--static")
    # Only assembly-type modules may omit the test file.
    for name, rc in [("XAssembly", 0), ("Y", 1)]:
        for tree, text in [("Coelestis", src), ("CoelestisStatements", src.replace("by trivial", "sorry"))]:
            (root / tree / "D" / (name + ".lean")).write_text(text)
        run(rc, sys.executable, "-B", S / "verify_module.py", "D/" + name, "--static")
    # A statement may restate a definition from an imported proof module, unchanged.
    (root / "Coelestis" / "D" / "Up.lean").write_text("namespace N\ndef g : Nat := 1\nend N")
    for body, rc in [("def g : Nat := 1", 0), ("def g : Int := 1", 1)]:
        (root / "Coelestis" / "D" / "ZAssembly.lean").write_text("import Coelestis.D.Up\n" + src)
        (root / "CoelestisStatements" / "D" / "ZAssembly.lean").write_text(
            src.replace("by trivial", "sorry").replace("namespace N\n", "namespace N\n" + body + "\n"))
        run(rc, sys.executable, "-B", S / "verify_module.py", "D/ZAssembly", "--static")
    # Installed skills must check the working checkout, never the installation tree.
    local = env.copy()
    del local["ATLAS_ROOT"]
    subprocess.run([*cmd, "--static"], cwd=root, env=local, check=True, capture_output=True)
    run(1, *cmd, "--static", ATLAS_ROOT=str(root / "D"))
    run(2, S / "lean_slot.sh", "build", "Coelestis.D.X", ATLAS_ROOT=str(S))
    run(2, S / "checks.sh", ATLAS_ROOT=str(S))
    for bad in [
        "def a := 1",
        src.replace("True", "False"),
        src + "\naxiom nope : True",
        src + "\nexample : True := by sorry",
    ]:
        proof.write_text(bad)
        run(1, *cmd)
    proof.write_text(src)
    for mod in ["Coelestis.D.X", "Coelestis", "CoelestisTest.D.X", "all Coelestis.D.X"]:
        stmt.write_text("import " + mod + "\n" + src)
        run(1, *cmd)
    proof.write_text(src + """
namespace N
lemma helper : True := by trivial
private lemma internal : True := by trivial
theorem extra : True := by trivial
lemma numbered : True := by trivial
lemma awaiting_number : True := by trivial
end N
""")
    stmt.write_text(src + "\nnamespace N\nlemma awaiting_number : True := by trivial\nend N\n")
    catalogue = root / "catalog"
    catalogue.mkdir()
    entry = catalogue / "01_D.toml"
    entry.write_text('''theory = [
  {id="DX-01", status="proved", module="D.X", lean=["N.t", "N.numbered"], propositions=[
    {id="DX-01.1", lean="N.t", name="Test"},
    {id="DX-01.2", lean="N.numbered", name="Supporting result"},
    {id="DX-01.3", retired=true, note="Retired"}
  ]},
  {id="DX-02", status="proved", module="D.Other", lean=["N.extra"], propositions=[
    {id="DX-02.1", lean="N.extra", name="In another module"}
  ]},
  {id="DX-03", status="imported", propositions=[
    {id="DX-03.1", lean="N.extra", name="Upstream", source="upstream:D"}
  ]}
]''')
    before = [p.read_bytes() for p in [*files, entry]]
    output = run(0, *cmd, "--static").stdout
    assert "helper visibility · N.helper" in output
    assert "proposition numbering · N.extra" in output
    assert "proposition numbering · N.awaiting_number" in output
    assert "proposition numbering · N.helper" not in output
    assert "statement mirror · N.numbered is numbered" in output
    assert not any("N.internal" in line or "N.t " in line
                   for line in output.splitlines() if line.startswith("REVIEW"))
    assert [p.read_bytes() for p in [*files, entry]] == before
    scripts = root / "scripts"
    scripts.mkdir()
    (scripts / "comparator.py").write_bytes((SKILL.parents[1] / "scripts/comparator.py").read_bytes())
    assembly = proof.parent / "Other.lean"
    assembly.write_text("import Coelestis.D.Middle\n")
    middle = proof.parent / "Middle.lean"
    middle.write_text("import Coelestis.D.X\n")
    output = run(0, *cmd, "--static").stdout
    assert "proposition numbering · N.extra" not in output
    assert "proposition numbering · N.awaiting_number" in output
    middle.write_text("-- import Coelestis.D.X\n")
    assert "proposition numbering · N.extra" in run(0, *cmd, "--static").stdout
    entry.write_text("theory = [")
    assert "numbering check unavailable" in run(0, *cmd, "--static").stdout
    entry.unlink()
    proof.write_text(src + "\ndef hidden : Nat := 1")
    run(1, *cmd, "--static")
    stmt.write_text(src + "\ntheorem missing : True := by trivial")
    run(1, *cmd, "--static")
    # A definitions-only module passes when its headers match and it has a test;
    # a changed header, a missing test or a file with no declarations still fails.
    stmt.write_text("def a := 1")
    proof.write_text("def a := 1")
    assert "Definitions-only module: no theorem to compare" in run(0, *cmd, "--static").stdout
    proof.write_text("def a : Nat := 1")
    run(1, *cmd, "--static")
    stmt.write_text("import Mathlib")
    proof.write_text("import Mathlib")
    run(1, *cmd, "--static")
    for tree in ["Coelestis", "CoelestisStatements"]:
        (root / tree / "D" / "DefsAssembly.lean").write_text("def a := 1")
    run(1, sys.executable, "-B", S / "verify_module.py", "D/DefsAssembly", "--static")
    proof.write_text(src)
    stmt.write_text(src.replace("by trivial", "sorry"))
    slot = S / "lean_slot.sh"
    for args in [[], ["build"], ["build", "Coelestis"], ["oops", "D.X"], ["compare", "--run"]]:
        run(2, slot, *args)
    assert not (root / "calls").exists()
    ok = "'N.t' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
    run(0, *cmd, OUTPUT=ok)
    run(0, *cmd, OUTPUT="'N.t' does not depend on any axioms")
    run(1, *cmd, OUTPUT=ok, CHANGE="yes")
    proof.write_text(src)
    run(1, *cmd, OUTPUT=ok + "\n" + ok)
    run(1, *cmd, OUTPUT=ok, RC="1")
    run(1, *cmd, OUTPUT=ok, BUILD_RC="2")
    run(1, *cmd, OUTPUT=ok.replace("propext", "sorryAx"))
    run(1, *cmd, OUTPUT="")
    # A CoelestisShared module is screened, built and axiom-probed on its own.
    shared_file = root / "CoelestisShared" / "D" / "S.lean"
    shared_file.parent.mkdir(parents=True)
    shared_file.write_text(src.replace("/- /- sorry -/ -- axiom -/\n", "/- sorry -/\n"))
    sh = [sys.executable, "-B", S / "verify_module.py", "--shared", "D/S"]
    assert "CoelestisShared · 2 headers · 1 theorems" in run(0, *sh, "--static").stdout
    run(0, sys.executable, "-B", S / "verify_module.py", "CoelestisShared/D/S.lean", "--static")
    run(0, *sh, OUTPUT=ok)
    assert (root / "calls").read_text().splitlines()[-2] == "build CoelestisShared.D.S"
    run(1, *sh, OUTPUT=ok.replace("propext", "sorryAx"))
    run(1, *sh, OUTPUT="")
    run(1, *sh, OUTPUT=ok, BUILD_RC="2")
    run(1, *sh, OUTPUT=ok, CHANGE="shared")
    for bad in ["", "-- only a comment", src + "\nexample : True := by sorry",
                src + "\nattribute [implemented_by id] N.f", src.replace("by trivial", "by native_decide")]:
        shared_file.write_text(bad)
        run(1, *sh, "--static")
    (root / "CoelestisShared" / "Top.lean").write_text("def a := 1")
    run(0, sys.executable, "-B", S / "verify_module.py", "--shared", "Top", "--static")
    run(2, sys.executable, "-B", S / "verify_module.py", "Top", "--static")
    run(0, slot, "compare-local", "DF-11")
    run(0, slot, "compare", "DF-11")
    assert (root / "calls").read_text().splitlines()[-2:] == [
        "scripts/comparator.py --run --no-sandbox DF-11",
        "scripts/comparator.py --run DF-11",
    ]
    assert not list((root / "slots").iterdir())
    for i in range(1, 4):
        (root / "slots" / f"slot{i}").mkdir()
    # Three occupied slots still leave room for one job.
    run(0, slot, "build", "D.X", ATLAS_NO_WAIT="1")
    for i in range(4, 7):
        (root / "slots" / f"slot{i}").mkdir()
    # A PID-less legacy reservation never permits a burst.
    run(75, slot, "build", "D.X", ATLAS_NO_WAIT="1", LIMIT="8")
    before = (root / "calls").read_text()
    run(75, slot, "build", "D.X", ATLAS_NO_WAIT="1")
    assert len(list((root / "slots").iterdir())) == 6
    run(0, *cmd, "--static")
    assert (root / "calls").read_text() == before
    # A slot whose recorded owner has exited is reclaimed; a live owner or a
    # slot without a PID file (older runner, or mid-creation) is left alone.
    slots = root / "slots"
    live = str(os.getpid())
    dead_proc = subprocess.Popen(["true"]); dead_proc.wait()
    dead = str(dead_proc.pid)
    for i in range(1, 7):
        (slots / f"slot{i}" / "pid").write_text(live)
    run(75, slot, "build", "D.X", ATLAS_NO_WAIT="1")
    assert all((slots / f"slot{i}" / "pid").read_text() == live for i in range(1, 7))
    (slots / "slot2" / "pid").write_text(dead)
    run(75, slot, "build", "D.X", ATLAS_NO_WAIT="1")
    assert sorted(p.name for p in slots.iterdir()) == ["slot1", "slot3", "slot4", "slot5", "slot6"]
    for i in (5, 6):
        (slots / f"slot{i}" / "pid").unlink()
        (slots / f"slot{i}").rmdir()
    run(0, slot, "build", "D.X", ATLAS_NO_WAIT="1")
    assert (root / "calls").read_text().splitlines()[-1] == "build D.X"
    for i in (1, 3, 4):
        (slots / f"slot{i}" / "pid").unlink()
        (slots / f"slot{i}").rmdir()
    run(0, slot, "build", "D.X")
    assert not list(slots.iterdir())
    # The runner must stay usable when HOME has no elan install (zsh refills an
    # unset HOME from the user database, so point it at an empty directory):
    # PATH must still resolve to the stub lake, not a real toolchain.
    empty_home = root / "empty-home"
    empty_home.mkdir()
    no_home = {**env, "HOME": str(empty_home)}
    no_home_run = subprocess.run(
        [slot, "build", "D.X"], env=no_home, text=True,
        capture_output=True, timeout=30,
    )
    assert no_home_run.returncode == 0, no_home_run
    assert not list(slots.iterdir())
    run(1, S / "checks.sh", "EA-20", "NE-39.1", REVIEW_RC="1")
    assert (root / "calls").read_text().splitlines()[-3:] == [
        "scripts/check_catalog.py",
        "scripts/check_proposition_review.py --focus EA-20 NE-39.1",
        "scripts/check_proposition_history.py --base HEAD",
    ]
    run(0, S / "checks.sh")
    assert (root / "calls").read_text().splitlines()[-2] == "scripts/check_proposition_review.py"
    print("links + mock regression checks OK")
