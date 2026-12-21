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
    for name in ["lake", "python3.11"]:
        stub = root / name
        stub.write_text(
            """#!/bin/sh
echo "$@" >> calls
if [ "$1" = scripts/check_proposition_review.py ]; then exit "${REVIEW_RC:-0}"; fi
if [ "$1" = build ]; then exit "${BUILD_RC:-0}"; fi
if [ "$CHANGE" = yes ]; then echo "-- edited" >> Coelestis/D/X.lean; fi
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
        r = subprocess.run(args, env={**env, **opts}, text=True, capture_output=True, timeout=4)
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
    entry.write_text("theory = [")
    assert "numbering check unavailable" in run(0, *cmd, "--static").stdout
    entry.unlink()
    proof.write_text(src + "\ndef hidden : Nat := 1")
    run(1, *cmd, "--static")
    stmt.write_text(src + "\ntheorem missing : True := by trivial")
    run(1, *cmd, "--static")
    stmt.write_text("def a := 1")
    proof.write_text("def a := 1")
    run(1, *cmd)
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
    run(0, slot, "compare-local", "DF-11")
    run(0, slot, "compare", "DF-11")
    assert (root / "calls").read_text().splitlines()[-2:] == [
        "scripts/comparator.py --run --no-sandbox DF-11",
        "scripts/comparator.py --run DF-11",
    ]
    assert not list((root / "slots").iterdir())
    for i in range(1, 5):
        (root / "slots" / f"slot{i}").mkdir()
    before = (root / "calls").read_text()
    run(75, slot, "build", "D.X", ATLAS_NO_WAIT="1")
    assert len(list((root / "slots").iterdir())) == 4
    run(0, *cmd, "--static")
    assert (root / "calls").read_text() == before
    # A slot whose recorded owner has exited is reclaimed; a live owner or a
    # slot without a PID file (older runner, or mid-creation) is left alone.
    slots = root / "slots"
    live = str(os.getpid())
    dead_proc = subprocess.Popen(["true"]); dead_proc.wait()
    dead = str(dead_proc.pid)
    for i in range(1, 5):
        (slots / f"slot{i}" / "pid").write_text(live)
    run(75, slot, "build", "D.X", ATLAS_NO_WAIT="1")
    assert all((slots / f"slot{i}" / "pid").read_text() == live for i in range(1, 5))
    (slots / "slot2" / "pid").write_text(dead)
    run(0, slot, "build", "D.X", ATLAS_NO_WAIT="1")
    assert sorted(p.name for p in slots.iterdir()) == ["slot1", "slot3", "slot4"]
    assert (root / "calls").read_text().splitlines()[-1] == "build D.X"
    for i in (1, 3, 4):
        (slots / f"slot{i}" / "pid").unlink()
        (slots / f"slot{i}").rmdir()
    run(0, slot, "build", "D.X")
    assert not list(slots.iterdir())
    # The runner must remain usable in CI wrappers that do not define HOME;
    # it should leave PATH unchanged instead of constructing /.elan/bin.
    no_home = {k: v for k, v in env.items() if k != "HOME"}
    no_home_run = subprocess.run(
        [slot, "build", "D.X"], env=no_home, text=True,
        capture_output=True, timeout=4,
    )
    assert no_home_run.returncode == 0, no_home_run
    assert not list(slots.iterdir())
    run(1, S / "checks.sh", "EA-20", "NE-42.1", REVIEW_RC="1")
    assert (root / "calls").read_text().splitlines()[-3:] == [
        "scripts/check_catalog.py",
        "scripts/check_proposition_review.py --focus EA-20 NE-42.1",
        "scripts/check_proposition_history.py --base HEAD",
    ]
    run(0, S / "checks.sh")
    assert (root / "calls").read_text().splitlines()[-2] == "scripts/check_proposition_review.py"
    print("links + mock regression checks OK")
