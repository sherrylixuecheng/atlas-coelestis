# Classical partial-upgrade scan · round 2

Date: 2026-12-20

## Scope

Scanned `proved-partial` entries in `catalog/32_ClassicalMechanics.toml`,
`catalog/33_Electromagnetism.toml`, and `catalog/45_Plasma.toml`, together with
their statement, proof, and test files. No Lake build, comparator, or snapshot
command was run.

## Candidate closest to closure

PL-12, Woltjer-Taylor theorem, is the shortest plausible honest assembly. The
tracked files `Coelestis/Plasma/WoltjerHilbertRigidity.lean`,
`CoelestisStatements/Plasma/WoltjerHilbertRigidity.lean`, and
`CoelestisTest/Plasma/WoltjerHilbertRigidity.lean` have no individual worktree
diff. The proof already supplies a compact self-adjoint Hilbert-space version
of the top-Rayleigh eigenfield, the fixed-helicity minimizer, and the
minimizer/eigenfield equivalence. Its honest scope is the stated abstract
Hilbert-space model with compact symmetric inverse-curl operator, not the
continuum plasma domain or boundary-value theorem.

## Blocking concurrent change

`catalog/45_Plasma.toml` is modified in the shared worktree. Because the
catalogue is part of the entry and its current diff cannot be attributed to
this scan, PL-12 is not a clean candidate for a catalogue/proof assembly in
this round. The ClassicalMechanics and Electromagnetism candidates likewise
have active edits or untracked assembly files in their corresponding
directories.

No files other than this handoff report were changed.
