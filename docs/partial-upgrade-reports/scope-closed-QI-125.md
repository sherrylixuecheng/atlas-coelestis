# QI-125 scope-closed audit

**Audit decision:** keep `QI-125` as `proved-partial`. Do not add another child
or change the catalogue/proof queue in this pass. The existing `QI-137` entry is
the reusable finite tableau child for the part that is actually closed.

## Scope freeze

The parent claim is Gottesman--Knill simulation from an arbitrary tableau of
commuting, independent signed Pauli generators. Its frozen open obligations are

1. reduction of arbitrary commuting independent rows while preserving selected
   pivots,
2. synthesis of a preparation circuit, or an equivalent tableau update, from
   those arbitrary rows with a polynomial operation bound, and
3. the full bit-complexity/runtime interface needed for the simulator.

The finite child scope accepted here is narrower. It starts with a supplied
`GkTableau` whose active supports are pairwise disjoint, whose pivots are
already selected, and whose row circuits are supplied, support-confined, and
bounded by `5*n` gates. It proves simultaneous pivot synthesis and the
`m*(5*n)` bound. The capacity variant derives `m ≤ n` from injective pivots and
therefore gives the `n*(5*n)` bound. This is a finite row-echelon assembly, not
the arbitrary-tableau Gottesman--Knill theorem.

## Coverage matrix

| Parent obligation | Existing artifact | Coverage | Decision |
|---|---|---|---|
| Single signed Pauli row reduction | `QI-136`, `StabilizerSinglePauliReduction` | one row, at most `5*n` gates | retained as prerequisite |
| Simultaneous finite row-echelon synthesis | `QI-137`, `Coelestis.QuantumInformation.GkTableau.synthesize` | complete under disjoint active supports and supplied row circuits | reuse as the scope-closed child |
| Capacity bound independent of generator count | `GkTableau.synthesize_capacity_bound` | complete, derives `m ≤ n` from pivot injectivity | covered inside QI-137 |
| Arbitrary commuting-row elimination with pivot preservation | no complete artifact | open | remains in QI-125 |
| Preparation circuit from arbitrary generators | no complete artifact | open | remains in QI-125 |
| Full bit complexity / Turing-machine runtime | no artifact | open | remains in QI-125 |

## Existing child and verification state

`catalog/46_QuantumInformation.toml` already registers `QI-137` as a proved
derived child with module `QuantumInformation.StabilizerTableauSynthesis`,
theorem `Coelestis.QuantumInformation.GkTableau.synthesize`, and author
`GPT-6.2 Sol medium`. The corresponding statement,
`Coelestis/QuantumInformation/StabilizerTableauSynthesis.lean` proof, and
`CoelestisTest/QuantumInformation/StabilizerTableauSynthesis.lean` smoke test
are present. The proof queue still lists the parent as item 673, with the
arbitrary-row synthesis and bit-complexity gap.

This audit found no second child to register and no safe catalogue edit to
make. The catalogue file is concurrently modified in the worktree, so it was
left untouched.

The targeted Lean build could not be rerun because `lake` is not installed in
the current environment. The local comparator could not be rerun because the
available `python3` lacks the standard-library `tomllib` module. Consequently,
this report records the existing source-level child and its prior registration,
without claiming a fresh build or comparator result.
