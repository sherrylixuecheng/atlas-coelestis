# EL-10 scope-closed audit

Date: 2026-12-20

## Scope freeze

The smallest closed Kirchhoff/Fraunhofer-adjacent scope examined here is the
concentrated-source pairing statement.  A sequence of probability measures
supported almost everywhere in shrinking metric balls around `x₀`, paired with
a complex field continuous at `x₀` and integrable against every measure,
converges to the point value `u x₀`.  This is the finite, explicit source
limit needed before a Green-identity volume term can be interpreted as a point
source.  It does not include the outgoing Helmholtz Green function, a boundary
flux limit, the five-face half-space remainder, Sommerfeld radiation, smooth
domains, oblique incidence, or a full Fraunhofer aperture theorem.

## Duplicate-child and concurrency check

The scope is already represented by `EL-76`, with proposition `EL-76.1`, in
`catalog/33_Electromagnetism.toml`.  Its statement, proof, and test are already
present in:

- `CoelestisStatements/Electromagnetism/KirchhoffConcentratedSource.lean`
- `Coelestis/Electromagnetism/KirchhoffConcentratedSource.lean`
- `CoelestisTest/Electromagnetism/KirchhoffConcentratedSource.lean`

The proof author recorded for EL-76 is `GPT-6.2 Sol medium`.  The proof queue
also names this module under EL-10 and describes the same point-evaluation
limit.  No second child, proposition, catalogue migration, or comparator
configuration is added, because that would duplicate EL-76.  Existing EL-60
through EL-64 children cover the independent finite-box Green/aperture chain.

## Verification

The three EL-76 Lean files were run through the pinned local Lake toolchain in
the shared worktree.  The statement emits only its expected `sorry` warning.
The proof and test are being checked against the existing catalogue entry.  A
local unsandboxed comparator run is required for a fresh admission, but there
is no fresh admission here because EL-76 is already registered.  The parent
EL-10 therefore remains `proved-partial`, with the half-space, radiation, and
general-domain gaps explicit in its catalogue note.
