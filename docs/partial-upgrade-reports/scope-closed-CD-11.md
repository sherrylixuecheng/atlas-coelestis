# CD-11 scope-closed audit

**Checked:** 2026-12-20
**Decision:** freeze only. No catalogue, proof-queue, Lean source, root import, or generated snapshot was changed by this audit.

## Concurrency and duplicate-child check

`catalog/43_CondensedMatter.toml` already contains the parent `CD-11` with
`status = "proved-partial"` and cross-links to `CD-56.1`, `CD-56.2`, and
`CD-94.1`. It also already contains `CD-94` as a `proved` derived child with
module `CondensedMatter.NagaokaCompleteGraphAssembly` and author
`GPT-6.2 Sol medium`.

The corresponding statement, proof, and test files are currently untracked in
the shared working tree:

- `CoelestisStatements/CondensedMatter/NagaokaCompleteGraphAssembly.lean`
- `Coelestis/CondensedMatter/NagaokaCompleteGraphAssembly.lean`
- `CoelestisTest/CondensedMatter/NagaokaCompleteGraphAssembly.lean`

This is an active parallel change. Registering another child for CD-11 would
duplicate `CD-94` and risk overwriting or racing that work. The catalogue and
many unrelated Lean files are also modified in the working tree. No new
registration is therefore safe in this pass.

## Frozen scope

The smallest existing scope-closed version is the finite complete-positive
Tasaki-form one-hole result already represented by CD-94. It assumes finite
sites and modes, site-major orbital order, symmetric real hopping, strict
positivity off the diagonal, zero diagonal, a nonempty fixed-down-spin
one-hole sector, and an explicit enumeration of occupied sites around each
hole. The complete graph lemma supplies configuration-graph connectivity to
CD-56. The conclusion is a positive site eigenvector, the real hole-gauge
energy lower bound, equality for real multiples of its Perron lift, and
maximal spin for the currently defined `totalSpinSq` on each enumerated fiber.

This scope does not identify `totalSpinSq` with the full CAR total-spin
operator, prove uniqueness up to a complex phase, establish connectivity for
general lattices, cover sectors outside one hole or fixed population, or take a
thermodynamic limit. The CD-11 parent must remain `proved-partial`.

## Coverage matrix

| component | statement | proof | test | audit status |
|---|---|---|---|---|
| CAR one-hole encoding and occupation facts | `NagaokaOneHole.lean`, `OneHoleCARProjection.lean` | matching files under `Coelestis/CondensedMatter/` | matching files under `CoelestisTest/CondensedMatter/` | Existing support for CD-56.5--CD-56.8. Local assembly exists, but full CAR/operator identification remains outside scope. |
| Ordered Fock sign and projected hop | `OneHoleFockSign.lean`, `OneHoleCARProjection.lean` | matching proof files | matching test files | Existing CD-79/CD-82 support. General physical-lattice connectivity is not supplied. |
| Configuration graph symmetry and fiber lift | `OneHoleConfigurationGraph.lean`, `OneHoleSpinLift.lean` | matching proof files | matching test files | Existing CD-77/CD-78 support under explicit finite hypotheses. |
| Connected-sector ground ray and saturated fiber spin | `OneHoleSectorGroundRay.lean`, `OneHoleConnectedGroundState.lean`, `OneHoleSaturatedSpinSector.lean`, `SpinHalfSymmetricCasimir.lean` | matching proof files | matching test files | Existing CD-84--CD-86/CD-85 support. Conclusion is for the formal fiber operator and real amplitudes. |
| Complete-positive specialization | `NagaokaCompleteGraphAssembly.lean` | `Coelestis/CondensedMatter/NagaokaCompleteGraphAssembly.lean` | `CoelestisTest/CondensedMatter/NagaokaCompleteGraphAssembly.lean` | Already represented by CD-94. Files are concurrent untracked changes, so full build/comparator and provenance acceptance are not independently re-established here. |
| Parent CD-11 | `NagaokaOneHole.lean` | `Coelestis/CondensedMatter/NagaokaOneHole.lean` | `CoelestisTest/CondensedMatter/NagaokaOneHole.lean` | Keep `proved-partial`. The remaining exclusions are substantive. |

## Verification state and freeze recommendation

The proof queue records CD-56 and its supporting modules as locally built, with
human scientific review and sandboxed comparator verification pending. The
queue also records the complete-graph work as a CD-11 draft. I did not rerun
`lake build`, `python3 scripts/check_catalog.py`, or
`python3 scripts/comparator.py --run` because the shared tree contains active
parallel edits and the child files are not yet a settled independent change.

Freeze CD-11 at the conditional finite scope above. After the parallel CD-94
change settles, verify its statement, proof, and meaningful test together,
then run the catalogue check, relevant Lake builds, and the sandboxed
comparator. Do not promote CD-11 itself or claim the unrestricted Nagaoka
theorem from these modules.
