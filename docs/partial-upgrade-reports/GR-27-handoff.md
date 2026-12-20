# GR-27 handoff

Date checked: 2026-12-20.

## Concurrency gate

GR-27 is not stable for a surgical edit. The repository already has concurrent
working-tree changes, and the GR-27-specific files are untracked. Their mtimes
at inspection were:

- `CoelestisStatements/GeneralRelativity/NullCutAreaAssembly.lean` 02:17:33
- `Coelestis/GeneralRelativity/NullCutAreaAssembly.lean` 02:04:09
- `CoelestisTest/GeneralRelativity/NullCutAreaAssembly.lean` 01:41:47
- `catalog/35_GeneralRelativity.toml` 00:43:51
- `docs/partial-upgrade-plan.md` 02:16:33

The catalogue currently has `GR-27` as `proved-partial`, with the original
`draft_modules` list and cross-links `GR-48.1`, `GR-48.2`, `GR-55.1`, and
`GR-55.2`. I did not overwrite the statement, proof, test, catalogue, or plan.

## Existing shortest assembly

The untracked files already provide the shortest conditional assembly:

- `NullCutAreaEquality.lean` states/proves the measure-theoretic equality
  rigidity for an old-generator density and a nonnegative new-generator
  density.
- `NullCutAreaAssembly.lean` assembles the inequality and equality iff in one
  theorem, using `integral_mono_ae`, `integral_nonneg_of_ae`, and the equality
  lemma.
- Its test checks a Dirac-measure zero-gain instance.

The scope is a prescribed pair of measurable label spaces and prescribed
integrable cut densities. It supports old-generator transport plus an explicit
nonnegative new-generator contribution. It does not derive an event horizon
from asymptotic predictability, establish geometric area densities, handle
arbitrary cuts, or prove generator joining/splitting laws. It therefore cannot
honestly upgrade the original Hawking theorem by itself.

## Next owner action

After the concurrent edits settle, review the three GR-27 files declaration by
declaration, run the requested targeted checks, and update only the GR-27
catalogue record if the conditional scope is accepted. Keep the parent
`proved-partial` unless a separately numbered, scope-frozen child entry is
created.

No `lake build`, comparator, snapshot, proof queue, sandbox receipt, or root
import was run or changed in this handoff.
