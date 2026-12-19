# FL-05.2–FL-05.3 · NavierFormal

The [author's public tag](https://github.com/itpplasma/navier-formal/tree/public-2026-09-08)
points to commit `a10bbb1a654035359ed2bf5bfc7013fc4dfa8e9a`. The tag's README
records public distribution under Apache-2.0 on 2026-09-08. GitHub's Releases
API lists no formal Release. The selected files and `LICENSE` have identical Git
blob IDs at that tag and at inspected main commit
`0975f90b2ae5078a732b0bd2840f1e54dcbf91b7`. The tagged tree has no separate
NOTICE file. See the [pinned source](https://github.com/itpplasma/navier-formal/tree/a10bbb1a654035359ed2bf5bfc7013fc4dfa8e9a).

Upstream uses Lean and Mathlib v4.34.0-rc2. The seven files below retain their
upstream paths relative to this directory and are byte-identical to the pin.
They build unchanged on Atlas's Lean and Mathlib v4.37.0-rc2.

| Selection | Upstream and local path |
|---|---|
| Selected module | `NavierFormal/EnergyIdentity.lean` |
| Required import | `NavierFormal/Basic.lean` |
| Required import | `NavierFormal/Regularization.lean` |
| Required import | `NavierFormal/Calculus.lean` |
| Required import | `NavierFormal/IBP.lean` |
| Required import | `NavierFormal/SolutionClass.lean` |
| Required import | `NavierFormal/Energy.lean` |

The named declarations `NavierFormal.EnergyIdentity.energy_hasDerivAt` and
`NavierFormal.EnergyIdentity.energy_identity` use only `propext`,
`Classical.choice` and `Quot.sound`. They assume an existing unforced
classical incompressible solution on all of ℝ³ and the explicit
`EnergyHypotheses` bundle. Their conclusions apply at interior times and
intervals. The separate external uniqueness and literature-axiom modules are
outside the import closure. Human scientific review is pending.
