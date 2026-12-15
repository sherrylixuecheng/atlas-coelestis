# YangMillsLatticeCoulomb

Selected from Anish Gupta's [v2026.12.15.1](https://github.com/agupta/math/tree/e4990d8d62c644e5e11f04219feffe9de1b7c134) release at commit
`e4990d8d62c644e5e11f04219feffe9de1b7c134`. The upstream [licensing notice](NOTICE.upstream)
grants [Apache 2.0](LICENSE) for the original Lean sources and separate terms
for the manuscript.

- `yang-mills-lattice/lean/YangMillsLattice/CoulombEstimates.lean` as `YangMillsLattice.CoulombEstimates`

The selected module is byte-identical to the release and imports Mathlib.
The top-level release and selected source subtree do not specify a pinned Lean
toolchain. `lake build YangMillsLatticeCoulomb` passed with Atlas's
Lean/Mathlib v4.37.0-rc2. The selected declaration uses only `propext`,
`Classical.choice` and `Quot.sound`.
QF-44.1 indexes only `YangMillsLattice.CoulombEstimates.stability`, the finite-graph gauge
comparison from Lemma 4.2 of the upstream Coulomb-gauge manuscript.
