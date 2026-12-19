# GravityLedger

[Jeromie Beasley's gravity-ledger-lean](https://github.com/dicipler-pixel/gravity-ledger-lean)
at public commit [`885932f0afc78daf4daad993ba475b24812b39f1`](https://github.com/dicipler-pixel/gravity-ledger-lean/tree/885932f0afc78daf4daad993ba475b24812b39f1).
The archived GitHub release and tag lists were empty at selection. The vendored
[Lean file](https://github.com/dicipler-pixel/gravity-ledger-lean/blob/885932f0afc78daf4daad993ba475b24812b39f1/GravityOverlap.lean)
and [MIT license](LICENSE) retain their upstream bytes and paths relative to this
directory. The fixed
[licensing statement](https://github.com/dicipler-pixel/gravity-ledger-lean/blob/885932f0afc78daf4daad993ba475b24812b39f1/LICENSING.md)
assigns Lean code MIT and written material CC BY 4.0. Only the Lean module and MIT
license are copied. Their Git blob hashes match the pinned GitHub tree
(`4d1b098fc943b2882c95e20a84aef196476d1d96` and
`07479bb9eb69207baf3b3fe90ca20e1342afdcf4`, respectively).

## Selection and verification

QA-33.1 indexes `GravityOverlap.overlap_quadratic_limit`. The module imports
Atlas's Mathlib and uses its own exact overlap identity and difference-square
limit. The module also contains three consequences and a C² specialization. The
independent `Gravity.lean` module, false controls and numerical scripts are
outside the selection. There are no porting edits.

For an entrywise differentiable path of finite complex idempotent matrices
through `P(0)`, assume idempotence and real trace `k` both at zero and near
zero. With entrywise derivative `D`, the normalized real trace-overlap change
`(Re Tr(P(0) P(t)) − k) / t²` converges to `−Re Tr(D²) / 2` through nonzero
real `t`. Hermitian projection paths give the quantum-subspace overlap
specialization. Constant trace enters as a hypothesis. Local rank constancy,
dynamics and gravitational field equations lie outside this statement.

The unchanged module elaborated on Atlas's Lean v4.37.0-rc2 and
`#print axioms GravityOverlap.overlap_quadratic_limit` returned
`[propext, Classical.choice, Quot.sound]`. Human scientific review is pending.
