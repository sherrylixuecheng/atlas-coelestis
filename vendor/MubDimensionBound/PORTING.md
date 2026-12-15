### QI-64 · MubDimensionBound

[solved-conjectures](https://github.com/idirectships/solved-conjectures/tree/f5dcb32648a390efe22004360e81c51a357929a0), MIT, upstream unknown (no toolchain for this standalone file). Declaration subset port.

Selected from release v2026.12.10-teorth93a-wowii. Any m mutually unbiased orthonormal bases of ℂ^d with d ≥ 2 (orthonormal within each basis, squared overlap 1/d between vectors of distinct bases) satisfy m ≤ d+1. The proof uses the nonnegativity of the squared norm of a second-moment defect, which is proved, not assumed. The source selection comprises the dimension bound and its declaration dependencies. Human scientific review pending.

- Selected · [MubBound.lean](https://github.com/idirectships/solved-conjectures/blob/f5dcb32648a390efe22004360e81c51a357929a0/solves/quantum-mub-ame-obstructions/QuantumMubAmePhase2.lean)

### Porting change in `MubBound.lean`

Extract the dimension-bound declaration and required definitions and lemmas from the release module. Keep the Mathlib import. The retained statements and proofs are unchanged. [Diff](port.diff).
