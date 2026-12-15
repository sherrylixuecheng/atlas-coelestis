### CD-28 · FermionicLean

[FermionicLean](https://github.com/etjoa002/FermionicLean/tree/f2a5c8696de6d20167e190b46fe94c6e45011427), Apache-2.0, upstream v4.35.0-rc3. Ported dependencies are listed below.

Finite periodic chain of N nonzero sites, one fermionic mode per site, with cyclic finRotate coupling and H = quadHam (-kitaevCov N) = (i/2) sum_i c_{x_{i+1}} c_{y_i}. Ground-state energy -N/2 and orthogonal-density energy at least -N/2+1, attained. Unlike CD-16 this is a periodic many-body unit-gap result, not open-chain endpoint Majorana zero modes. Human scientific review pending.

Proof-only compatibility changes for Lean 4.37.0-rc2 by GPT-6.1 Sol medium. The two selected statements and their proofs in Chain/KitaevGap.lean are unchanged. The library uses a local heartbeat budget of 800000.

- `FermionicLean/Chain/Fourier.lean` — Use explicit scalar congrArg for homogeneousCovariance_translation and typed congrArg₂ for momentumCovariance_neg to avoid expensive matrix reduction.
- `FermionicLean/Fock/Gate.lean` — Expand Function.swap in the final simplification of covariance_gate_occ10.
- `FermionicLean/Fock/GaussianMap.lean` — In recursion_contractRaw, use explicit congrArg for the sum and expand Matrix.vecMul_apply before the symmetry step to avoid reduction timeouts.
- `FermionicLean/Contraction/Bond.lean` — Expand Function.swap in the final simplification of teleportInput_eq_submatrix.
