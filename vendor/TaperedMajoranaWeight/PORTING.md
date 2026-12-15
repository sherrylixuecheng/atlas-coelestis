### QI-50 · TaperedMajoranaWeight

[tapered-majorana-kraft-lean4](https://github.com/p1us-chh/tapered-majorana-kraft-lean4/tree/70a4e976351e475cd9e70fa5caf8d76a3cb0c7b4), release `v1.0.0`, MIT, upstream v4.36.0. Unchanged files, no porting edits.

- `lean/TaperedMajoranaWeight/Defs.lean` → `TaperedMajoranaWeight/Defs.lean`
- `lean/TaperedMajoranaWeight/Proof.lean` → `TaperedMajoranaWeight/Proof.lean`
- `lean/TaperedMajoranaWeight/Target.lean` → `TaperedMajoranaWeight/Target.lean`
- `lean/TaperedMajoranaWeight/Verify.lean` → `TaperedMajoranaWeight/Verify.lean`

Each selected Lean file is byte-identical to the file at the pinned commit (checked 2026-12-15).

Phase-free Pauli words use Boolean X/Z vectors and binary symplectic anticommutation. For 2n pairwise anticommuting words on n modes with xor-product Z at a prescribed pivot, the minimum total support off the pivot is R(n) = 2nh + 3(n − 3^h), h = floor(log₃ n). Every feasible frame contributes 2n pivot letters, and for n ≥ 2 exchanging one word for the pivot Z gives a strictly lighter unrestricted frame. For two positive spin blocks of u and d modes and distinct prescribed pivots, the attained minimum off both pivots is R(u)+R(d). This selection addresses phase-free support costs. Operator equivalence, simulation complexity and the separate labelled-Kraft and triangle-factor targets lie outside its scope. Human scientific review pending.
