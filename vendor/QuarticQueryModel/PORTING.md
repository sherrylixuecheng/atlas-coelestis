# QuarticQueryModel import

[quartic-query-lean](https://github.com/wcook04/quartic-query-lean/tree/f192def14f95a3aff7da5866f35be7b565595e1d), Apache-2.0, release `v1.0.2`, upstream Lean `v4.36.0-rc2`.

Selected Lean modules, copied from `lean/QuarticQuery/` at the pinned commit: `QuarticQuery/Statement.lean`, `QuarticQuery/Model/Classical.lean`, `QuarticQuery/Model/Quantum.lean`. Retained source licence: `LICENSE`. No porting edits.

Finite complex states have a query index, Boolean answer bit and finite workspace. The Boolean oracle permutes basis labels, preserves the norm and is an involution. A computational-basis projection splits the squared norm between complementary branches. Finite adaptive programs with unitary, query, projection and Boolean output nodes have total output mass equal to the initial squared norm. This selection covers the finite quantum model and its normalization. The nearly quartic query-complexity separation is outside its scope. Human scientific review pending.

The repository records the pinned commit and release (`docs/imports.md`, `census/libraries.toml`, `census/raw/upstream_QuarticQueryModel.json`) but no checksums of the upstream files, so the unchanged state rests on the import record and was not re-diffed against upstream when this file was written.
