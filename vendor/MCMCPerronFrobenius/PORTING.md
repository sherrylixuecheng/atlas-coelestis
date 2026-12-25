# Irreducible Perron–Frobenius (or4nge19/MCMC)

[or4nge19/MCMC](https://github.com/or4nge19/MCMC/tree/581afc0b974c78d53eb2ac671cf6d28be2c35c69), commit `581afc0b974c78d53eb2ac671cf6d28be2c35c69` (2026-11-27), Apache-2.0, "Copyright (c) 2025 Matteo Cipollina". Upstream toolchain Lean/Mathlib `v4.34.1`. Downloaded with the owner's approval of 2026-12-24 for CD-22. The original LICENSE and file headers are retained; the upstream repository has no NOTICE file. The [manifest](source-manifest.json) records each file's upstream blob and, for edited files, the SHA-256 of the ported copy. The original author keeps proof credit.

Selected closure: `MCMC/PF/LinearAlgebra/Matrix/PerronFrobenius/Irreducible.lean` and its local imports `Uniqueness`, `Primitive`, `CollatzWielandt`, `Lemmas`, `MCMC/PF/Auxiliary.lean`, `MCMC/PF/LinearAlgebra/Matrix/Spectrum.lean`, `MCMC/PF/Combinatorics/Quiver/Path.lean` and `MCMC/PF/Data/List.lean`. Paths are unchanged, so module names stay `MCMC.PF.…`. The Lake target `MCMCPerronFrobenius` globs `MCMC.+`. The rest of the repository (MCMC, Dominance, Krein–Rutman and so on) is not copied.

Porting edits for Lean/Mathlib v4.37.0-rc2 (made by Claude Opus 5.5 medium; no statement changed, no declaration renamed):

- `MCMC/PF/Auxiliary.lean`, `Matrix.mul_vec_mul_vec`: the upstream proof unfolds `mulVec` and `mul_apply` with `simp only`, which at this Mathlib no longer rewrites `(A * B) i` and fails with "simp made no progress". The proof is replaced by `rw [mulVec_mulVec]`, the Mathlib lemma stating the same identity.
- `MCMC/PF/LinearAlgebra/Matrix/PerronFrobenius/Lemmas.lean`, `Matrix.toLin'_one_add_eigenvector`: `toLin' A v` is no longer simp-normalized to `A *ᵥ v`, so `simp [..., h]` could not use the hypothesis. A first step `rw [toLin'_apply] at h` is added before the unchanged `simp` call.

All other files are byte-identical to the pin. Deprecation warnings (`stdSimplex`, `toLin'_apply`, `LinearMap.det_toLin'`, `Mathlib.Data.Int.Star`) are left as upstream wrote them. `Combinatorics/Quiver/Path.lean` ends with a commented-out lemma whose body is `sorry`; it is a comment and is not compiled.

Verified with `lake build MCMC.PF.LinearAlgebra.Matrix.PerronFrobenius.Irreducible` (6900 jobs, no errors). `#print axioms` for `Matrix.exists_positive_eigenvector_of_irreducible`, `Matrix.eigenvector_is_positive_of_irreducible`, `Matrix.uniqueness_of_positive_eigenvector_gen`, `Matrix.eigenvalue_le_of_positive_eigenvectors` and `Matrix.pft_irreducible` gives only `propext`, `Classical.choice` and `Quot.sound`. Irreducibility is Mathlib's `Matrix.IsIrreducible`, which includes entrywise nonnegativity. Human scientific review is pending.
