# NonAbelianEnvelope4D

[Version v1.0.0 at fixed commit](https://github.com/lluiseriksson/nonabelian-envelope-rigidity-lean4/tree/db7c9829856c9db2b517e03758010df5493fd930), MIT, copyright 2026 Lluis Eriksson. The GitHub tag resolves to the pinned commit. GitHub has no Release for this tag. The accompanying manuscript links to the repository root. The retained files and root LICENSE were checked against the pinned Git tree.

- [`Envelope4D/Core.lean`](https://github.com/lluiseriksson/nonabelian-envelope-rigidity-lean4/blob/db7c9829856c9db2b517e03758010df5493fd930/lean/Envelope4D/Core.lean)
- [`Envelope4D/Gap4D.lean`](https://github.com/lluiseriksson/nonabelian-envelope-rigidity-lean4/blob/db7c9829856c9db2b517e03758010df5493fd930/lean/Envelope4D/Gap4D.lean)
- [`Envelope4D/Abelianization.lean`](https://github.com/lluiseriksson/nonabelian-envelope-rigidity-lean4/blob/db7c9829856c9db2b517e03758010df5493fd930/lean/Envelope4D/Abelianization.lean)
- [`Envelope4D/Rigidity3D.lean`](https://github.com/lluiseriksson/nonabelian-envelope-rigidity-lean4/blob/db7c9829856c9db2b517e03758010df5493fd930/lean/Envelope4D/Rigidity3D.lean)

Upstream uses Lean 4.36.0. Atlas builds the selected modules with Lean and Mathlib 4.37.0-rc2. The patch records selection and import changes, and updates the affected module summaries. The selected theorem statements and proof bodies are retained. Core drops the linear three-cube bound and its helper chain because QF-48.1 already indexes the result. Gap4D preserves the local trace deficit and four-cube exclusion. Abelianization preserves the local commutator and vertex cocycle results, with unused trigonometry and ZMod imports removed. Rigidity3D retains the local floor equality and determinant obstruction, with unused direct imports removed. The scalar optimization, periodic-lattice arguments, staggered crystals, and constant SU(4) examples remain in upstream.

The selected declarations use only standard Lean axioms. Human scientific review is pending.
