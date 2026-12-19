# AllDNonAbelianEnvelope

[Version v1.0.0 at fixed commit](https://github.com/lluiseriksson/all-d-nonabelian-envelope-rigidity-lean4/tree/b32e661a2defcd77ba56af0d80ec9b97f1c3f6aa), MIT, copyright 2026 Lluis Eriksson. The GitHub tag resolves to the pinned commit. GitHub has no Release for this tag. The accompanying manuscript links to the repository root. The retained files and root LICENSE were checked against the pinned Git tree.

- [`Envelope5/TradingAllD.lean`](https://github.com/lluiseriksson/all-d-nonabelian-envelope-rigidity-lean4/blob/b32e661a2defcd77ba56af0d80ec9b97f1c3f6aa/lean/Envelope5/TradingAllD.lean)
- [`Envelope5/Z2Rigidity.lean`](https://github.com/lluiseriksson/all-d-nonabelian-envelope-rigidity-lean4/blob/b32e661a2defcd77ba56af0d80ec9b97f1c3f6aa/lean/Envelope5/Z2Rigidity.lean)
- Replaced cross-library dependency · upstream [`Envelope5/Core.lean`](https://github.com/lluiseriksson/all-d-nonabelian-envelope-rigidity-lean4/blob/b32e661a2defcd77ba56af0d80ec9b97f1c3f6aa/lean/Envelope5/Core.lean) is not vendored; TradingAllD imports the patched `Envelope4D/Core.lean` from [NonAbelianEnvelope4D](../NonAbelianEnvelope4D/PORTING.md) instead.

Upstream uses Lean 4.36.0. Atlas builds the selected modules with Lean and Mathlib 4.37.0-rc2. The patch records selection and import changes, and updates the affected module summaries. The selected theorem statements and proof bodies are retained. TradingAllD keeps the local Frobenius and polygon inequalities, reuses Envelope4D.Core via an import and namespace opening, and drops the averaged scalar inequalities. The two upstream Core files differ only by their namespace and the associated scoped notation reference. Z2Rigidity keeps the cube and four-cell flux results, drops the scalar bounds and replaces the unused U(N) import with the required Nat and tactic modules. The eigenangle and traceless constant-link branches remain in upstream.

The selected declarations use only standard Lean axioms. Human scientific review is pending.
