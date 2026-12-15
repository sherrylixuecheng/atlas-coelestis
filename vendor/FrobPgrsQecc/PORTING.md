# FrobPgrsQecc porting record

Katsutoshi Hashimoto’s v1.0.0 release is pinned to [538790515bf660f6f5b39b55270f706eb34757a0](https://github.com/ramuza0113-sketch/frob-pgrs-qecc-lean4/tree/538790515bf660f6f5b39b55270f706eb34757a0).
The five modules in the `MainTheorem` import closure and the release citation
metadata are preserved under the upstream [Apache-2.0 licence](LICENSE).
Upstream used Lean and Mathlib v4.35.0. Atlas uses v4.37.0-rc2.

Both compatibility edits are in `FrobPgrsQecc/FieldLemmas.lean` around lines 145–148.

- Replace `FiniteField.X_pow_card_sub_X_ne_zero Fqq` with
  `Polynomial.X_pow_sub_X_ne_zero` applied to the base-field cardinality bound
  `Fintype.one_lt_card (α := Fq)`.
- Replace `FiniteField.X_pow_card_sub_X_natDegree_eq Fqq` with
  `Polynomial.natDegree_X_pow_sub_X` applied to the same bound.

The replacements prove the same polynomial nonzero and natural-degree facts.
The theorem statements are unchanged. The fixer model is unconfirmed and
recorded as `unknown` in `catalog/ports/fixes.toml`.

`lake build FrobPgrsQecc` builds the selected import closure. Catalogue
propositions are theorems about finite-field matrices and projective
Reed–Solomon codes. The structure-valued code constructors provide isotropic
subspaces, dimensions and symplectic dual-weight bounds. They are outside the
proposition index. Hilbert-space encodings and recovery maps are outside this
model.
