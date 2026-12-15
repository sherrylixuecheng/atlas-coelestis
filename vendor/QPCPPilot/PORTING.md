### QI-51 · QPCPPilot

[qpcp-proofs](https://github.com/qpcpconjecture/qpcp-proofs/tree/de41768dcdab3e91e18be6c9757e10aadd122c04), release `v0.1-pilot`, MIT, upstream v4.36.0. Unchanged files, no porting edits.

- `QPCP/Defs.lean` → `QPCP/Defs.lean`
- `QPCP/Statements.lean` → `QPCP/Statements.lean`
- `QPCP/Proofs/S009.lean` → `QPCP/Proofs/S009.lean`
- `QPCP/Proofs/S011.lean` → `QPCP/Proofs/S011.lean`
- `QPCP/Proofs/S024.lean` → `QPCP/Proofs/S024.lean`
- `QPCP/Proofs/S025.lean` → `QPCP/Proofs/S025.lean`
- `QPCP/Proofs/S027.lean` → `QPCP/Proofs/S027.lean`

Each selected Lean file is byte-identical to the file at the pinned commit (checked 2026-12-15).

Complex matrices are indexed by n-qubit bit strings. The selected pilot declarations cover commutation on disjoint supports, Hermiticity of sums of Hermitian local terms, attainment of the infimum of the real part of the expectation, existence of a unit ground-energy eigenvector for Hermitian matrices, and the classical minimum for a diagonal cost operator. QI-51.2 and QI-51.4 overlap with the finite-dimensional Hermitian observables of QM-01, and QI-51.3 to QI-51.5 overlap with QM-02, which gives the Rayleigh–Ritz bound and attainment starting from the least eigenvalue. This selection starts from the variational infimum in an explicit qubit coordinate model. The pilot definitions are draft upstream. Quantum PCP hardness and gap amplification are outside this selection. Human scientific review pending.
