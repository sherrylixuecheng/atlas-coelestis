### KN-20 · DUnstableCores

[palomar-p003-d-unstable-cores](https://github.com/mmislan/palomar-p003-d-unstable-cores/tree/95798cfde0bf77c95f63d211b18c19cb63c9cad8), Apache-2.0, upstream v4.35.0-rc2. One proof-only compatibility port.

A consistent four-species, five-reaction network has positive kernel flux and an independently tunable reactant-supported derivative matrix. Its Jacobian has an eigenvalue with positive real part and no supported child selection is a D-unstable core. This is a parameter-rich model; mass-action realization and Hopf bifurcation are outside scope. Conceptually related to KN-01 reaction kinetics and KN-12 reaction-network stability. Human scientific review pending.

- `proofs/DUnstableCores/SupportedWeightNormalization.lean` uses `Matrix.toBlock p p` in the two auxiliary diagonal-block equalities and removes the deprecated `Matrix.toSquareBlockProp` name from three simplifications for Lean v4.37.0-rc2. Fixer GPT-6.1 Sol medium. The indexed theorem file and statement are unchanged. All 23 selected modules compile with the port, and the indexed theorem uses the standard three axioms.
