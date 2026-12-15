### QI-36 · MVCQuantumCircuits

[mvc-quantum-circuits-lean4](https://github.com/sntntHb/mvc-quantum-circuits-lean4/tree/d0f1c258e4414a0d4a948947bd83031168aeeb97), MIT, upstream v4.36.0. Unchanged files, no porting edits.

Selected explicit 9x9 gate identities over the upstream pair-of-integers Eisenstein representation EInt. U_q3_3 has U†U=9I, a nonzero off-diagonal Gram entry after dual realignment, and exact left/right Weyl transport identities. Source unchanged and compiled with standard axioms on Atlas Lean 4.37.0-rc2. The complex embedding/normalization U/3 and connection of these exact identities to full circuit dynamics are interpretation steps, not separate imported Lean theorems. No admission of the README's complete classification/refutation claims. The upstream module declares a top-level EInt, so it cannot be imported into the same Lean environment as Mathlib's EInt (Mathlib.Order.WithBotTop). Human scientific review pending.
