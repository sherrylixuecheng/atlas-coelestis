### QI-55 · Qrig

[qrig](https://github.com/ShashiQubit/qrig/tree/954210f7830c8d2911e29ac731b02cd23c5356fe), Apache-2.0, upstream v4.28.0. Unchanged files, no porting edits.

Selected unchanged from v1.1.0. Two circuits of the same arity, a Boolean control value, a vector input and local base-gate actions. Controlling the sequential composition has the same vector action as sequentially applying the individually controlled circuits. Only the upstream vector semantics and locality hypothesis are checked. This is a soundness result for the equation. One circuit, a vector input and local base-gate actions. Successive negative and positive control of the same circuit have the vector action of the identity wire in parallel with that circuit. The equality is in the upstream denotation, covering arbitrary local actions. Two circuits of equal arity, a vector input and local base-gate actions. Positive control of the second circuit commutes with negative control of the first in vector semantics. No assertion of general commutation for controls that act on the same control branch.

Original declaration anchors at fixed release v1.1.0

- [Qrig.ctrl_seq](https://github.com/ShashiQubit/qrig/blob/954210f7830c8d2911e29ac731b02cd23c5356fe/QrigProofs/ControlEquations.lean#L122)
- [Qrig.complementarity](https://github.com/ShashiQubit/qrig/blob/954210f7830c8d2911e29ac731b02cd23c5356fe/QrigProofs/ControlEquations.lean#L204)
- [Qrig.ctrl_comm](https://github.com/ShashiQubit/qrig/blob/954210f7830c8d2911e29ac731b02cd23c5356fe/QrigProofs/ControlEquations.lean#L228)
