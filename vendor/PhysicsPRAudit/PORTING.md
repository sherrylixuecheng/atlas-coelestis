### EC-22 · PhysicsPRAudit

[physics-pr-lean-audit](https://github.com/ibarapascal/physics-pr-lean-audit/tree/6ad169cc8b3d4e395cbb0d140307ed7e431e192c), MIT, upstream v4.34.1. Unchanged files, no porting edits.

Selected unchanged from release v1.0.0. Only the declared conversion result is indexed. The upstream module also contains other unselected declarations. The upstream citation and licence records and the PyBaMM BSD-3-Clause notice are retained. The compared functions are the exact-real transcriptions in the selected module. Input concentration c is in mol/m³ and temperature T in kelvin. The SI transcription equals 10⁻⁴ times the reference expression in cm²/s evaluated at c/1000 in mol/L. The Lean equality holds for all real inputs under Lean division semantics. The physical formula comparison excludes the pole T = 229 + 0.005c. Empirical fit accuracy, original-paper correspondence and floating-point runtime behavior are outside this proof. Human scientific review pending.

- Selected · [PhysAudit/PyBaMM5888.lean](https://github.com/ibarapascal/physics-pr-lean-audit/blob/6ad169cc8b3d4e395cbb0d140307ed7e431e192c/lean/PhysAudit/PyBaMM5888.lean)
