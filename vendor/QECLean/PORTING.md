# QECLean selected import

Source https://github.com/QECLean/QECLean, release v0.2.0, commit 47876ae4e0e204e850ae30993d12a3c22c6e4511. Apache-2.0. Root LICENSE and CITATION.cff retained unchanged.

Selected QEC/Foundations/Basic.lean, KetNotation.lean and Gates.lean unchanged. No adaptations or local proof author. Built on Atlas Lean v4.37.0-rc2, pinned Mathlib. Selected Quantum.Xmat_mul_Ymat, Quantum.Ymat_mul_Xmat and Quantum.CNOT_on_ket10 use only propext, Classical.choice, Quot.sound. Full release not certified; human scientific review pending.

## QI-92 · Toric-code distance

[Selected theorem](https://github.com/QECLean/QECLean/blob/47876ae4e0e204e850ae30993d12a3c22c6e4511/QEC/Stabilizer/Codes/Toric/Distance.lean#L43). Imported unchanged from the same 47876ae4e0e204e850ae30993d12a3c22c6e4511 release and retained the existing licence and attribution. The 78-module header closure reuses 3 already-vendored modules and adds 75. Original paths are preserved. The named declaration passed the allowed-axiom audit. A square periodic lattice of integer side L≥2 and the source edge-indexed toric stabilizer code, encoding two logical qubits in 2L² physical qubits. The code has distance L. Every nontrivial logical Pauli of positive weight has weight at least L, and the explicit horizontal X loop attains L. The result concerns distance of the specified stabilizer code. It does not prove Hamiltonian ground-energy degeneracy, dynamical or thermal stability, or a continuum limit. QECLean also proves StabilizerCode.finrank_codespace (codespace dimension 2^k) and defines toricStabilizerCode with k = 2; these are a candidate for importing CD-26 and are not selected here. Human scientific review pending.
