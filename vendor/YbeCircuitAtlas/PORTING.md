# Boolean circuit realization of a four-state Yang–Baxter map

[Release v1.2.1](https://github.com/0thernes/ybe-perfect-tensor-atlas/releases/tag/v1.2.1), [pinned source](https://github.com/0thernes/ybe-perfect-tensor-atlas/tree/2ff4c2e2d2236ebb0325e70f7b5040ff16fd29fc), Apache-2.0 code. Upstream Lean v4.35.0. Lean bytes and source attribution are preserved. Selected declarations passed direct Lean elaboration and the standard-axiom audit. Documentary licence and attribution notices are retained.

- [YbeAtlas/Core.lean](https://github.com/0thernes/ybe-perfect-tensor-atlas/blob/2ff4c2e2d2236ebb0325e70f7b5040ff16fd29fc/lean/YbeAtlas/Core.lean)
- [YbeAtlas/QuantumBridge.lean](https://github.com/0thernes/ybe-perfect-tensor-atlas/blob/2ff4c2e2d2236ebb0325e70f7b5040ff16fd29fc/lean/YbeAtlas/QuantumBridge.lean)

Boolean model: each of four symbols is encoded as two bits and a fixed 14-CNOT circuit acts on four bits. QI-84.1: for every pair of symbols the output bits encode the two components of the specified four-state Yang–Baxter map; the circuit equals the explicit Boolean map recorded in the source and is an involution. QI-84.2: on six bits, the 121 and 212 compositions of the circuit on adjacent register pairs agree for all 64 inputs. Not covered: statevector entanglement, perfect-tensor or AME properties and gate-count optimality. Human scientific review pending.
