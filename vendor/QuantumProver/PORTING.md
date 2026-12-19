# QI-96.1 · QuantumProver

[Upstream](https://github.com/math-ysics/quantum_prover/tree/27d3996dd9f9574811f695159c2cca6a995fef2f) at commit
`27d3996dd9f9574811f695159c2cca6a995fef2f`. The 2026-12-15 release and tag lists were empty.
The [upstream licence](https://github.com/math-ysics/quantum_prover/blob/27d3996dd9f9574811f695159c2cca6a995fef2f/lean/LICENSE) covers the Lean sources
under Apache-2.0. The papers carry CC BY 4.0.

The [selected declaration](https://github.com/math-ysics/quantum_prover/blob/27d3996dd9f9574811f695159c2cca6a995fef2f/lean/QuantumProver/InformationTheory/IsotropicFormation/Additivity.lean#L1155)
is `QuantumProver.IsotropicFormation.isotropic_twoFactor_EOF_additive`.
Each vendored path below corresponds to the upstream path prefixed by `lean/`.

| Vendored file | Role |
|---|---|
| `QuantumProver/InformationTheory/IsotropicFormation/Additivity.lean` | Selected declaration |
| `QuantumProver/InformationTheory/IsotropicFormation/Definitions.lean` | Dependency |
| `QuantumProver/InformationTheory/IsotropicFormation/EnsembleBounds.lean` | Dependency |
| `QuantumProver/InformationTheory/IsotropicFormation/EntropyBounds.lean` | Dependency |
| `QuantumProver/InformationTheory/IsotropicFormation/ProductEnsembles.lean` | Dependency |
| `QuantumProver/InformationTheory/IsotropicFormation/StateIdentities.lean` | Dependency |
| `QuantumProver/InformationTheory/IsotropicFormation/TwoFactorBounds.lean` | Dependency |

Each finite complex isotropic factor has local dimension at least two and Bell
fidelity in [0,1]. The finite convex roof of the reduced-state von Neumann entropy
in nats is additive across their product, grouping both Alice systems and both
Bob systems. The result covers two factors. Arbitrary tensor powers, regularized
entanglement cost and the Werner-state results are outside the selection.
Human scientific review pending.

## Compatibility edit

Upstream uses Lean v4.34.1 with Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. Atlas uses Lean and Mathlib
v4.37.0-rc2. The Lake library uses the upstream defaults for implicit parameters.

- `QuantumProver/InformationTheory/IsotropicFormation/ProductEnsembles.lean`, upstream lines 128–129.
  GPT-6.2 Sol medium removed the trailing `ext i` and `simp` steps in
  `realDiagonal_isHermitian`. On the Atlas toolchain the preceding `congr 1`
  already closes the goal. The remaining six Lean files are unchanged.

The isolated build of the selected closure succeeded on the Atlas toolchain.
For the selected declaration, `#print axioms` returned `propext`,
`Classical.choice`, and `Quot.sound`.
