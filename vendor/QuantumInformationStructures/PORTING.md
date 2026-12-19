# QuantumInformationStructures

Source [public snapshot c54b84ed6e50c8940b06a2a4586acf1a0f828123](https://github.com/quantum-atlas-ai/quantum-information-structures/tree/c54b84ed6e50c8940b06a2a4586acf1a0f828123), GitHub default branch export. The version has no GitHub tag or Release. A Zenodo search by repository name returned no matches. Upstream Lean v4.35.0. Copyright 2026 Qatlib Contributors. The selected file is covered by the upstream Apache-2.0 [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Selected file

- [`QuantumInformationStructures/QFIAttainability.lean`](https://github.com/quantum-atlas-ai/quantum-information-structures/blob/c54b84ed6e50c8940b06a2a4586acf1a0f828123/QuantumInformationStructures/QFIAttainability.lean) (upstream Git blob `4f46b88c11630277206791c92b3d0c65b07515c7`). QI-97 selects the two SLD equations and two identities for the first concrete four-dimensional rational certificate. The Hadamard certificate remains in the source module.

## Port to Lean v4.37.0-rc2

- Remove the import and re-export of `Foundations.Matrix.OneDimKernel` and adjust the module description. The selected certificates use only Mathlib and do not use the block commutation lemmas. The [same block lemma in Qatlib](https://github.com/quantum-atlas-ai/qatlib/blob/724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7/Qatlib/Foundations/MatrixAlgebra/OneDimKernel.lean) differs only in namespace and comments.
- Replace `all_goals norm_num` with `norm_num` in `round6_estimator_mean` because Lean v4.37 finds the wrapper redundant. Statements are unchanged.

The [patch](atlas-port.patch) records both edits and maps declaration lines to their upstream positions. Ported by GPT-6.2 Sol medium. A directed Lean build and the axiom audit passed for all 17 theorems in the ported module. Human scientific review is pending.
