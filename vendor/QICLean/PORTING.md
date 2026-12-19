# QICLean selected import

Upstream https://github.com/LionSR/QICLean, release v4.37.0-rc2, commit 3dd75e7331b4fd7d5473d3ab213692556afd15a6. Apache-2.0.

All selected source files and attribution files are unchanged. Two modules supply the Weyl twirl proof. Twenty further QICLean modules at the same pin supply the TNLean product-state dependency closure.

Atlas Lean v4.37.0-rc2 compiled the selected closure. Matrix.sum_weyl_conj uses only propext, Classical.choice and Quot.sound. Human scientific review pending.

## QA-13 GKSL admission (2026-12-16)

Twenty-eight further modules at the same commit, all unchanged, give the transitive QICLean closure of `QICLean.Channel.Semigroup.KossakowskiForm`. Eight closure modules were already vendored and are byte-identical to upstream. The new files are:

- `QICLean/Algebra/Kronecker/MaximallyEntangled.lean`
- `QICLean/Algebra/Kronecker/TensorMap.lean`
- `QICLean/Algebra/Matrix/MatrixReindex.lean`
- `QICLean/Algebra/Matrix/MatrixTracePairing.lean`
- `QICLean/Algebra/PartialTrace.lean`
- `QICLean/Algebra/Unitary/MatrixGramUnitary.lean`
- `QICLean/Algebra/Unitary/MatrixIsometryEntries.lean`
- `QICLean/Analysis/Exponential/ProductFormula.lean`
- `QICLean/Analysis/Norm/MatrixOperatorSpace.lean`
- `QICLean/Analysis/Order/DensityMatrix.lean`
- `QICLean/Channel/Basic.lean`
- `QICLean/Channel/Choi/Jamiolkowski.lean`
- `QICLean/Channel/Choi/Rectangular.lean`
- `QICLean/Channel/KrausMap/CompletelyPositiveClosure.lean`
- `QICLean/Channel/KrausMap/KrausFreedom.lean`
- `QICLean/Channel/KrausMap/KrausRepresentation.lean`
- `QICLean/Channel/KrausMap/KrausUnitaryFreedom.lean`
- `QICLean/Channel/Semigroup/Basic.lean`
- `QICLean/Channel/Semigroup/CPClosure.lean`
- `QICLean/Channel/Semigroup/GeneratorDefs.lean`
- `QICLean/Channel/Semigroup/KossakowskiForm.lean`
- `QICLean/Channel/Semigroup/LindbladForm.lean`
- `QICLean/Channel/Semigroup/LindbladForm/Basic.lean`
- `QICLean/Channel/Semigroup/LindbladForm/EulerStep.lean`
- `QICLean/Channel/Semigroup/LindbladForm/GKSLTheorem.lean`
- `QICLean/Channel/Semigroup/LindbladForm/TraceBridge.lean`
- `QICLean/Channel/Semigroup/LindbladForm/Uniqueness.lean`
- `QICLean/Spectral/Eigenvalue/MatrixSpectralDecomp.lean`

The new modules are listed as roots of the `QICLean` library in `lakefile.toml`. `CoelestisImports/Admissions/QA_13.lean` imports the closure. No porting edits. Atlas Lean v4.37.0-rc2 compiled the closure with no `sorry`. `gksl_iff_lindbladForm`, `gksl_iff_ccp_and_traceAnnihilating`, `kossakowski_iff_lindblad` and `gksl_iff_tracelessBasisKossakowskiForm` use only propext, Classical.choice and Quot.sound. Human scientific review pending.
