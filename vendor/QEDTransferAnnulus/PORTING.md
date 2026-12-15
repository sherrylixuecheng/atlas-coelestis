# QEDTransferAnnulus import

[aravindkarthigeyan/vacuum-relative-stability](https://github.com/aravindkarthigeyan/vacuum-relative-stability/tree/5cc384467baa0157fcd2a494135cbdad32768e8f), Apache-2.0, upstream Lean `v4.35.0`.

Selected declaration `QEDCore.PaperA.Provider.positivity_and_transfer_annulus`. The copied files are the selected module and its local import closure. Atlas uses its existing Lean and Mathlib toolchain.

GPT-6.1 Sol medium removed two direct definition imports from the provider. Both modules are still supplied transitively through Annulus and Homotopy. GPT-6.2 Sol medium added the modification notice to the file header. The other 18 Lean modules are unchanged. See [the exact patch](port.diff).

- `lean/Core/PaperA/Defs/Step.lean` → `Core/PaperA/Defs/Step.lean`
- `lean/Core/PaperA/Defs/DiracOperator.lean` → `Core/PaperA/Defs/DiracOperator.lean`
- `lean/Core/PaperA/Defs/StepGenerator.lean` → `Core/PaperA/Defs/StepGenerator.lean`
- `lean/Core/PaperA/Defs/TransferMatrix.lean` → `Core/PaperA/Defs/TransferMatrix.lean`
- `lean/Core/PaperA/Defs/CenteredTrace.lean` → `Core/PaperA/Defs/CenteredTrace.lean`
- `lean/Core/PaperA/Defs/StepFreeTime.lean` → `Core/PaperA/Defs/StepFreeTime.lean`
- `lean/Core/PaperA/Transfer/DiracAlgebra.lean` → `Core/PaperA/Transfer/DiracAlgebra.lean`
- `lean/Core/PaperA/Transfer/DiracLift.lean` → `Core/PaperA/Transfer/DiracLift.lean`
- `lean/Core/PaperA/Transfer/ExpForm.lean` → `Core/PaperA/Transfer/ExpForm.lean`
- `lean/Core/PaperA/Transfer/DetExp.lean` → `Core/PaperA/Transfer/DetExp.lean`
- `lean/Core/PseudoUnitary.lean` → `Core/PseudoUnitary.lean`
- `lean/Core/PaperA/Transfer/SpectralPairing.lean` → `Core/PaperA/Transfer/SpectralPairing.lean`
- `lean/Core/PaperA/Transfer/History.lean` → `Core/PaperA/Transfer/History.lean`
- `lean/Core/PaperA/Transfer/BetaForm.lean` → `Core/PaperA/Transfer/BetaForm.lean`
- `lean/Core/PaperA/Transfer/RootCount.lean` → `Core/PaperA/Transfer/RootCount.lean`
- `lean/Core/PaperA/Fourier/DetProd.lean` → `Core/PaperA/Fourier/DetProd.lean`
- `lean/Core/PaperA/Transfer/Annulus.lean` → `Core/PaperA/Transfer/Annulus.lean`
- `lean/Core/PaperA/Transfer/Homotopy.lean` → `Core/PaperA/Transfer/Homotopy.lean`
- `lean/Core/PaperA/Provider/PositivityAndTransferAnnulus.lean` → `Core/PaperA/Provider/PositivityAndTransferAnnulus.lean`

For finite Dirac–Clifford transfer matrices built from admissible piecewise-constant free and kick steps with a positive mass floor and positive total free time, the centered trace is positive real. Roots of the characteristic polynomial split across an annulus and pair by inverse complex conjugation, with multiplicity. Human scientific review pending.
