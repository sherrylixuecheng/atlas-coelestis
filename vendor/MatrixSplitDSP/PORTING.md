# MatrixSplitDSP

Selected from [`v1.0.0`](https://github.com/syz51/matrix-split-dsp-canonical-heun/tree/deb0de881fda52356e964c90324b71c03f002a0c) at commit `deb0de881fda52356e964c90324b71c03f002a0c`.
The upstream [licence](LICENSE) grants MIT terms for the Lean code and CC BY 4.0
for the manuscript. The author and source headers are preserved.

The Jost bounds are in `lean/MatrixSplitDSP/Closure/MatrixSchrodingerClosure.lean`. The dependency closure from `lean/` comprises
`Defs`, `Core.MatrixSplitDualSoninPolya`, `Foundations.JacobiDetDeriv` and
`Closure.MatrixCanonicalClosure`. All five Lean files match the release byte for byte.
The catalogue covers the two Jost bounds; co-located canonical and Heun declarations
are present where required by the module imports.

The upstream toolchain is `v4.36.0`. Build this selection in Atlas with `lake build MatrixSplitDSP`.
