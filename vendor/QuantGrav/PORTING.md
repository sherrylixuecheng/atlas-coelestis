# QuantGrav selection

Six unchanged upstream Lean files by Michael Basala, pinned to [commit dde5da5271694de9c5e31b7a017e3efd7264011f](https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/tree/dde5da5271694de9c5e31b7a017e3efd7264011f). The original [MIT licence](LICENSE) covers the software. The separately licensed Chandrasekaran manuscript is outside this selection.

The source uses Lean and Mathlib v4.37.0-rc1. The following module closure compiles on Atlas Lean and Mathlib v4.37.0-rc2.

- [Dependency · QuantGrav/Diamond/FiniteDim.lean](https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/dde5da5271694de9c5e31b7a017e3efd7264011f/QuantGrav/Diamond/FiniteDim.lean)
- [Dependency · QuantGrav/Diamond/Setup.lean](https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/dde5da5271694de9c5e31b7a017e3efd7264011f/QuantGrav/Diamond/Setup.lean)
- [Dependency · QuantGrav/Hypotheses.lean](https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/dde5da5271694de9c5e31b7a017e3efd7264011f/QuantGrav/Hypotheses.lean)
- [Selected · QuantGrav/Diamond/AxiomFive.lean](https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/dde5da5271694de9c5e31b7a017e3efd7264011f/QuantGrav/Diamond/AxiomFive.lean)
- [Dependency · QuantGrav/OperatorAlgebra/CutSums.lean](https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/dde5da5271694de9c5e31b7a017e3efd7264011f/QuantGrav/OperatorAlgebra/CutSums.lean)
- [Selected · QuantGrav/Diamond/ClosedCuts.lean](https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/dde5da5271694de9c5e31b7a017e3efd7264011f/QuantGrav/Diamond/ClosedCuts.lean)
Verify this closure with `lake build QuantGrav CoelestisImports.Admissions.GR_38`.
The three catalogued declarations print only `propext`, `Classical.choice` and `Quot.sound`.
The files retain other upstream declarations to preserve their original module boundaries.
