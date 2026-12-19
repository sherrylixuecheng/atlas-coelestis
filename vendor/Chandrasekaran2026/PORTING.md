# Chandrasekaran2026 selection

[OpenPhysicsForum's fixed public commit](https://github.com/OpenPhysicsForum/null-cone-QG/tree/d50fdc9b58dd3040a1ef5cff1e637ea67705b3d5) uses Lean v4.36.0. The five retained files are covered by the upstream [Apache-2.0 licence](LICENSE), and retain their headers. The selected declarations are attributed upstream to Sabrina Pasterski and formalize conditional arguments motivated by [Chandrasekaran's preprint](https://arxiv.org/abs/2611.34924v1).

- [Chandrasekaran2026/CausalDiamond/FiniteDimension/ExchangeTrace.lean](https://github.com/OpenPhysicsForum/null-cone-QG/blob/d50fdc9b58dd3040a1ef5cff1e637ea67705b3d5/Chandrasekaran2026/CausalDiamond/FiniteDimension/ExchangeTrace.lean)
- [Chandrasekaran2026/ForMathlib/HilbertBasis/Sums.lean](https://github.com/OpenPhysicsForum/null-cone-QG/blob/d50fdc9b58dd3040a1ef5cff1e637ea67705b3d5/Chandrasekaran2026/ForMathlib/HilbertBasis/Sums.lean)
- [Chandrasekaran2026/ForMathlib/OccupationNumbers.lean](https://github.com/OpenPhysicsForum/null-cone-QG/blob/d50fdc9b58dd3040a1ef5cff1e637ea67705b3d5/Chandrasekaran2026/ForMathlib/OccupationNumbers.lean)
- [Chandrasekaran2026/ForMathlib/ProbabilisticTheory/TraceClassBounds.lean](https://github.com/OpenPhysicsForum/null-cone-QG/blob/d50fdc9b58dd3040a1ef5cff1e637ea67705b3d5/Chandrasekaran2026/ForMathlib/ProbabilisticTheory/TraceClassBounds.lean)
- [Chandrasekaran2026/CausalDiamond/FiniteDimension/Basic.lean](https://github.com/OpenPhysicsForum/null-cone-QG/blob/d50fdc9b58dd3040a1ef5cff1e637ea67705b3d5/Chandrasekaran2026/CausalDiamond/FiniteDimension/Basic.lean)

Atlas uses Lean and Mathlib v4.37.0-rc2. In `Chandrasekaran2026/ForMathlib/HilbertBasis/Sums.lean` the duplicate local declaration `HilbertBasis.hasSum_norm_inner_sq` was removed. Mathlib now supplies the Parseval statement for a general scalar field, which is used here over ℂ. The selected theorem statements and proofs are byte-for-byte unchanged.

The integration uses Atlas's existing [Physlib port](../physlib/PORTING.md) based on `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2`. The original OpenPhysicsForum Lake manifest pins Physlib `a57699dbfd5499a86eca4e232133da030e151d58`. The selected closure and axiom queries were verified against the Atlas port. The general trace-class wrappers in `Basic.lean` remain as part of that source module and are outside the catalogue selection. The GNS challenge is outside the selection.

Run `lake build Chandrasekaran2026 CoelestisImports.Admissions.GR_40`. The three catalogued declarations use only `propext`, `Classical.choice` and `Quot.sound`.
