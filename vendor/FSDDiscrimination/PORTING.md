# FSDDiscrimination

https://github.com/FSD-roedgaard/fsd-research/tree/0374dd45f23959222b0469d307cbab23ee851732, release v1.4.0. The selected original Lean code is under the upstream MIT grant in RIGHTS.md. Vendored module paths correspond to papers/discrimination-rank/formal/modules/ in that release. The exact ordinary closure of ProjectiveStability is seventeen modules, including the eleven-module YKL closure. It includes no Mathlib proof variants.

Compatibility edits for Lean and Mathlib 4.37.0-rc2 are recorded in atlas-v4.37.patch. The selected theorem header is unchanged. Actual compatibility fixer for these seven files is GPT-6.1 Sol medium.
- SpectralTransport.lean adds the relocated spectrum and complex-order imports and updates the unitary namespace.
- OperatorFrontier.lean updates the relocated real square-root import.
- OperationalFrontier.lean uses current matrix order, positive trace and CFC square-root identities.
- PGMFactorization.lean updates the PSD quadratic-form interface and CFC square-root identities.
- YKL.lean updates the unitary theorem namespace.
- Attainment.lean updates finite-sum continuity and the CFC square-root witness and unfolds kerMeasurement at the existing optimality step.
- OptimalContacts.lean updates the PSD square-root witness and its CFC laws.

The named audits of WordDecisions.attainedDual, Recovery.projectiveThreshold and MeasurementGeometry.optimalPOVM produced propext, Classical.choice and Quot.sound.
