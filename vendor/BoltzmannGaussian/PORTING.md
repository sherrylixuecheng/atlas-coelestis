# BoltzmannGaussian

The selected 34-module closure comes from [boltzmann-gaussian-lean v0.1.0](https://github.com/xigxmmbc/boltzmann-gaussian-lean/tree/66724b8cf4309b88268433d360937f062f27c16b), licensed Apache-2.0. Upstream used Lean v4.32.0.

In [`BoltzmannGaussian/PositiveMeasureNeighborhood.lean`](BoltzmannGaussian/PositiveMeasureNeighborhood.lean), the proof now uses `apply eLpNorm_mono_ae aestronglyMeasurable_const`. Atlas Mathlib v4.37.0-rc2 requires the additional almost-everywhere strong measurability argument. The edit changes one tactic line and preserves the theorem statements and definitions. GPT-6.1 Sol medium made the compatibility edit.

The selected closure compiled on Atlas Lean v4.37.0-rc2. The kernel audit of `BoltzmannGaussian.paperAIntendedPreparedDatum_cutoffMildPositiveMeasureEndpoint` reported only `propext`, `Classical.choice` and `Quot.sound`.
