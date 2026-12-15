# NSKeyEstimate

The selected module comes from [ns-tether-key-estimate-refutation v1.0.2](https://github.com/BenFrohman/ns-tether-key-estimate-refutation/tree/ee1ba8fd9745f52a3e2464b72c47f5e97c3ba8a1), licensed Apache-2.0. Upstream used Lean v4.22.0. The upstream NOTICE and separate paper licence are retained.

In `KeyEstimateRefutation.lean`, a private proof of `Ici (0 : ℝ) \ {0} = Ioi 0` replaces the two uses of the removed Mathlib lemma `Ici_diff_left`. GPT-6.1 Sol medium made the proof compatibility edit. Five blank lines are removed before the selected field calculations to preserve their upstream declaration anchors. The selected theorem statements and definitions are unchanged.

The module compiled on Atlas Lean v4.37.0-rc2. The axiom audits report only `propext`, `Classical.choice` and `Quot.sound`.
