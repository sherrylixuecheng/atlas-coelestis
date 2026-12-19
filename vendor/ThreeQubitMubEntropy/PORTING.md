# ThreeQubitMubEntropy

*Shannon Uncertainty for Nine Three-Qubit Bases*, pinned to the [public source commit `300226b72f1dd751a6dd82a73c43782b76aadf95`](https://github.com/huangliangmengdie/three-qubit-mub-entropy/tree/300226b72f1dd751a6dd82a73c43782b76aadf95). GitHub lists no release or tag for the project at selection. The upstream Lean toolchain is v4.36.0. The [pinned licence statement](https://github.com/huangliangmengdie/three-qubit-mub-entropy/blob/300226b72f1dd751a6dd82a73c43782b76aadf95/README.md) assigns MIT to Lean source code and CC BY 4.0 to the manuscript and research materials. This selection carries the upstream MIT LICENSE.

The selected declarations `Spread.orthonormal` and `Spread.unbiased` verify the inner products of the prescribed finite-field kets. They use the character and phase data in `Spread.System`. The standalone dimension bound in QI-64.1 has a separate source and proof. The dimension-eight specialization and Shannon uncertainty bounds remain outside the selected declarations.

`Spread.MUB` and its five transitive project dependencies are unchanged. Atlas Lean v4.37.0-rc2 builds the six modules. Both selected declarations use only `propext`, `Classical.choice` and `Quot.sound`.

- [`Proof/Spread/Walsh.lean`](https://github.com/huangliangmengdie/three-qubit-mub-entropy/blob/300226b72f1dd751a6dd82a73c43782b76aadf95/Proof/Spread/Walsh.lean)
- [`Proof/Spread/Pauli.lean`](https://github.com/huangliangmengdie/three-qubit-mub-entropy/blob/300226b72f1dd751a6dd82a73c43782b76aadf95/Proof/Spread/Pauli.lean)
- [`Proof/Spread/Variance.lean`](https://github.com/huangliangmengdie/three-qubit-mub-entropy/blob/300226b72f1dd751a6dd82a73c43782b76aadf95/Proof/Spread/Variance.lean)
- [`Proof/Spread/Charts.lean`](https://github.com/huangliangmengdie/three-qubit-mub-entropy/blob/300226b72f1dd751a6dd82a73c43782b76aadf95/Proof/Spread/Charts.lean)
- [`Proof/Spread/Born.lean`](https://github.com/huangliangmengdie/three-qubit-mub-entropy/blob/300226b72f1dd751a6dd82a73c43782b76aadf95/Proof/Spread/Born.lean)
- [`Proof/Spread/MUB.lean`](https://github.com/huangliangmengdie/three-qubit-mub-entropy/blob/300226b72f1dd751a6dd82a73c43782b76aadf95/Proof/Spread/MUB.lean)
