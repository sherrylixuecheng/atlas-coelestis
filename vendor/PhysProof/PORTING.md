# PhysProof import

[mischa-thisness/PhysProof](https://github.com/mischa-thisness/PhysProof/tree/a79b445f052357aafcf5fd98001ae24ca32c2236), CC0-1.0, release [`v0.4.0`](https://github.com/mischa-thisness/PhysProof/releases/tag/v0.4.0), upstream Lean `v4.36.0-rc2`.

Lean files were copied byte for byte. The selected declaration module is `PhysProof.Foundations.InformationThermodynamics.LandauerErasure`. Other copied Lean modules form its transitive header dependency closure.

- `PhysProof/Util/AssertPureKernel.lean` → `PhysProof/Util/AssertPureKernel.lean`
- `PhysProof/Foundations/InformationTheory/ShannonEntropy.lean` → `PhysProof/Foundations/InformationTheory/ShannonEntropy.lean`
- `PhysProof/Foundations/InformationTheory/CrossEntropyKL.lean` → `PhysProof/Foundations/InformationTheory/CrossEntropyKL.lean`
- `PhysProof/Foundations/InformationTheory/JointDistribution.lean` → `PhysProof/Foundations/InformationTheory/JointDistribution.lean`
- `PhysProof/Foundations/InformationTheory/BayesMixture.lean` → `PhysProof/Foundations/InformationTheory/BayesMixture.lean`
- `PhysProof/Foundations/InformationThermodynamics/CanonicalFeedback.lean` → `PhysProof/Foundations/InformationThermodynamics/CanonicalFeedback.lean`
- `PhysProof/Foundations/InformationThermodynamics/LandauerErasure.lean` → `PhysProof/Foundations/InformationThermodynamics/LandauerErasure.lean`

The exact classical identity splits βQ into the finite system's entropy decrease, final mutual information, and the relative entropy of the final bath state to its initial Gibbs state. The initially uncorrelated system and nonempty finite Gibbs bath evolve by a joint bijection. For a full-support bit in this model, the final error stays positive and exact erasure is impossible. Both statements allow arbitrary real β. The existing classical heat bound is already covered by NE-13.4. Human scientific review pending.

The pinned NOTICE assigns original files to CC0 despite Apache header boilerplate. None of the enumerated third-party exceptions is in this closure. Original headers, the notice and both licence texts are retained. landauer_heat_bound stays unindexed as overlapping with NE-13.4.
