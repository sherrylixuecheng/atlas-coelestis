# YangMillsLatticeStrongCoupling import

[javadnoorb/yang-mills-lean](https://github.com/javadnoorb/yang-mills-lean/tree/9bc1ca18f0670d6d80c020e516c65c34e156b1af), Apache-2.0, release `v6-controls`, upstream Lean `v4.32.0`.

StrongSpec.lean uses RingHom.id ℂ for the Mathlib semilinear MultilinearMap API, restoring the original ℂ-linear map type. Fixer GPT-6.2 Sol medium.
StrongCoupling.lean and Clustering.lean use the current Finset.prod_le_prod₀ name for monotonicity of products with nonnegative factors. Source hypotheses and conclusions are unchanged.
Clustering.lean places its proof-internal namespace under YangMills.Strong.ClusteringProof to avoid duplicate declarations (including Attached and plaqGraph) when imported alongside AreaLaw.lean. LatticeGap.lean opens that namespace for its proof; the public strongCouplingClustering declaration name and type are preserved.
YMStrongGap.lean qualifies the five moved geometry helpers to retain the same plaquette reduction and public theorem type after namespacing. Retained source licences and notices: `LICENSE`, `NOTICE`, `CITATION.cff`.

Use the Wilson measure on periodic four-dimensional lattice tori at fixed lattice spacing. The area law at small nonnegative inverse coupling β assumes a normalized left-invariant Haar link measure and a nontrivially acting scalar centre, with both doubled rectangle side lengths fitting the torus. Clustering applies to bounded measurable finite-link observables with separated supports and an arbitrary probability single-link law. In particular, Haar plaquette-trace correlations have exponential distance decay. Claims concern fixed-spacing strong coupling and do not establish a transferred spectral gap or continuum existence. Human scientific review pending.
