# EfronSteinPolymerB6

[Author tag v1.0.0](https://github.com/lluiseriksson/efron-stein-polymer-influence-b6-v2/tree/v1.0.0), peeled to [49d31c6dd3360c6f69f5710204d8b4cde6742e2e](https://github.com/lluiseriksson/efron-stein-polymer-influence-b6-v2/tree/49d31c6dd3360c6f69f5710204d8b4cde6742e2e). Upstream Lean v4.36.0. Code licence MIT. See the [pinned citation metadata](https://github.com/lluiseriksson/efron-stein-polymer-influence-b6-v2/blob/49d31c6dd3360c6f69f5710204d8b4cde6742e2e/CITATION.cff) and the [author manuscript record](https://airr.science/papers/ARR-2026-6TNWJANDFS91097E/). The repository publishes this pin as a tag.

The 16 configurations have four binary links, weight (1 + u·s₁s₂s₃s₄)/16, and coefficients in the upstream bundled ordered field. The selected results compute the variance and sum of averaged single-link conditional variances for one link, a coupled one-link and three-link observable, and the plaquette loop. The selection is confined to this plaquette and these observables. Human scientific review pending.

- [lean/OrderedFieldAndProb.lean](https://github.com/lluiseriksson/efron-stein-polymer-influence-b6-v2/blob/49d31c6dd3360c6f69f5710204d8b4cde6742e2e/lean/OrderedFieldAndProb.lean)
- [lean/ProductEfronStein.lean](https://github.com/lluiseriksson/efron-stein-polymer-influence-b6-v2/blob/49d31c6dd3360c6f69f5710204d8b4cde6742e2e/lean/ProductEfronStein.lean)
- [lean/PolymerClusterInfluence.lean](https://github.com/lluiseriksson/efron-stein-polymer-influence-b6-v2/blob/49d31c6dd3360c6f69f5710204d8b4cde6742e2e/lean/PolymerClusterInfluence.lean)
- [lean/ConditionalB6Closure.lean](https://github.com/lluiseriksson/efron-stein-polymer-influence-b6-v2/blob/49d31c6dd3360c6f69f5710204d8b4cde6742e2e/lean/ConditionalB6Closure.lean)
- [lean/SharpObstructionsAndGauge.lean](https://github.com/lluiseriksson/efron-stein-polymer-influence-b6-v2/blob/49d31c6dd3360c6f69f5710204d8b4cde6742e2e/lean/SharpObstructionsAndGauge.lean)

The five Lean files are unchanged. SharpObstructionsAndGauge is the selected module and has four transitive dependencies shown above. CP-32.2 and CP-32.3 also select two two-spin Ising theorems from ConditionalB6Closure. The closure retains other declarations in those files. LICENSES.json records the MIT scope for Lean and separate terms for the manuscript. The source notice and CITATION.cff are preserved.
