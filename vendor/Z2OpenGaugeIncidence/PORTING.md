# Closed-loop and boundary certificates for two open Z2 lattice patches

[lluiseriksson/z2-lgt-petz-wilson-benchmarks-v2 v1.0.0](https://github.com/lluiseriksson/z2-lgt-petz-wilson-benchmarks-v2/tree/f868891ba3b9b09abac8f2627b6c9cade63cef88), MIT, upstream Lean v4.36.0. Finite F₂ incidence model on two open Z₂ lattice patches with four plaquettes each, so sixteen plaquette assignments: the 2×2 patch (twelve links, nine vertices) and the 4×1 open ladder (thirteen links, ten vertices). The link mask of an assignment is the XOR of the boundaries of the chosen plaquettes. On both patches every one of the sixteen link masks has even parity at every vertex star, so it satisfies the Z₂ Gauss law, and distinct plaquette assignments give distinct link masks. On the 2×2 patch, choosing all four plaquettes cancels the four interior links and leaves exactly the eight outer perimeter links. The proofs do not construct Wilson expectations, recoverability, a string tension, or a general cycle-space isomorphism. Human scientific review pending.

The Lean sources and licence text are unchanged. The named declarations passed compilation and the standard-axiom check in the pinned Atlas environment.

- [Z2LgtPetzWilsonV2.lean](https://github.com/lluiseriksson/z2-lgt-petz-wilson-benchmarks-v2/blob/f868891ba3b9b09abac8f2627b6c9cade63cef88/lean/Z2LgtPetzWilsonV2.lean)
