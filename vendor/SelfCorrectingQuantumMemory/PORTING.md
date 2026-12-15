# SelfCorrectingQuantumMemory import

[wang-xiangwen/Self-Correcting-Quantum-Memory](https://github.com/wang-xiangwen/Self-Correcting-Quantum-Memory/tree/c936dbe9e4480339d3e79e51a4b5600ce718849a), release `v1.0.0`, upstream Lean `v4.36.0`. Xiangwen Wang’s Lean source is MIT under the pinned `LICENSE.md`. Its referenced licence texts are preserved.

The selected declaration is `PaperA.FK.gibbs_marginal`. Only its module and the three required local dependencies were copied. Atlas maps the original `lean/` source root to this vendor directory.

- Upstream `lean/PaperA/FKLaw.lean` → local `PaperA/FKLaw.lean`. Copied unchanged.
- Upstream `lean/PaperA/FKClusters.lean` → local `PaperA/FKClusters.lean`. Copied unchanged.
- Upstream `lean/PaperA/FKCycleCount.lean` → local `PaperA/FKCycleCount.lean`. GPT-6.1 Sol medium replaced the two definitional `change` steps for the matrix and transpose with explicit `Matrix.finrank_range_mulVecLin` rewrites for Mathlib v4.37.0-rc2. The declaration statements are unchanged.
- Upstream `lean/PaperA/FKMarginal.lean` → local `PaperA/FKMarginal.lean`. Copied unchanged.

Finite labelled vertices and edges with specified endpoints. Sample the q=2 Fortuin–Kasteleyn occupied edge set, then a uniform binary cycle supported on that set. For a real edge penalty w_e, set p_e=2 exp(−w_e)/(1+exp(−w_e)). The edge-configuration marginal vanishes off the incidence kernel over F₂. On that kernel it is a configuration-independent prefactor times the product of exp(−w_e) over selected edges. The algebraic identity allows real penalties. Nonnegative penalties give admissible bond probabilities. CP-15 concerns the Potts partition sum. This selection gives a finite classical marginal and does not establish any quantum-memory threshold or lifetime. Human scientific review pending.
