# YeeAxialBenchmark import

[tomzhu0225/vlasov-maxwell-pic-benchmark](https://github.com/tomzhu0225/vlasov-maxwell-pic-benchmark/tree/df84b392f55dca98356b462950b86ed63e90e27b), MIT selected Lean source, release `v2.0.3`, upstream Lean `v4.34.1`.

Upstream `lean/YeeAxial.lean` maps to local `YeeAxial.lean`. The selected file and original root licence were copied unchanged. Atlas reuses its Mathlib dependency.

Electric and magnetic fields are real functions on the unbounded integer cubic grid. For fixed real r, the step adds r times the forward curl of B to E, then subtracts r times the backward curl of the new E from B. Initially vanishing backward magnetic divergence, axial magnetic component, and axial backward electric curl remain zero at every natural step. The backward curl of an axial potential with E=0 gives compatible initial data. EL-37 treats a different current/charge update. Stability, numerical convergence, finite boundaries, and particle dynamics lie outside the selection. Human scientific review pending.
