# YangMillsSpectral porting record

https://github.com/saigyujikingyo-png/yang-mills-math-tools/releases/tag/physical-strip120-2026-12-15; commit `ef28dbe6e54c48acb3a530d656b5e7e2d7183989`; MIT.

Selected source `math_tools/lean/YMTools.lean` copied unchanged to `YMTools.lean`. Sole selected upstream module; only Lean core or existing Mathlib imports. Other declarations retained to preserve source module, not independently catalogued. No porting edits or local proof authorship.

A finite list of nonnegative rational excited spectral weights and a single vacuum of weight one. Their common second moment cubed is bounded by the square of the common first-moment trace times the fourth-moment trace. If every excited weight is at most one, the finite Gibbs purity is at most the vacuum probability. All moments use the same finite list. This selection proves finite rational spectral inequalities; no Wilson gauge construction, Yang-Mills mass gap, continuum or volume-uniform estimate is asserted. Human scientific review pending.
