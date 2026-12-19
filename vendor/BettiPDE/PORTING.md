[PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/5667695a5658fd715b2b0066e961f33fe056b258) at `5667695a5658fd715b2b0066e961f33fe056b258`, Apache-2.0. The selection includes 200 dependency modules for EA-25 and three additional modules for FL-22. The 42 modules excepted in NOTICE are excluded. Compatibility ports by GPT-6.1 Sol medium.

- `PDE/Spaces/Sobolev/Approximation/Mollification/SobolevApproximation/Truncation.lean` — replace two direct uses of MemLp as a seminorm inequality by MemLp.eLpNorm_lt_top; statements unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Calculus/Pullback/FirstOrder/LocalizedPullback.lean` — convert finite-exponent bounds via memLp_iff_eLpNorm_of_ne_zero (Fact 1≤p) and the top-exponent bound via memLp_exponent_top; statements unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Calculus/Pullback/FirstOrder/PullbackBounds.lean` — upstream uses the old MemLp definition as an eLpNorm bound. Use memLp_iff_eLpNorm_of_isFiniteMeasure on the compact-restricted finite volume, preserving the permitted p=0 case; statement unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Calculus/Slicing/FirstOrder.lean` — convert the L1 mollification seminorm bound with memLp_iff_eLpNorm_of_ne_zero and use MemLp.eLpNorm_lt_top; statements unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Inequalities/Sobolev/FirstOrder/Global.lean` — use MemLp.eLpNorm_lt_top for derivative norm bounds. Add explicit p'≠0 hypothesis to internal general memLp_pStar_of_sobolevSpace, because Lean 4.37 MemLp at exponent zero requires finite support measure whereas the old norm condition did not. Its unique internal caller uses pStar under p<n and derives pStar≠0 from one_le_pStar, so exported embedding consumers and both selected Betti statements are unchanged. Convert finite norm result with memLp_iff_eLpNorm_of_ne_zero. GPT-6.1 Sol medium.


FL-22 imports `BurgersEquation.ColeHopf.coleHopfTransform_solvesViscousBurgersOn`.
The upstream Cole–Hopf module
`PDE/Hyperbolic/ConservationLaw/Burgers/ColeHopf.lean` requires two further modules:
`PDE/FDeriv/PartialDeriv/Regularity.lean` and `PDE/FDeriv/PartialDeriv/OpenSet.lean`.
All three are from the pin above, preserve the upstream Apache-2.0 licence
headers, and are outside the exceptions in NOTICE. The other imports are
already present in the PDEAtlas and SymLean slices.
