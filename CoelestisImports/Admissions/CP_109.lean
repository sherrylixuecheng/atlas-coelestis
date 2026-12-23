import GibbsMeasure.Model.GaussianHarmonicCrystalLowDim

/-!
# CP-109 · Existence of Gibbs measures for the harmonic crystal iff d ≥ 3

This admission exposes the pinned GibbsMeasure treatment of Georgii's Example (13.43): the
nearest-neighbour harmonic crystal on `ℤ^d` (zero field) has a Gibbs probability measure if and
only if `d ≥ 3`; for `d ≤ 2` there is none for any constant field; for `d ≥ 3` the extreme Gibbs
measures are uncountable; uniform spin shifts are a symmetry of the specification. The module
`GaussianHarmonicCrystalLowDim` publicly imports `GaussianHomogeneousExtreme`, which in turn
imports `GaussianHomogeneous`, so every mapped declaration is in this closure. Georgii's
Theorem (13.36) and Corollary (13.41) for general homogeneous couplings are not mapped here.
-/
