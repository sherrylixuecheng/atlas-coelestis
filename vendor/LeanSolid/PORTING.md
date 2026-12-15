### EA-25 · LeanSolid

[LeanSolid](https://github.com/AI4Solid/LeanSolid/tree/efff140a1685327e0e160a9e72dc2e30692720c3), Apache-2.0, upstream v4.36.0. Unchanged files, no porting edits.

Bounded open C1 graph bodies in dimension m+1: constructs the geometric trace and derives the full weak equations from Cauchy states, then proves reciprocal total body and surface work with essentially bounded major-symmetric stiffness. Includes the supplied-trace weak precursor separately. No positive definiteness, displacement existence or uniqueness is asserted. Human scientific review pending.

The selected 44 files include the adapter and its [NOTICE](Adapters/PDEAtlas/NOTICE).
[BoundaryIntegration.md](https://github.com/AI4Solid/LeanSolid/blob/efff140a1685327e0e160a9e72dc2e30692720c3/docs/BoundaryIntegration.md)
identifies the [PDEAtlas](../BettiPDE/PORTING.md) and [SymLean](../BettiCAS/PORTING.md)
revisions. The two dependencies serve EA-25 only. The auxiliary Sobolev result now requires
a nonzero target exponent, discharged by its sole caller. Neither Betti statement changes.
