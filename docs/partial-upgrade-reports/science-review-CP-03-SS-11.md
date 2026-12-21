# Scientific pre-review: CP-03 and SS-11

Date: 2026-12-22

This is a read-only scientific audit. It does not change catalogue status,
proposition IDs, Lean files, proof-queue claims, or generated snapshots.

## CP-03: source and threshold

The admitted declaration is
`MeasureTheory.GibbsMeasure.PeierlsSharp.exists_two_shiftInvariant_gibbs_sharp`
from the pinned Apache-2.0 `GibbsMeasure` source (commit
`0be14fa913f7bbf29b27d72b104148430bb6e70d`). Its hypotheses are explicit:
Bool spins on `Fin 2 → ℤ`, unit ferromagnetic coupling, zero external field,
and `Real.log 9 ≤ 2 * β` (equivalently `β ≥ log 3`). The conclusion is the
existence of two distinct shift-invariant Gibbs probability measures exchanged
by spin flip, with strict opposite one-site biases. This is a sufficient
Peierls low-temperature phase-coexistence result.

The threshold is not the exact square-lattice critical inverse temperature
(`(1/2) log(1+sqrt 2)` for unit coupling). The source file documents that the
`log 3` threshold comes from Georgii's sharpened contour count
`ℓ · 3^(ℓ-1)`; the older local Peierls implementation has a much weaker
`8 log 2` threshold. Therefore CP-03 must not claim the exact critical point,
the full statement for every beta above it, Onsager's solution, Yang's
magnetization formula, or uniqueness of the plus/minus phases beyond the
displayed existence and bias conclusion.

The catalogue references Peierls (1936) and Griffiths (1964). These are
historical/source references for the Peierls spontaneous-magnetization
argument, while the admitted Lean theorem is the pinned `GibbsMeasure`
formalization of the sharpened Georgii theorem. The metadata should not be
read as saying that either historical paper proves the exact Lean threshold
or that Griffiths supplies the upstream declaration. Human scientific review
and sandboxed comparator verification remain pending.

## SS-11: fourteen-type boundary

The frozen target is classification of full-rank lattices in `R^3` into seven
lattice systems and fourteen Bravais types. Existing local results are useful
but do not close that theorem:

* SS-31 proves Selling reduction to an obtuse rank-three superbase and its
  span/termination lemmas.
* SS-18, SS-19, SS-28, SS-34 and SS-35 prove selected finite-coordinate
  orthorhombic, tetragonal/cubic, rhombohedral/hexagonal and monoclinic
  centering cases; SS-41 and SS-11.3 assemble explicitly scoped coordinate
  cases.
* No declaration classifies the 24 three-dimensional Delaunay/Voronoi sorts,
  classifies all reduced superbases, proves exhaustion/non-duplication of all
  fourteen types, or identifies the resulting coordinate holohedries with the
  full lattice point group.

SS-44 is a planar (`R^2`) Selling/conorm classification and cannot be used as
 the missing three-dimensional step without a new argument. Thus SS-11 should
 remain `proved-partial`; the existing scope-closed children do not justify a
 claim that all fourteen Bravais lattices have been classified. The audit also
 does not support widening the claim to 230 space groups, uniqueness of
 conventional cells, or arbitrary dimensions.

## Decision

Retain CP-03 as a narrow imported sufficient-threshold phase-coexistence
result, and retain SS-11 as `proved-partial`. No catalogue or proof-queue
promotion is justified by this review.
