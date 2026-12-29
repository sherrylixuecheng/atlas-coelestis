import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.LimitCurve

/-!
# GR-14 · Chronological-minimal reduction of a compact source

A compact source can be replaced by its points with no chronological
predecessor in the source. In strong causality a descending chronological
chain in a compact set converges if it has a cluster point. Local causal
path compactness relates the limit to the chain, and choosing each step
to cover at least half the supremal distance to a predecessor forces the
limit to be chronological-minimal. The source and the reduced achronal
set then have equal causal futures, chronological futures, and horismos.

This is the compact-source reduction of Minguzzi, arXiv:1709.06494,
Proposition 2.29. Local compactness of limiting paths is used inside a
single neighborhood. Ambient causal closedness and global hyperbolicity
are unnecessary.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold
open scoped Topology Manifold

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] [TopologicalSpace.MetrizableSpace M]
  {C : ConeStructure I M}

/-- Reduce a nonempty compact source to its compact achronal
    chronological-minimal subset while preserving both futures and their difference. -/
theorem hawking_penrose_compact_source_chronological_core
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M)) (hChronology : C.IsChronological)
    {S : Set M} (hS : IsCompact S) (hNonempty : S.Nonempty) :
    let A := S \ C.chronoFuture S
    IsCompact A ∧ A.Nonempty ∧ C.IsAchronal A ∧
      C.causalFuture A = C.causalFuture S ∧
      C.chronoFuture A = C.chronoFuture S ∧ C.horismosFuture A = C.horismosFuture S := by
  sorry

end Coelestis.GeneralRelativity
