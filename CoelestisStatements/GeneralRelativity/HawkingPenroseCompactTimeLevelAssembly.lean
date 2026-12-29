import CoelestisStatements.GeneralRelativity.HawkingPenroseCompactLevel
import CoelestisStatements.GeneralRelativity.HawkingPenroseConstrainedWindowAssembly
import CoelestisStatements.GeneralRelativity.HawkingPenroseAffineLine
import CoelestisStatements.GeneralRelativity.HawkingPenroseGenericTensor

/-!
# GR-45 · Geodesic incompleteness from a compact time level

Let a continuous real-valued coordinate have a compact zero level. Suppose
a continuous chronologically ordered axis realizes every value of the
coordinate. On a boundaryless, metrizable, sigma-compact C³ manifold with
a C² Lorentzian metric, chronology, causal Ricci convergence and the
classical generic tensor condition then imply the existence of a
future-directed causal initial vector whose maximal affine geodesic is
incomplete.

If all future-directed causal initial vectors were complete, focusing
would upgrade chronology to strong causality. The compact time level
would separate escaping endpoints, and compactly constrained maximizers
would yield a two-sided ambient maximizing causal line. Affine rigidity
and intrinsic causal focusing exclude that complete line.

Vendor geometry comes from or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold Bundle
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Topology Manifold ContDiff

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
  (o : TimeOrientation I M)

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "cones" => TimeOrientation.coneStructure o

/-- A compact zero level of a continuous coordinate on a chronologically
    ordered, normalized axis forces actual causal geodesic incompleteness
    under chronology, convergence and the classical generic condition. -/
theorem hawking_penrose_incomplete_of_lorentzian_compact_time_level
    {time : M → ℝ} (hTime : Continuous time)
    (axis : ℝ → M) (hAxis : Continuous axis) (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → (cones).ChronoLT (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0}))
    (hChronology : (cones).IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           let k := (velocity I γ t).2
           hawkingPenroseGenericTensor (hawkingPenroseTidalPairing Dg (γ t) k) k ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  sorry

end Coelestis.GeneralRelativity
