import Coelestis.GeneralRelativity.HawkingPenrosePointCompactHorismosAssembly

set_option autoImplicit false

open Set Manifold Bundle
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Topology Manifold ContDiff

namespace Coelestis.GeneralRelativity.Test

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)

example (p : M) : (0 : TangentSpace I p) ∉ hawkingPenrosePointNullDirections o p := by
  intro h
  have hn : ‖(0 : E)‖ = 1 := h.1
  simp at hn

end Coelestis.GeneralRelativity.Test
