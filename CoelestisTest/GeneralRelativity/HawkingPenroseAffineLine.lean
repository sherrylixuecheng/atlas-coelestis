import Coelestis.GeneralRelativity.HawkingPenroseAffineLine

/-!
# GR-14 · Affine clocks reach both sides of the origin

A specialization checks that any achronal causal line covered by the
theorem passes through the affine parameters minus one, zero, and one
in the correct order.
-/

set_option autoImplicit false

open Bundle Set Manifold
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff

namespace Coelestis.GeneralRelativity.Test

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

example (hcov : cov.IsPseudoLeviCivitaConnection) (hCausal : o.coneStructure.IsCausal)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ o.coneStructure.cone v.proj →
      cov.geodesicDomain v = univ)
    {γ : ℝ → M} (hγ : o.coneStructure.IsCausalCurveOn γ univ)
    (hPast : IsPastInextendibleOn γ univ) (hFuture : IsFutureInextendibleOn γ univ)
    (hAchronal : ∀ s t, ¬ o.coneStructure.ChronoLT (γ s) (γ t)) :
    ∃ (v : TangentBundle I M) (s t : ℝ), s < 0 ∧ 0 < t ∧
      γ s = cov.maximalGeodesic v (-1) ∧ γ 0 = cov.maximalGeodesic v 0 ∧
      γ t = cov.maximalGeodesic v 1 := by
  obtain ⟨v, clock, _, _, _, hMono, hSurj, h₀, heq⟩ :=
    hawking_penrose_affine_of_achronal_causal_line o hcov hCausal hComplete hγ hPast hFuture hAchronal
  obtain ⟨s, hs⟩ := hSurj (-1)
  obtain ⟨t, ht⟩ := hSurj 1
  refine ⟨v, s, t, hMono.lt_iff_lt.mp ?_, hMono.lt_iff_lt.mp ?_, ?_, ?_, ?_⟩
  · rw [hs, h₀]
    norm_num
  · rw [ht, h₀]
    norm_num
  · simpa only [hs] using heq s
  · simpa only [h₀] using heq 0
  · simpa only [ht] using heq t

end Coelestis.GeneralRelativity.Test
