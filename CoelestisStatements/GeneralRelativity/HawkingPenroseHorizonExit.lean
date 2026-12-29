import CoelestisStatements.GeneralRelativity.HawkingPenroseBoundaryAvoidance

/-!
# GR-14 · Last exit from a timelike development

For a compact horismos, the timelike development is closed under strong
causality. A timelike segment from that horismos to a point outside the
development has a last point in it. The last point is in the future
horizon defined by subtracting the chronological past of the development.
If it were chronologically before another development point, the
causal-to-timelike avoidance result would force later segment points
back into the development.

This supplies the last-exit step of Minguzzi, arXiv:1709.06494, Lemma 2.7.
It uses the original cones. Noncompactness of the horizon and its projection
along a complete timelike flow are separate steps.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold
open scoped Topology Manifold

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace.MetrizableSpace M]
  {C : ConeStructure I M}

/-- The future end of the timelike development, defined by excluding its chronological past. -/
def hawkingPenroseTimelikeHorizon (C : ConeStructure I M) (K : Set M) : Set M :=
  hawkingPenroseTimelikeFutureDevelopment C K \
    C.chronoPast (hawkingPenroseTimelikeFutureDevelopment C K)

/-- For a closed cut, its timelike horizon is closed and achronal. -/
theorem hawking_penrose_timelike_horizon_closed_achronal
    {K : Set M} (hK : IsClosed K) (hStrong : C.IsStronglyCausalOn Kᶜ) :
    IsClosed (hawkingPenroseTimelikeHorizon C K) ∧ C.IsAchronal (hawkingPenroseTimelikeHorizon C K) := by
  sorry

/-- A segment leaving the timelike development of a compact horismos
    has a last development point on its future horizon. -/
theorem hawking_penrose_last_exit_on_timelike_horizon
    [T2Space M] [SigmaCompactSpace M]
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsCompact S) (hE : IsCompact (C.horismosFuture S))
    {δ : ℝ → M} (hδ : C.IsTimelikeCurveOn δ (Icc 0 1))
    (hFrom : δ 0 ∈ C.horismosFuture S)
    (hTo : δ 1 ∉ hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)) :
    ∃ t ∈ Ico (0 : ℝ) 1, δ t ∈ hawkingPenroseTimelikeHorizon C (C.horismosFuture S) ∧
      ∀ u ∈ Ioc t 1, δ u ∉ hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S) := by
  sorry

/-- A future timelike orbit issued from the horismos stays in the timelike development
    exactly when its future half avoids the horizon. -/
theorem hawking_penrose_timelike_orbit_stays_iff_avoids_horizon
    [T2Space M] [SigmaCompactSpace M]
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsCompact S) (hE : IsCompact (C.horismosFuture S))
    {γ : ℝ → M} (hγ : C.IsTimelikeCurveOn γ (Ici 0))
    (hFrom : γ 0 ∈ C.horismosFuture S) :
    MapsTo γ (Ici 0) (hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)) ↔
      ∀ t ∈ Ici (0 : ℝ), γ t ∉ hawkingPenroseTimelikeHorizon C (C.horismosFuture S) := by
  sorry

end Coelestis.GeneralRelativity
