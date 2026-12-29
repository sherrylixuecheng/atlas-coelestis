import CoelestisStatements.GeneralRelativity.HawkingPenroseOrbitProjection
import CoelestisStatements.GeneralRelativity.HawkingPenroseSourceCore

/-!
# GR-14 · Noncompactness of the nonempty timelike horizon

If the horizon of a compact future horismos were compact, cover it by
finitely many neighborhoods whose causal intervals stay in larger compact
neighborhoods. From a point just after the horizon, an avoiding past
timelike ray leaves the corresponding compact neighborhood. A timelike
segment from the horismos to that earlier point has a last development
point on the horizon, where the construction repeats. Two visits to the
same cover member then enclose a point outside its compact neighborhood,
contradicting strong causality.

This is the finite-cover argument of Minguzzi, arXiv:1709.06494,
Lemma 2.7, using the timelike development and the original cones. The
compact source reduction, chronological boundary avoidance and last-exit
results supply the inputs. The statement uses no complete timelike flow
or ambient closedness of the causal relation.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
  {C : ConeStructure I M}

/-- The nonempty timelike horizon of a compact future horismos is noncompact under strong
    causality and local chronological access. -/
theorem hawking_penrose_not_isCompact_nonempty_timelike_horizon
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocalFuture : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hLocalPast : ∀ x, (C.chronoPast {x}).Nonempty)
    {S : Set M} (hS : IsCompact S) (hSNonempty : S.Nonempty)
    (hE : IsCompact (C.horismosFuture S))
    (hHorizon : (hawkingPenroseTimelikeHorizon C (C.horismosFuture S)).Nonempty) :
    ¬ IsCompact (hawkingPenroseTimelikeHorizon C (C.horismosFuture S)) := by
  sorry

/-- A compact future horismos supplies a future-inextendible maximal timelike orbit
    staying in its timelike development. -/
theorem hawking_penrose_horismos_orbit_in_timelike_development
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (T% v)) (hb : Manifold.IsTangentToBoundary v)
    (hTimelike : ∀ x, v x ∈ C.timelike.cone x)
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocalFuture : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hLocalPast : ∀ x, (C.chronoPast {x}).Nonempty)
    {S : Set M} (hS : IsCompact S) (hSNonempty : S.Nonempty)
    (hE : IsCompact (C.horismosFuture S)) :
    ∃ p ∈ C.horismosFuture S,
      let γ := maximalIntegralCurve v p
      let d := maximalIntegralCurveDomain v p ∩ Ici 0
      C.IsTimelikeCurveOn γ d ∧ IsFutureInextendibleOn γ d ∧
        MapsTo γ d (hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)) := by
  sorry

end Coelestis.GeneralRelativity
