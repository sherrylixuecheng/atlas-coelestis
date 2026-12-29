import CoelestisStatements.GeneralRelativity.HawkingPenroseDevelopment
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Cauchy

/-!
# GR-14 · Timelike avoidance of the chronological boundary

A past-inextendible causal ray in the closure of a chronological future can
be approached at escaping samples by a timelike chain on the interior side.
Each step uses causal push-up and the local accumulation of chronological
futures. The chain gives a past-inextendible timelike ray to any point
timelike to the future of the original ray's endpoint.

It follows that the timelike developments of a compact source's future
horismos and chronological frontier coincide on its chronological future.
The same cone structure is used throughout. This is the boundary-avoidance
step of Minguzzi, arXiv:1709.06494, Lemma 2.7. The existence of an orbit
remaining in the eventual causal development still requires the horizon
argument.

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

/-- Push a past-inextendible causal ray on the closure side into the open chronological future,
    keeping a prescribed timelike future endpoint. -/
theorem hawking_penrose_timelike_past_inside_chronoFuture
    (hPlain : C.IsCausallyPlain) (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} {ζ : ℝ → M} (hζ : C.IsCausalCurveOn ζ (Iic 0))
    (hInext : IsPastInextendibleOn ζ (Iic 0))
    (hClosure : MapsTo ζ (Iic 0) (closure (C.chronoFuture S)))
    {q : M} (hEnd : C.ChronoLT (ζ 0) q) :
    ∃ η : ℝ → M, η 0 = q ∧ C.IsTimelikeCurveOn η (Iic 0) ∧
      IsPastInextendibleOn η (Iic 0) ∧ MapsTo η (Iic 0) (C.chronoFuture S) := by
  sorry

/-- For points in the chronological future of a compact source, the horismos and the
    chronological frontier have the same timelike future development. -/
theorem hawking_penrose_timelike_development_horismos_iff_frontier
    [T2Space M] [SigmaCompactSpace M]
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsCompact S) {q : M} (hQ : q ∈ C.chronoFuture S) :
    q ∈ hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S) ↔
      q ∈ hawkingPenroseTimelikeFutureDevelopment C (frontier (C.chronoFuture S)) := by
  sorry

/-- A point in the chronological future of the source that is timelike before the horismos's
    timelike development lies in the causal development of the horismos. -/
theorem hawking_penrose_causal_development_before_timelike_development
    [T2Space M] [SigmaCompactSpace M]
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsCompact S)
    {p q : M} (hP : p ∈ C.chronoFuture S) (hOrder : C.ChronoLT p q)
    (hQ : q ∈ hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)) :
    p ∈ hawkingPenroseFutureDevelopment C (C.horismosFuture S) := by
  sorry

end Coelestis.GeneralRelativity
