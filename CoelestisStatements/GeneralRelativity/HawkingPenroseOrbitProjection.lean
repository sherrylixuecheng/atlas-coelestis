import CoelestisStatements.GeneralRelativity.HawkingPenroseHorizonExit
import CoelestisStatements.GeneralRelativity.HawkingPenroseRayParameters
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection

/-!
# GR-14 · Relative orbit projection for the horismos and horizon

A maximal timelike flow has a continuous hitting time on any set of
starting points whose orbits meet the same achronal section. This adapts
the vendored bracketing proof for all starting points to the subtype of
starting points that actually meet the section. Two achronal sections
met by the same orbits are thereby homeomorphic.

A noncompact horizon cannot meet every orbit of its compact horismos
if its orbits hit the horismos to the past. Reparametrizing each maximal
past interval proves these hits using the half-line definition of future
development. The resulting horizon-avoiding orbit stays in the timelike
development and is future inextendible on its maximal future parameter
interval. Horizon noncompactness is explicit.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. The relative bracketing adapts
`ConeStructure.IsAchronal.continuous_of_forall_mem` from Projection.lean.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {C : ConeStructure I M} {v : (x : M) → TangentSpace I x}

local notation "flow" => maximalIntegralCurve v
local notation "dom" => maximalIntegralCurveDomain v

/-- Restrict the starting points of the vendor bracketing argument to an arbitrary subtype. -/
theorem hawking_penrose_continuous_relative_hitting_time
    (hv : CMDiff 1 (T% v)) (hb : Manifold.IsTangentToBoundary v)
    (hTimelike : ∀ x, v x ∈ C.timelike.cone x)
    {A B : Set M} (hA : C.IsAchronal A) {τ : B → ℝ}
    (hτ : ∀ x : B, τ x ∈ dom x ∧ flow x (τ x) ∈ A) :
    Continuous τ ∧ Continuous (fun x : B ↦ flow x (τ x)) := by
  sorry

/-- Achronal sections intersected by the same maximal timelike orbits are homeomorphic.
    Both maps take a point to the hit of the other section on its own orbit. -/
theorem hawking_penrose_homeomorph_achronal_orbit_sections
    (hv : CMDiff 1 (T% v)) (hb : Manifold.IsTangentToBoundary v)
    (hTimelike : ∀ x, v x ∈ C.timelike.cone x)
    {A B : Set M} (hA : C.IsAchronal A) (hB : C.IsAchronal B)
    (hAB : ∀ x ∈ A, ∃ t ∈ dom x, flow x t ∈ B)
    (hBA : ∀ y ∈ B, ∃ t ∈ dom y, flow y t ∈ A) :
    ∃ e : A ≃ₜ B,
      (∀ x : A, ∃ t ∈ dom x, flow x t = e x) ∧
      (∀ y : B, ∃ t ∈ dom y, flow y t = e.symm y) := by
  sorry

variable [FiniteDimensional ℝ E] [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]

/-- If the trapped horizon is empty or noncompact, a horismos orbit stays in the timelike
    development on its maximal future domain without a future endpoint. -/
theorem hawking_penrose_horismos_orbit_avoiding_horizon
    (hv : CMDiff 1 (T% v)) (hb : Manifold.IsTangentToBoundary v)
    (hTimelike : ∀ x, v x ∈ C.timelike.cone x)
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsCompact S)
    (hE : IsCompact (C.horismosFuture S)) (hEne : (C.horismosFuture S).Nonempty)
    (hHorizon : hawkingPenroseTimelikeHorizon C (C.horismosFuture S) = ∅ ∨
      ¬ IsCompact (hawkingPenroseTimelikeHorizon C (C.horismosFuture S))) :
    ∃ p ∈ C.horismosFuture S, C.IsTimelikeCurveOn (flow p) (dom p ∩ Ici 0) ∧
      IsFutureInextendibleOn (flow p) (dom p ∩ Ici 0) ∧
      MapsTo (flow p) (dom p ∩ Ici 0)
        (hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)) := by
  sorry

end Coelestis.GeneralRelativity
