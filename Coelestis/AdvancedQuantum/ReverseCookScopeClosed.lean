import Coelestis.AdvancedQuantum.ReverseCookGenerator

/-!
# QA-15 · Short-range wave-limit completeness on a supplied scattering sector

This is the deliberately scoped Cook result.  The free and interacting families are
isometric equivalences, their forward comparison has a strong limit, and on a dense
class the interaction term obeys an integrable power tail `t^(-p)` with `p > 1`.
The conclusion is range completeness for the supplied sector.  No assertion is made
about existence of Schrödinger wave operators, identification with an absolutely
continuous subspace, resolvent boundary values, or absence of singular spectrum.
-/
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AdvancedQuantum

 theorem qa15_short_range_wave_limit_complete {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    (T U : ℝ → E ≃ₗᵢ[ℂ] E) (H₀ V : E →L[ℂ] E)
    (W : E →ₗᵢ[ℂ] E)
    (hT : ∀ t, HasDerivAt (fun s => (T s).toContinuousLinearEquiv.toContinuousLinearMap)
      ((T t).toContinuousLinearEquiv.toContinuousLinearMap.comp H₀) t)
    (hU : ∀ y t, HasDerivAt (fun s => U s y) (-((H₀ + V) (U t y))) t)
    (hForward : ∀ y, Tendsto (fun t => reverseCookComparison T U t y) atTop (𝓝 (W y)))
    {D S : Set E} (hRange : Set.range W ⊆ S) (hDense : S ⊆ closure D)
    (hDecay : ∀ y ∈ D, ∃ C p : ℝ, 1 < p ∧
      ∀ t > 1, ‖V (U t y)‖ ≤ C * t ^ (-p)) :
    Set.range W = S := by
  exact reverseCook_complete_of_interaction_decay T U H₀ V W hT hU hForward hRange hDense hDecay
end Coelestis.AdvancedQuantum
