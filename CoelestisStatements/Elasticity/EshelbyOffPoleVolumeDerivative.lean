import LiebThirring.Analysis.FundamentalSolutionIntegrability

/-!
# EA-14 · Differentiation of the off-pole part of a volume potential

For a compact source region separated from the evaluation point, a
continuous off-pole scalar kernel and its continuous directional
derivative can be integrated before or after differentiation.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory Set

namespace Coelestis.Elasticity

/-- Differentiate a directional kernel integral over a compact set avoiding the pole. -/
theorem eshelby_off_pole_volume_hasDerivAt (K : Set Position) (hK : IsCompact K)
    (f g : Position → ℝ) (hf : ContinuousOn f ({0}ᶜ : Set Position))
    (hg : ContinuousOn g ({0}ᶜ : Set Position)) (x v : Position) (hx : x ∉ K)
    (hD : ∀ z : Position, z ≠ 0 → HasDerivAt (fun t : ℝ => f (z + t • v)) (g z) 0) :
    HasDerivAt (fun t : ℝ => ∫ y in K, f (x + t • v - y)) (∫ y in K, g (x - y)) 0 := by
  sorry

end Coelestis.Elasticity
