import CoelestisStatements.Elasticity.EshelbyWeightedConfocalExteriorExtension
import CoelestisStatements.Elasticity.EshelbyEllipsoidConfocalBiPotential
import CoelestisStatements.Elasticity.EshelbyCenteredBallDerivativeExchange

/-! # EA-14 · Smooth exterior continuation of the radius volume potential -/

set_option autoImplicit false

open Filter LiebThirring Set WithLp
open scoped ContDiff Topology

namespace Coelestis.Elasticity

/-- A coordinate derivative of a smooth germ is smooth at its base point. -/
theorem eshelby_kelvin_partial_contDiffAt {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (i : Fin 3) : ContDiffAt ℝ ∞ (kelvinPartial f i) x := by
  sorry

/-- Coordinate derivatives preserve local agreement restricted to an open phase. -/
theorem eshelby_kelvin_partial_eventually_eq_phase {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, y ∈ U → f y = g y) (i : Fin 3) :
    ∀ᶠ y in 𝓝 x, y ∈ U → kelvinPartial f i y = kelvinPartial g i y := by
  sorry

/-- The actual exterior radius potential has a smooth local continuation at every ellipsoid interface point. -/
theorem eshelby_ellipsoid_bipotential_exterior_extension (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1) :
    ∃ g : (Fin 3 → ℝ) → ℝ, ContDiffAt ℝ ∞ g x ∧
      (∀ᶠ y in 𝓝 x, 1 < eshelbyConfocalLevel a y 0 →
        g y = eshelbyEllipsoidBiPotential a (toLp 2 y)) := by
  sorry

end Coelestis.Elasticity
