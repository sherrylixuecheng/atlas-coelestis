import CoelestisStatements.Elasticity.EshelbyEllipsoidCoulombContinuity
import CoelestisStatements.Elasticity.EshelbyEllipsoidPotentialGradient

/-!
# EA-14 · Newtonian volume representation of the confocal potential

For positive semiaxes, the scalar confocal potential equals the Newtonian
volume potential of the closed ellipsoid, normalized by `1 / (4π)`.
Both potentials are continuous, decay at infinity, and pair identically
with Laplacians of smooth compactly supported tests, so their difference
vanishes by weak harmonic uniqueness. This is the scalar potential
identity of Di Fratta (2016), Theorem 2.1. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory WithLp

namespace Coelestis.Elasticity

/-- The normalized confocal expression is the inverse-distance volume integral at every point. -/
theorem eshelby_ellipsoid_confocal_eq_newtonian_volume (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (x : Position) :
    eshelbyEllipsoidConfocalPotential a (ofLp x) =
      (4 * Real.pi)⁻¹ * ∫ y in eshelbyEllipsoidRegion a, ‖x - y‖⁻¹ := by
  sorry

end Coelestis.Elasticity
