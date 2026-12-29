import CoelestisStatements.Elasticity.EshelbyEllipsoidVolumePotential
import CoelestisStatements.Elasticity.EshelbyRadiusWeakPoisson

/-!
# EA-14 · Weak Poisson equation of the ellipsoid's radius volume potential

For positive semiaxes, integrate the Euclidean distance to the source point
against volume restricted to the actual closed ellipsoid. With normalization
`−1/(8π)`, its weak Laplacian is minus the confocal Newtonian potential.
The pointwise kernel pairing is integrated over the source region by Fubini.
Eshelby (1957), DOI 10.1098/rspa.1957.0133, is background for the
ellipsoidal elastic inclusion and its potential construction.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open InnerProductSpace Laplacian LiebThirring MeasureTheory WithLp

namespace Coelestis.Elasticity

/-- The normalized radius volume potential of the Euclidean ellipsoid. -/
noncomputable def eshelbyEllipsoidBiPotential (a : Fin 3 → ℝ) (x : Position) : ℝ :=
  -(8 * Real.pi)⁻¹ * ∫ y in eshelbyEllipsoidRegion a, ‖x - y‖

/-- The actual radius volume potential has weak Laplacian minus the Newtonian potential. -/
theorem eshelby_ellipsoid_bipotential_weak_poisson (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (φ : Position → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, eshelbyEllipsoidBiPotential a x * Δ φ x) =
      -(∫ x, eshelbyEllipsoidConfocalPotential a (ofLp x) * φ x) := by
  sorry

end Coelestis.Elasticity
