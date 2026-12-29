import CoelestisStatements.Elasticity.EshelbyEllipsoidInteriorBiPotential
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# EA-14 · Quartic polynomial for the ellipsoid's interior radius potential

For positive semiaxes, one polynomial of total degree at most four
represents the actual radius volume potential throughout the open
ellipsoid. See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
-/

set_option autoImplicit false

open LiebThirring MvPolynomial WithLp

namespace Coelestis.Elasticity

/-- A single quartic polynomial gives the actual radius potential over the open ellipsoid. -/
theorem eshelby_ellipsoid_bipotential_interior_quartic (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ 4 ∧
      ∀ x : Position, eshelbyConfocalLevel a (ofLp x) 0 < 1 →
        eshelbyEllipsoidBiPotential a x = eval (ofLp x) p := by
  sorry

end Coelestis.Elasticity
