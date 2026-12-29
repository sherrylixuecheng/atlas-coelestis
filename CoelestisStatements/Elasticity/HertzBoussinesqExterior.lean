import CoelestisStatements.Elasticity.HertzBoussinesqRimContinuity
import CoelestisStatements.Elasticity.HertzOuterGap
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# EA-22 · Exterior Boussinesq potential and Hertz nonpenetration

For a prescribed semi-ellipsoidal Hertz pressure, evaluate its surface potential at
`(r, 0)` for `r > a > 0`. In polar coordinates directed toward the disk from the field point,
the radial Jacobian cancels the inverse-distance kernel. The contributing rays are
`|θ| ≤ arcsin(a/r)`. The integral along such a ray is the area of a semicircle of squared
radius `a² − r² sin² θ`, times `p₀/a`. Integrating over angles gives the exterior displacement
formula and the strict gap for the Hertz pressure amplitude and approach.

The parabolic geometry, prescribed pressure and half-space surface Green law are inputs.
Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set ContinuumMechanics.Contact ContinuumMechanics.Torsion

namespace Coelestis.Elasticity

/-- Integral of the upper semicircle of positive radius. -/
theorem hertz_full_semicircle (c : ℝ) (hc : 0 < c) :
    ∫ x in (-c)..c, √(c ^ 2 - x ^ 2) = π / 2 * c ^ 2 := by
  sorry

/-- The exterior potential of the prescribed pressure, with arbitrary amplitude. -/
theorem hertz_radialPotential_eq_exterior (p₀ : ℝ) {a r : ℝ} (ha : 0 < a) (har : a < r) :
    hertzRadialPotential p₀ a r = π * p₀ / (2 * a) *
      ((2 * a ^ 2 - r ^ 2) * arcsin (a / r) + a * √(r ^ 2 - a ^ 2)) := by
  sorry

/-- The Boussinesq displacement of the Hertz pressure gives a strictly positive exterior gap. -/
theorem hertz_boussinesq_no_contact_outside {R E a r : ℝ} (hR : 0 < R) (hE : 0 < E)
    (ha : 0 < a) (har : a < r) :
    a ^ 2 / R - r ^ 2 / (2 * R) <
      E⁻¹ / π * hertzRadialPotential (2 * a * E / (π * R)) a r := by
  sorry

end Coelestis.Elasticity
