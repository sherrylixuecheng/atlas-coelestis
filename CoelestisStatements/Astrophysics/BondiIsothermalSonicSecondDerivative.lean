import CoelestisStatements.Astrophysics.BondiPositiveRadiusRegularity
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# AC-59 · Second derivative of the isothermal Mach profile at the sonic point

For the selected steady spherical isothermal Bondi profile, the radius is measured
in units of the sonic radius. At the sonic point, the derivative of the actual Mach
derivative is 5/3. The Mach and radial potential differences have quadratic zeros.
Their quadratic factors extend differentiably, and the selected branch fixes the
negative sign of the Mach secant slope. These facts remove the apparent singularity
in the derivative formula on both sides of the sonic point.

Catalogue id AC-59 (child of AC-16). Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The selected isothermal Mach profile has actual second derivative 5/3 in sonic units. -/
theorem bondi_isothermal_sonic_second_derivative (m : ℝ → ℝ)
    (hm : ∀ x, 0 < x → IsBondiIsothermalMach x (m x)) :
    HasDerivAt (deriv m) (5 / 3) 1 := by
  sorry

end Coelestis.Astrophysics
