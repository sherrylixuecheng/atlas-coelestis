import Coelestis.Elasticity.DislocationPileUpContinuumMoments

/-!
# EA-13 · Second continuum pile-up moment

The normalized pile-up profile on (0,4) has second moment exactly two.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.Elasticity

example :
    (1 / (2 * Real.pi)) * (∫ x in Ioo (0 : ℝ) 4, x ^ 2 * pileUpDensity 4 x) = 2 := by
  rw [pileUp_continuum_moment_catalan 2, catalan_two]
  norm_num

end Coelestis.Elasticity
