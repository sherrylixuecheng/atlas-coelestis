import Coelestis.AdvancedQuantum.LandauPeriodizedLowestEquation

/-! QA-19 · A unit-flux square choice of the center and magnetic scale. -/
set_option autoImplicit false
namespace Coelestis.AdvancedQuantum

example :
    deriv (fun u => landauPeriodizedGaussian Real.pi 1 1 0 1 0 u 0) 0 +
      Complex.I * deriv (landauPeriodizedGaussian Real.pi 1 1 0 1 0 0) 0 = 0 := by
  simpa using landau_periodized_lowest_equation Real.pi 1 1 0 1 0 0 0
    Real.pi_pos zero_lt_one one_ne_zero (by simp) (by ring)

end Coelestis.AdvancedQuantum
