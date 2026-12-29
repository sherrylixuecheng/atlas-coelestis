import Coelestis.CriticalPhenomena.IsingCriticalPressureSlope

/-! The dispersion closes at zero mass and zero momentum, while a half-turn has strictly
positive dispersion at the same mass. -/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

example : isingMassDispersion 0 0 = 0 := by
  norm_num [isingMassDispersion, Real.arcosh_zero]

example : isingMassDispersion 0 (1 / 2) = Real.arcosh 3 := by
  have h : (2 * Real.pi * (1 / 2) : ℝ) = Real.pi := by ring
  norm_num [isingMassDispersion, h, Real.cos_pi]

end Coelestis.CriticalPhenomena
