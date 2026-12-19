import Coelestis.Electromagnetism.CoulombCenteredSphereFlux

set_option autoImplicit false

namespace Coelestis.Electromagnetism

example : (3 : ℝ) ^ 2 * (2 / (4 * Real.pi * (3 : ℝ) ^ 2)) = 2 / (4 * Real.pi) := by
  have hp := Real.pi_ne_zero
  field_simp

example : 0 < (2 : ℝ) ∧ 0 < (3 : ℝ) := by norm_num

end Coelestis.Electromagnetism
