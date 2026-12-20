import CoelestisStatements.AdvancedQuantum.AharonovBohmIntegerShiftSquared
import Coelestis.AdvancedQuantum.AharonovBohmAbelScattering

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

theorem ab_abel_amplitude_integer_shift_squared (α : ℝ) (k : ℤ) (z : ℂ) :
    ‖abAbelAmplitude (α + k) z‖ ^ 2 = ‖abAbelAmplitude α z‖ ^ 2 := by
  rw [ab_abel_amplitude_integer_shift_modulus]

end Coelestis.AdvancedQuantum
