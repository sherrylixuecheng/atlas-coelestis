/-! Integer flux shifts preserve the squared Abel amplitude modulus. -/
import Coelestis.AdvancedQuantum.AharonovBohmAbelScattering
set_option autoImplicit false
namespace Coelestis.AdvancedQuantum
theorem ab_abel_amplitude_integer_shift_squared_statement (α : ℝ) (k : ℤ) (z : ℂ) :
    ‖abAbelAmplitude (α + k) z‖ ^ 2 = ‖abAbelAmplitude α z‖ ^ 2 := by sorry
end Coelestis.AdvancedQuantum
