import CoelestisStatements.AdvancedQuantum.AharonovBohmIntegerShiftModulus
import Coelestis.AdvancedQuantum.AharonovBohmAbelScattering
set_option autoImplicit false
namespace Coelestis.AdvancedQuantum
 theorem ab_abel_amplitude_integer_shift_modulus (α : ℝ) (k : ℤ) (z : ℂ) :
    ‖abAbelAmplitude (α + k) z‖ = ‖abAbelAmplitude α z‖ := by
  rw [ab_abel_amplitude_integer_shift]
end Coelestis.AdvancedQuantum
