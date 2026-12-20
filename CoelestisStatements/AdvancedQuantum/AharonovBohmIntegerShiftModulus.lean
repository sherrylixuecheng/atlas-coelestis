import Coelestis.AdvancedQuantum.AharonovBohmAbelScattering
set_option autoImplicit false
namespace Coelestis.AdvancedQuantum
/-- The Abel scattering amplitude is invariant under integer flux shifts. -/
theorem ab_abel_amplitude_integer_shift_modulus (α : ℝ) (k : ℤ) (z : ℂ) :
    ‖abAbelAmplitude (α + k) z‖ = ‖abAbelAmplitude α z‖ := by sorry
end Coelestis.AdvancedQuantum
