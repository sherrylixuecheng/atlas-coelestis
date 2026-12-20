import Coelestis.AdvancedQuantum.AharonovBohmIntegerShiftModulus
namespace Coelestis.AdvancedQuantum
example (α : ℝ) (k : ℤ) (z : ℂ) :
    ‖abAbelAmplitude (α + k) z‖ = ‖abAbelAmplitude α z‖ := ab_abel_amplitude_integer_shift_modulus α k z
end Coelestis.AdvancedQuantum
