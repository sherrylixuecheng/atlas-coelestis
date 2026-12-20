import Coelestis.AdvancedQuantum.AharonovBohmIntegerShiftSquared
example (α : ℝ) (k : ℤ) (z : ℂ) :
    ‖abAbelAmplitude (α + k) z‖ ^ 2 = ‖abAbelAmplitude α z‖ ^ 2 :=
  ab_abel_amplitude_integer_shift_squared α k z
