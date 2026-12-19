import Coelestis.ContinuumMechanics.RayleighBenardSineModes

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

example : rayleighBenardSine 1 2 (1 / 2) = 2 := by
  rw [rayleighBenardSine, show ((1 : ℕ) : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 by
    push_cast; ring, Real.sin_pi_div_two, mul_one]

example : deriv (deriv (rayleighBenardSine 1 1)) 1 = 0 :=
  (rayleigh_benard_sine_plate_conditions 1 1).2.2.2

end CoelestisTest.ContinuumMechanics
