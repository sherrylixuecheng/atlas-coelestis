import Coelestis.ContinuumMechanics.RayleighBenardScopeClosed
set_option autoImplicit false
namespace CoelestisTest.ContinuumMechanics
open Coelestis.ContinuumMechanics
example : 0 < Real.pi / Real.sqrt 2 := by positivity
example : ∃ w θ : ℝ, w ≠ 0 := by exact ⟨1, 1, one_ne_zero⟩
example := rayleigh_benard_scope_closed_critical
end CoelestisTest.ContinuumMechanics

namespace CoelestisTest.ContinuumMechanics
open Coelestis.ContinuumMechanics
example :
    (Real.pi / Real.sqrt 2) ^ 2 + ((1 : ℝ) * Real.pi) ^ 2 > 0 := by positivity
example :
    ((Real.pi / Real.sqrt 2) ^ 2 + ((1 : ℝ) * Real.pi) ^ 2) ^ 3 /
      (Real.pi / Real.sqrt 2) ^ 2 = 27 * Real.pi ^ 4 / 4 := by
  exact rayleigh_benard_free_free_neutral_minimum.2
example : rayleighBenardSine 1 1 (1 / 2) = 1 := by
  rw [rayleighBenardSine, show ((1 : ℕ) : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 by
    push_cast; ring, Real.sin_pi_div_two, mul_one]
end CoelestisTest.ContinuumMechanics
