import Coelestis.ClassicalMechanics.DrivenDampedOscillator

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

example :
    0 < Real.sqrt ((1 : ℝ) / 2) ∧
    ∀ ω > 0, (1 : ℝ) / ((1 - ω ^ 2) ^ 2 + ω ^ 2) ≤
      1 / ((1 - (Real.sqrt ((1 : ℝ) / 2)) ^ 2) ^ 2 + (Real.sqrt ((1 : ℝ) / 2)) ^ 2) := by
  convert driven_damped_oscillator_displacement_resonance 1 1 1 1 (by norm_num)
    (by norm_num) (by norm_num) using 1 <;> norm_num

example : ((1 : ℝ) * (1 - 1 ^ 2) / ((1 - 1 ^ 2) ^ 2 + 1 ^ 2)) ^ 2 +
    (1 * 1 / ((1 - 1 ^ 2) ^ 2 + 1 ^ 2)) ^ 2 = 1 := by
  norm_num

end Coelestis.ClassicalMechanics
