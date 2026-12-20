import Coelestis.QuantumFieldTheory.ScalarBubbleThresholdDichotomy

set_option autoImplicit false
open Complex Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

#check scalar_bubble_unequal_mass_threshold_dichotomy

example :
    ((1 + 2 : ℝ) ^ 2 < 10 ∧
      Tendsto (unequalBubbleJump 1 2 10) (𝓝[>] 0)
        (𝓝 (-(4 : ℂ) * I * (unequalCutDensity 1 2 (Real.sqrt 10) : ℂ))) ∧
      (unequalBubbleDiscLimit 1 2 10).re = 0 ∧
      (unequalBubbleDiscLimit 1 2 10).im < 0 ∧
      unequalBubbleDiscLimit 1 2 10 ≠ 0) ∨
    (10 ≤ (1 + 2 : ℝ) ^ 2 ∧
      Tendsto (unequalBubbleJump 1 2 10) (𝓝[>] 0) (𝓝 0) ∧
      unequalBubbleDiscLimit 1 2 10 = 0) := by
  exact scalar_bubble_unequal_mass_threshold_dichotomy 1 2 10 (by norm_num) (by norm_num)

example :
    ((1 + 2 : ℝ) ^ 2 < 9 ∧ True) ∨
    (9 ≤ (1 + 2 : ℝ) ^ 2 ∧
      Tendsto (unequalBubbleJump 1 2 9) (𝓝[>] 0) (𝓝 0) ∧
      unequalBubbleDiscLimit 1 2 9 = 0) := by
  have h := scalar_bubble_unequal_mass_threshold_dichotomy 1 2 9
    (by norm_num) (by norm_num)
  rcases h with h | h
  · exfalso
    norm_num at h
  · exact Or.inr h

end Coelestis.QuantumFieldTheory
