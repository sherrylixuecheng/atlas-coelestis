import Coelestis.Biochemistry.GoldbeterKoshland

/-! BC-10 checks of the steady-state balance, physical root and response ratio. -/

namespace Coelestis.Biochemistry.Test

open Set

/-- The asymmetric positive parameters admit an interior steady state. -/
example : (1 / 2 : ℝ) ∈ Ioo 0 1 ∧ gkFlux (3 / 2) 1 (1 / 2) (1 / 2) = 0 := by
  norm_num [gkFlux]

/-- The rationalized quadratic root returns this same fraction. -/
example : gkResponse (3 / 2) 1 (1 / 2) = 1 / 2 := by
  have h₄₉ : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₁₆ : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [gkResponse, h₄₉, h₁₆]

/-- Symmetric normalized Michaelis constants of one tenth give a 90%/10% ratio of 3.24. -/
example : gkResponseRatio (1 / 10) (1 / 10) = 81 / 25 := by
  norm_num [gkResponseRatio, gkInput]

end Coelestis.Biochemistry.Test
