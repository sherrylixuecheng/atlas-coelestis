import Coelestis.MaterialsResponse.BoltzmannChargeNeutrality

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

example : (0 : ℝ) + 1 * Real.log (((0 + Real.sqrt (0 ^ 2 + 4 * (1 : ℝ) ^ 2)) / 2) / 1) = 0 := by
  rw [show (0 : ℝ) ^ 2 + 4 * 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example : (1 : ℝ) * Real.exp ((0 - 0) / 1) - 1 * Real.exp (-(0 - 0) / 1) = 0 := by
  norm_num

-- Witness through the theorem: for `nᵢ = θ = 1`, `Eᵢ = 0`, `N = 3/2` the neutral level is
-- `log 2`, and the net carrier density there is `2 − 1/2 = 3/2`.
example : Real.exp (Real.log 2) - Real.exp (-Real.log 2) = 3 / 2 := by
  have hRoot : ((3 / 2 : ℝ) + Real.sqrt ((3 / 2 : ℝ) ^ 2 + 4 * 1 ^ 2)) / 2 = 2 := by
    norm_num
  have hEx := (boltzmann_neutrality_fermi_level 0 (3 / 2)
    (ni := 1) (θ := 1) (by norm_num) (by norm_num)).1
  simp only [sub_zero, div_one, one_mul, zero_add, hRoot] at hEx
  simpa using hEx

-- For nᵢ = θ = 1 and N = 3/2, the neutral level is Eᵢ + log 2.
example (E : ℝ) (h : Real.exp E - Real.exp (-E) = 3 / 2) : E = Real.log 2 := by
  have hRoot : ((3 / 2 : ℝ) + Real.sqrt ((3 / 2 : ℝ) ^ 2 + 4 * 1 ^ 2)) / 2 = 2 := by
    norm_num
  have hUnique := (boltzmann_neutrality_fermi_level 0 (3 / 2)
    (ni := 1) (θ := 1) (by norm_num) (by norm_num)).2
  simp only [sub_zero, div_one, one_mul, zero_add, hRoot] at hUnique
  exact hUnique E (by simpa using h)

end Coelestis.MaterialsResponse
