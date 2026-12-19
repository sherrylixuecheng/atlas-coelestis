import Coelestis.SolidState.PlanarLatticeSuccessiveMinima

set_option autoImplicit false

namespace Coelestis.SolidState

example : (4 : ℝ) ≤ (-1 : ℝ) ^ 2 * 2 + 2 * (-1 * 1) * 1 + 1 ^ 2 * 4 :=
  gauss_reduced_second_length 2 4 1 (by norm_num) (by norm_num) (by norm_num) (-1) 1 (by norm_num)

example : (2 : ℝ) ≤ (1 : ℝ) ^ 2 * 2 + 2 * (1 * 0) * 1 + 0 ^ 2 * 4 :=
  gauss_reduced_first_length 2 4 1 (by norm_num) (by norm_num) (by norm_num)
    1 0 (Or.inl (by norm_num))

end Coelestis.SolidState
