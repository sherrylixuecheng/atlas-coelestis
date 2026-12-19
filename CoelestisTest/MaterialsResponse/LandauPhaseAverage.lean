import Coelestis.MaterialsResponse.LandauPhaseAverage

/-! Concrete checks for the phase-averaged two-dimensional landau response model. -/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

example : (∫ u in (-1 / 2 : ℝ)..(1 / 2), (1 : ℝ) * (2 * 1 * 1) ^ 2 * u ^ 2) = 1 / 3 := by
  calc
    _ = -( (-1 / 2 : ℝ) * ((1 * 1) ^ 2 + (-1 * 1) ^ 2)) / 3 :=
      landau_uniform_phase_response 1 1 1
    _ = _ := by norm_num

end Coelestis.MaterialsResponse
