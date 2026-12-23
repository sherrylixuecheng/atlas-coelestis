import Coelestis.MaterialsResponse.LandauMidpointEndpoint

/-! MR-20 · Empty band, a full cell and a partially occupied endpoint. -/
set_option autoImplicit false
namespace Coelestis.MaterialsResponse

example : landauMidpointPressure 2 0 0 = 0 := by
  norm_num [landauMidpointPressure, Finset.sum_range_one]
example : landauMidpointPressure 2 0 1 = 2 := by
  norm_num [landauMidpointPressure, Finset.sum_range_succ]
example : landauMidpointPressure 4 3 0 = 4 := by
  norm_num [landauMidpointPressure, Finset.sum_range_one]
example : |landauCorrectedPrimitive 2 2 - landauMidpointPressure 2 0 1| ≤
    3 * 2 ^ 2 * Real.sqrt 2 := by
  simpa using landau_midpoint_error (by norm_num : (0 : ℝ) < 2)
    (by norm_num [Set.mem_Icc] : (0 : ℝ) ∈ Set.Icc 0 2) 1

end Coelestis.MaterialsResponse
