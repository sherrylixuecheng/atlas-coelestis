import Coelestis.MaterialsResponse.ShockleyQueisserFixedGap

set_option autoImplicit false
namespace Coelestis.MaterialsResponse

example : ∃ v : ℝ, 0 < v ∧
    (1 + v) * Real.exp v = 1 + sqPhotonTail 2 1 / sqPhotonTail 1 1 ∧
    0 < sqPower 2 1 1 1 1 v ∧
    ∀ u : ℝ, 0 ≤ u → sqPower 2 1 1 1 1 u ≤ sqPower 2 1 1 1 1 v := by
  simpa using sq_fixed_gap_optimizer 2 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (C u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huEq : (1 + u) * Real.exp u = C)
    (hvEq : (1 + v) * Real.exp v = C) : u = v :=
  sq_stationary_voltage_unique C u v hu hv huEq hvEq


end Coelestis.MaterialsResponse
