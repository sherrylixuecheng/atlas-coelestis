import Coelestis.MaterialsResponse.PauliFermiSurfaceDerivative

/-! Concrete checks for the pauli susceptibility from spin splitting model. -/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

example : HasDerivAt (fun b : ℝ => 2 * ((3 + 2 * b) - (3 - 2 * b))) 8 0 := by
  simpa [Function.id_def, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] using pauli_zeeman_susceptibility id (fun _ => 3) 2 2 0
    (by simpa using hasDerivAt_id (3 : ℝ)) (hasDerivAt_const 0 (3 : ℝ))

example : HasDerivAt (fun b : ℝ => 1 * (1 * (1 + 1 * b) * Real.sqrt (1 + 1 * b) -
    1 * (1 - 1 * b) * Real.sqrt (1 - 1 * b))) 3 0 := by
  simpa using pauli_free_gas (fun _ => 1) 1 1 0 zero_lt_one (hasDerivAt_const 0 (1 : ℝ))

end Coelestis.MaterialsResponse
