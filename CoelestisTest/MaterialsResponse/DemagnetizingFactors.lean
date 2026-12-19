import Coelestis.MaterialsResponse.DemagnetizingFactors

/-! Tests for `Coelestis.MaterialsResponse.DemagnetizingFactors`. -/

set_option autoImplicit false

namespace CoelestisTest.MaterialsResponse

open Coelestis.MaterialsResponse

/-- Known answer of the defining cubic: `P(0) = a² b² c²`. -/
example : ellipsoidCubic 1 2 3 0 = 36 := by
  norm_num [ellipsoidCubic]

/-- Non-vacuity: a prolate ellipsoid with semi-axes 1, 1, 2 satisfies the hypotheses, and its
factors sum to one. -/
example : demagFactor 1 1 2 + demagFactor 1 2 1 + demagFactor 2 1 1 = 1 :=
  demagFactor_sum 1 1 2 one_pos one_pos two_pos

/-- Known answer: the unit sphere has `N = 1/3`. -/
example : demagFactor 1 1 1 = 1 / 3 := demagFactor_sphere 1 one_pos

/-- Known answer: a sphere magnetized as `M = (3, 0, 0)` has interior field `(−1, 0, 0)`. -/
example : -(demagFactor 1 1 1) • (![3, 0, 0] : Fin 3 → ℝ) = ![-1, 0, 0] := by
  rw [sphere_internalField 1 one_pos]
  ext i
  fin_cases i <;> norm_num

end CoelestisTest.MaterialsResponse
