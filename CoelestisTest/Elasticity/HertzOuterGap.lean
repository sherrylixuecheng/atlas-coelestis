import Coelestis.Elasticity.HertzOuterGap

/-!
# Tests for EA-22 · Gap outside the Hertz disk

1. Nonvacuity: `a = 1`, `r = 2`, `R = E = 1`.
2. Known answer: the outside displacement at the rim is `π p₀ a/(4E)`, the inside rim value.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.Test

/-- Test 1: no contact at twice the contact radius. -/
example : (1 : ℝ) ^ 2 / 1 - 2 ^ 2 / (2 * 1) <
    hertzOuterDisplacement (2 * 1 * 1 / (Real.pi * 1)) 1 1 2 :=
  hertz_no_contact_outside one_pos one_pos one_pos one_lt_two

/-- Test 2: matching at the rim `r = a = 1`, `p₀ = E = 1`. -/
example : hertzOuterDisplacement 1 1 1 1 = Real.pi / 4 := by
  unfold hertzOuterDisplacement
  norm_num
  ring

end Coelestis.Elasticity.Test
