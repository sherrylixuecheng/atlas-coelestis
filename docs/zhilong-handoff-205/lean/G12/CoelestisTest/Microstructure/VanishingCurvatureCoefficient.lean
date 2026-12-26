import Coelestis.Microstructure.VanishingCurvatureCoefficient

/-!
# Tests for MK-11 · Vanishing curvature coefficient

1. Known answer: `L(0) = 1`.
2. Nonvacuity: the growth law holds at `t = 0` with rate `1`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure.Test

/-- Test 1: the initial length. -/
example : slowCoarseningLength 0 = 1 := by
  unfold slowCoarseningLength
  norm_num

/-- Test 2: the initial growth rate. -/
example : HasDerivAt slowCoarseningLength ((1 / (1 + 0)) / slowCoarseningLength 0) 0 :=
  slowCoarseningLength_hasDerivAt le_rfl

end Coelestis.Microstructure.Test
