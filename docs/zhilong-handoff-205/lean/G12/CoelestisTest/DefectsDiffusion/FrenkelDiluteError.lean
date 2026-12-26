import Coelestis.DefectsDiffusion.FrenkelDiluteError

/-!
# Tests for DD-04 · Error of the dilute Frenkel formula

1. Nonvacuity: positive site numbers.
2. Known answer: at `E = 0` and `N = N'` half of the sites are defective, while the dilute formula
   gives `N`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion.Test

/-- Test 1: the hypotheses hold, and the error bound applies to unequal sublattices. -/
example : frenkelPairs 1 2 1 4 / frenkelDilute 1 2 1 4 < 1 :=
  (frenkelPairs_dilute_error one_pos two_pos).2

/-- Test 2: at `E = 0` the exact count is `N/2`. -/
example : frenkelPairs 6 6 1 0 = 3 := by
  rw [frenkelPairs_equal_sites (by norm_num), neg_zero, zero_div, Real.exp_zero]
  norm_num

end Coelestis.DefectsDiffusion.Test
