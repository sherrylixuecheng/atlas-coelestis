import Coelestis.DFT.MagneticSectorWindow

/-!
# Tests for DF-25 · a point outside the upstream hypothesis and both endpoints

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

/-- `r a = 5/4` lies outside the hypothesis of DF-25.1 and inside the exact window. -/
example : ∀ m : ℤ, m ≠ 0 → m ≠ -1 →
    0 < ((m : ℝ) / 1 + 5 / 4) ^ 2 - (-1 / 1 + 5 / 4) ^ 2 :=
  (other_sectors_above_minus_one_iff one_pos).mpr (by norm_num)

/-- At `r a = 3/2` the comparison fails. -/
example : ¬ ∀ m : ℤ, m ≠ 0 → m ≠ -1 →
    0 < ((m : ℝ) / 1 + 3 / 2) ^ 2 - (-1 / 1 + 3 / 2) ^ 2 := by
  rw [other_sectors_above_minus_one_iff one_pos]
  norm_num

end CoelestisTest.DFT
