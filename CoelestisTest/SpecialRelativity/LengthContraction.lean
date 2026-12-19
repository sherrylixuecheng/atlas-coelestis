import Coelestis.SpecialRelativity.LengthContraction

/-!
# Tests for SR-17 · Length contraction and the relativity of simultaneity

For `c = 2` and `v = 6/5`, the Lorentz factor is `5/4`. A rod of proper length `10`
has length `8` in the primed frame. Rest-frame simultaneous events separated by `10`
have a primed time difference of `-15/4`.
-/

namespace Coelestis.SpecialRelativity.Test

open Matrix LorentzGroup

private theorem test_factor : γ ((6 / 5 : ℝ) / 2) = 5 / 4 := by
  have hradicand : 1 - ((6 / 5 : ℝ) / 2) ^ 2 = (4 / 5) ^ 2 := by norm_num
  rw [γ, hradicand, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  norm_num

-- Directly witness simultaneous endpoint events in the primed frame.
private theorem test_simultaneous : boostedTimeDifference 2 (6 / 5) 3 10 = 0 := by
  simp [boostedTimeDifference, boostMatrix, mulVec, dotProduct, Fin.sum_univ_two, test_factor]
  norm_num

example : |boostedPositionDifference 2 (6 / 5) 3 10| = 8 := by
  rw [length_contraction (by norm_num) (by norm_num) test_simultaneous, test_factor]
  norm_num

example : boostedTimeDifference 2 (6 / 5) 0 10 = -(15 / 4) := by
  rw [relativity_of_simultaneity 10 (by norm_num) (by norm_num), test_factor]
  norm_num

end Coelestis.SpecialRelativity.Test
