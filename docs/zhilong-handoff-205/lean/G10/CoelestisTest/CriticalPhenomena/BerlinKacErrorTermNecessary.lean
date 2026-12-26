import Coelestis.CriticalPhenomena.BerlinKacErrorTermNecessary

/-!
# Tests for the two-spin error of the spherical model (CP-55)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

/-- Known answer: the saddle action of two free spins at `z = 1`. -/
example : berlinKacGaussianAction (fun _ : Fin 2 => (0 : ℝ)) 1 =
    1 + Real.log (2 * Real.pi) := by
  simp only [berlinKacGaussianAction, Fintype.card_fin, Fin.sum_univ_two, sub_zero, div_one]
  push_cast
  ring

/-- The error value lies in `(-1, 0)`. -/
example : Real.log 2 - 1 < 0 ∧ -1 < Real.log 2 - 1 := by
  constructor
  · linarith [Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)]
  · linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

end Coelestis.CriticalPhenomena.Test
