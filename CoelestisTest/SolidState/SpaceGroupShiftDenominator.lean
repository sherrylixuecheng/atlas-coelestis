import Coelestis.SolidState.SpaceGroupShiftDenominator

/-! # SS-03 · A nonintegral coordinate reduces modulo the translation lattice -/

set_option autoImplicit false

namespace CoelestisTest.SolidState

open Coelestis.SolidState

example : ∃ j : Fin 3, ∃ z : ℤ, (-(4 : ℚ) / 3) = (j.val : ℚ) / 3 + z := by
  exact space_group_shift_residue 3 (by decide) (-(4 : ℚ) / 3) (-4) (by norm_num)

example : (-(4 : ℚ) / 3) = ((2 : Fin 3).val : ℚ) / 3 + ((-2 : ℤ) : ℚ) := by
  norm_num

end CoelestisTest.SolidState
