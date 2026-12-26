import Coelestis.ExcitedStates.BerryProductConvergence
import Mathlib.Tactic.NormNum

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # ES-07: the equator with one hundred points, and a power comparison. -/

set_option autoImplicit false

namespace CoelestisTest.ExcitedStates

open Coelestis.ExcitedStates

example : ‖(((1 - 1 / 2 : ℝ) : ℂ) + (1 / 2 : ℝ) *
      Complex.exp ((2 * Real.pi / (100 : ℕ) : ℝ) * Complex.I)) ^ 100 -
      Complex.exp ((2 * Real.pi * (1 / 2) : ℝ) * Complex.I)‖ ≤
      8 * Real.pi ^ 2 * (1 / 2) / (100 : ℕ) :=
  latitude_berry_product_error (by norm_num) (by norm_num) (by norm_num)

example : ‖(1 / 2 : ℂ) ^ 3 - 1 ^ 3‖ ≤ (3 : ℕ) * ‖(1 / 2 : ℂ) - 1‖ :=
  norm_pow_sub_pow_le_mul (by norm_num) (by norm_num) 3

end CoelestisTest.ExcitedStates
