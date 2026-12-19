import Coelestis.Foundations.MultipleProportions

/-!
# Tests for the law of multiple proportions

1. **Known answers (carbon oxides)**: with `M_C = 12`, `M_O = 16`, the oxygen combining with
   `12` g of carbon is `16` g in CO and `32` g in CO₂.
2. **Non-vacuity**: CO (`m = n = 1`) and CO₂ (`m = 1`, `n = 2`) satisfy every hypothesis; the
   ratio is `1 : 2`, and also for N₂O (`m = 2`, `n = 1`) and NO (`m = n = 1`).
3. **Rational form**: the CO/CO₂ ratio is the rational number `1/2`.
-/

namespace Coelestis.Foundations.MultipleProportionsTest

open Coelestis.Foundations

/-- Test 1. -/
example : combiningMass 12 12 16 1 1 = 16 ∧ combiningMass 12 12 16 1 2 = 32 := by
  constructor <;> norm_num [combiningMass]

/-- Test 2. -/
example : combiningMass 12 12 16 1 1 / combiningMass 12 12 16 1 2 = 1 / 2 ∧
    combiningMass 1 14 16 2 1 / combiningMass 1 14 16 1 1 = 1 / 2 := by
  constructor
  · rw [multiple_proportions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num
  · rw [multiple_proportions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num

/-- Test 3. -/
example : ∃ q : ℚ, combiningMass 12 12 16 1 1 / combiningMass 12 12 16 1 2 = (q : ℝ) ∧
    q.num ∣ ((1 * 1 : ℕ) : ℤ) ∧ (q.den : ℤ) ∣ ((2 * 1 : ℕ) : ℤ) :=
  multiple_proportions_rat (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end Coelestis.Foundations.MultipleProportionsTest
