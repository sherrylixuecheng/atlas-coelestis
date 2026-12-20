import Coelestis.ChemicalEngineering.FenskeKremserStages
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Tests for the Fenske and Kremser stage derivations (CE-03) -/

set_option autoImplicit false

namespace CoelestisTest.ChemicalEngineering

open Coelestis.ChemicalEngineering

/-- Known answer: at `α = 2` a liquid with `x = 1/2` is in equilibrium with `y = 2/3`. -/
example : relVolEquilibrium 2 (1 / 2) = 2 / 3 := by
  norm_num [relVolEquilibrium]

/-- Known answer: odds of `2/3`. -/
example : moleFractionOdds (2 / 3) = 2 := by
  norm_num [moleFractionOdds]

/-- One-stage total-reflux column with `α = 2`: distillate `2/3`, bottoms `1/2`. -/
private noncomputable def xCol (k : ℕ) : ℝ := if k = 0 then 2 / 3 else 1 / 2

/-- Non-vacuity witness for the Fenske hypotheses: separation ratio `2 ^ 1`. -/
example : moleFractionOdds (xCol 0) / moleFractionOdds (xCol 1) = (2 : ℝ) ^ 1 :=
  fenske_separation_ratio (by norm_num) 1 xCol
    (by
      intro k hk
      interval_cases k <;> norm_num [xCol])
    (by norm_num [xCol])
    (by
      intro k hk
      obtain rfl : k = 0 := by omega
      norm_num [xCol, relVolEquilibrium])

/-- Liquid profile of a one-stage absorber with `L = 2`, `V = 1`, `m = 1`. -/
private noncomputable def xAbs (k : ℕ) : ℝ := if k = 0 then 0 else 1

/-- Gas profile of the same absorber: feed `3`, exit `1`. -/
private noncomputable def yAbs (k : ℕ) : ℝ := if k = 2 then 3 else 1

/-- Non-vacuity witness for the Kremser hypotheses with `A = 2`, `N = 1`. -/
example : (yAbs (1 + 1) - yAbs 1) / yAbs (1 + 1) =
    ((2 : ℝ) ^ (1 + 1) - 2) / ((2 : ℝ) ^ (1 + 1) - 1) :=
  kremser_recovery_of_stage_balances 1 (L := 2) (V := 1) (m := 1) (A := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) xAbs yAbs
    (by simp [xAbs])
    (by
      intro j hj1 hj2
      obtain rfl : j = 1 := by omega
      norm_num [xAbs, yAbs])
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      norm_num [xAbs, yAbs])
    (by norm_num [yAbs])

/-- Known answer: two thirds of the solute is absorbed in that column. -/
example : (yAbs (1 + 1) - yAbs 1) / yAbs (1 + 1) = 2 / 3 := by
  norm_num [yAbs]

end CoelestisTest.ChemicalEngineering
