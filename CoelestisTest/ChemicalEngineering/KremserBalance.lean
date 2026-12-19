import Coelestis.ChemicalEngineering.KremserBalance
import Mathlib.Tactic.NormNum

/-! # Two ideal stages at unit absorption factor recover two thirds. -/
namespace CoelestisTest.ChemicalEngineering

open Coelestis.ChemicalEngineering

private def y (j : ℕ) : ℝ := j

example : 1 - y 1 / y 3 = (2 : ℝ) / 3 := by
  have hs : ∀ j < 2, y (j + 2) - y (j + 1) = 1 * (y (j + 1) - y j) := by
    intro j hj
    simp [y, Nat.cast_add] <;> ring
  have h := (kremser_recovery_from_balances 2 (A := 1) (by norm_num) y hs
    (by norm_num [y]) (by norm_num [y])).2 rfl
  norm_num at h ⊢
  exact h


example : 1 - y 1 / y 3 = (2 : ℝ) / 3 := by norm_num [y]

end CoelestisTest.ChemicalEngineering
