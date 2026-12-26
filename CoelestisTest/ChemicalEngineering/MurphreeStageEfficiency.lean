import Coelestis.ChemicalEngineering.MurphreeStageEfficiency

/-!
Tests for `Coelestis.ChemicalEngineering.MurphreeStageEfficiency` (catalogue id CE-03).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering.Test

open Coelestis.ChemicalEngineering

/-- Known answer: at `λ = 3`, efficiency `1/2` gives the ratio `2` per stage, so `n` ideal stages
match `N` real ones exactly when `n log 3 = N log 2`. -/
example (n : ℝ) (N : ℕ) : (3 : ℝ) ^ n = 2 ^ N ↔ n * Real.log 3 = N * Real.log 2 := by
  have h := murphree_stage_ratio 3 (1 / 2) n N (by norm_num) (by norm_num)
  have hBase : (1 : ℝ) + 1 / 2 * (3 - 1) = 2 := by norm_num
  rwa [hBase] at h

/-- Equilibrium values at `α = 2`: `y*(1/2) = 2/3`. -/
example : relVolEquilibrium 2 (1 / 2) = 2 / 3 := by
  norm_num [relVolEquilibrium]

/-- At `α = 2`, `xF = 1/2`, `xD = 9/10` the minimum reflux ratio is `7/5`: the criterion holds
for `R = 3/2` and fails for `R = 7/5`. -/
example : (9 / 10 : ℝ) - relVolEquilibrium 2 (1 / 2) <
    3 / 2 * (relVolEquilibrium 2 (1 / 2) - 1 / 2) := by
  norm_num [relVolEquilibrium]

example : ¬ (9 / 10 : ℝ) - relVolEquilibrium 2 (1 / 2) <
    7 / 5 * (relVolEquilibrium 2 (1 / 2) - 1 / 2) := by
  norm_num [relVolEquilibrium]

/-- Non-vacuity of the stepping hypotheses: at `R = 0`, `xD = 2/3` the stepped sequence is
`2/3, 1/2, 1/2, …`. It never passes `xF = 1/4`, in agreement with the criterion. -/
example : ¬ ∃ n : ℕ, (if n = 0 then (2 / 3 : ℝ) else 1 / 2) < 1 / 4 := by
  rw [rectifying_stages_finite_iff (α := 2) (R := 0) (xF := 1 / 4) (xD := 2 / 3)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (fun n : ℕ => if n = 0 then (2 / 3 : ℝ) else 1 / 2) (by simp)
    (fun n => by dsimp only; split_ifs <;> constructor <;> norm_num)
    (fun n => by norm_num [relVolEquilibrium])]
  norm_num [relVolEquilibrium]

end Coelestis.ChemicalEngineering.Test
