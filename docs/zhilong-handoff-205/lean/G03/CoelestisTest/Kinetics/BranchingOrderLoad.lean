import Coelestis.Kinetics.BranchingOrderLoad

/-! # Tests: KN-17 (extension draft) · The class-wide order condition is a special case of the load condition

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.Kinetics

open Coelestis.Kinetics Matrix

/-- Witness at the boundary of the order condition: `c₂ = q c₁ = 1`, `J = 1`, `S = 3`. -/
example : (1 : ℝ) * 3 < 1 * 1 * (1 + 3) :=
  branching_load_of_order 1 1 1 1 3 one_pos one_pos one_pos (by norm_num) (by norm_num)

/-- The converse fails: `c₂ = 2 > q c₁ = 1` still satisfies the load condition at `J = 2, S = 1`. -/
example : (2 : ℝ) * 1 < 1 * 1 * (2 + 1) ∧ ¬ (2 : ℝ) ≤ 1 * 1 := by norm_num

/-- The load condition fails for the oscillating example of the notes: `c₂ = 1`, `c₁ = 1/4`,
`J = 6`, `S = 24`. -/
example : ¬ (1 : ℝ) * 24 < 1 * (1 / 4) * (6 + 24) := by norm_num

end CoelestisTest.Kinetics
