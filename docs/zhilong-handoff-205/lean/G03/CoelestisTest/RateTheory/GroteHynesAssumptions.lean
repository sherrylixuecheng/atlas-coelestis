import Coelestis.RateTheory.GroteHynesAssumptions

/-! # Tests: RT-11 (counterexample draft) · Which hypotheses of the Grote–Hynes root theorem are needed

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory Matrix

/-- Known answer: constant friction `3` and `ω_b = 2` give the unique root `1`. -/
example : (0 : ℝ) < 1 ∧ (1 : ℝ) = 2 ^ 2 / (1 + 3) := by norm_num

/-- Witness: constant friction meets the reduced list of hypotheses. -/
example : ∃! r : ℝ, 0 < r ∧ r = (2 : ℝ) ^ 2 / (r + 3) := by
  refine groteHynes_existsUnique_of_monotone 2 (fun _ => 3) (by norm_num) ?_ ?_
  · exact (by fun_prop : Continuous fun s : ℝ => s * 3).continuousOn
  · intro s _ t _ hst
    simpa using mul_le_mul_of_nonneg_right hst (by norm_num : (0 : ℝ) ≤ 3)

/-- The product `s · max 0 (3 − 3s)` of the two-root example decreases from `3/4` to `0`. -/
example : (1 : ℝ) * max 0 (3 - 3 * 1) < 1 / 2 * max 0 (3 - 3 * (1 / 2)) := by
  rw [max_eq_left (by norm_num), max_eq_right (by norm_num)]
  norm_num

end CoelestisTest.RateTheory
