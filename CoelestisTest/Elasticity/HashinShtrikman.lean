import Coelestis.Elasticity.HashinShtrikman
import Mathlib.Tactic.NormNum

/-!
# EA-16 · Hashin–Shtrikman bulk-bound checks

Equal volume fractions `f₁ = f₂ = 1/2` of phases with `K₁ = 1, G₁ = 1` and `K₂ = 2, G₂ = 2`.
All hypotheses of `hashinShtrikman_bulk_bounds` hold, and the exact values are
Reuss `4/3`, HS lower `24/17`, HS upper `36/25` and Voigt `3/2`.
-/

namespace Coelestis.Elasticity.Test

/-- Witness: the hypotheses hold together, so the bound chain applies. -/
example :
    twoPhaseReussBulk (1 / 2) (1 / 2) 1 2 ≤ hsBulkLower (1 / 2) (1 / 2) 1 2 1 ∧
      hsBulkLower (1 / 2) (1 / 2) 1 2 1 ≤ hsBulkUpper (1 / 2) (1 / 2) 1 2 2 ∧
      hsBulkUpper (1 / 2) (1 / 2) 1 2 2 ≤ twoPhaseVoigtBulk (1 / 2) (1 / 2) 1 2 :=
  hashinShtrikman_bulk_bounds _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : twoPhaseReussBulk (1 / 2) (1 / 2) 1 2 = 4 / 3 := by
  norm_num [twoPhaseReussBulk]

example : hsBulkLower (1 / 2) (1 / 2) 1 2 1 = 24 / 17 := by
  norm_num [hsBulkLower]

example : hsBulkUpper (1 / 2) (1 / 2) 1 2 2 = 36 / 25 := by
  norm_num [hsBulkUpper]

example : twoPhaseVoigtBulk (1 / 2) (1 / 2) 1 2 = 3 / 2 := by
  norm_num [twoPhaseVoigtBulk]

/-- The division-safe definition agrees with the queue form on the example. -/
example : hsBulkLower (1 / 2) (1 / 2) 1 2 1 =
    1 + (1 / 2) / (1 / (2 - 1) + 3 * (1 / 2) / (3 * 1 + 4 * 1)) :=
  hsBulkLower_eq_of_ne _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- With `G₁ = G₂ = 1` the two bounds coincide (value `24/17`). -/
example : hsBulkUpper (1 / 2) (1 / 2) 1 2 1 = 24 / 17 := by
  rw [← hsBulkLower_eq_hsBulkUpper_of_shear_eq (1 / 2) (1 / 2) 1 2 1 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl]
  norm_num [hsBulkLower]

end Coelestis.Elasticity.Test
