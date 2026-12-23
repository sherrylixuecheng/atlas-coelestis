import Coelestis.Biochemistry.HillCoefficientBounds

/-! # Hill coefficient checks
The all-or-none two-site polynomial `P(x) = 1 + x²` (middle coefficient zero) satisfies every
hypothesis; at `x = 1` its Hill coefficient is the site count `2`, the upper bound. The
single-site polynomial `1 + x` has saturation `1/2` at `x = 1`. -/

namespace CoelestisTest.Biochemistry

open Coelestis.Biochemistry Finset

/-- All-or-none coefficients for two sites. -/
private noncomputable def allOrNone : ℕ → ℝ := fun k => if k = 1 then 0 else 1

private lemma allOrNone_nonneg : ∀ k ≤ 2, 0 ≤ allOrNone k := by
  intro k _
  unfold allOrNone
  split_ifs <;> norm_num

example : 0 < hillCoefficient 2 allOrNone 1 ∧ hillCoefficient 2 allOrNone 1 ≤ 2 := by
  have h := hill_coefficient_pos_le 2 (by norm_num) allOrNone allOrNone_nonneg
    (by simp [allOrNone]) (by simp [allOrNone]) 1 (by norm_num)
  exact_mod_cast h

example : hillCoefficient 2 allOrNone 1 = 2 := by
  rw [hill_coefficient_eq_moments 2 (by norm_num) allOrNone allOrNone_nonneg
    (by simp [allOrNone]) (by simp [allOrNone]) 1 (by norm_num)]
  norm_num [bindingMoment, allOrNone, sum_range_succ]

example : bindingSaturation 1 (fun k => ((1 : ℕ).choose k : ℝ) * 1 ^ k) 1 = 1 / 2 := by
  norm_num [bindingSaturation, bindingMoment, sum_range_succ]

example : hillCoefficient 3 (fun k => ((3 : ℕ).choose k : ℝ) * 2 ^ k) 5 = 1 :=
  hill_coefficient_independent_sites 3 (by norm_num) 2 5 (by norm_num) (by norm_num)

end CoelestisTest.Biochemistry
