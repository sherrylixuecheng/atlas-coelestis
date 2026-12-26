import Coelestis.Kinetics.WellMixedRate

/-! # Tests: KN-01 (counterexample draft) · When the mean rate is the mass-action rate of the means

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.Kinetics

open Coelestis.Kinetics Matrix

/-- Known answer: uniform concentrations have no covariance correction. -/
example : cellMean ![1 / 2, 1 / 2]
    (fun i => 3 * ((![2, 2] : Fin 2 → ℝ) i * (![5, 5] : Fin 2 → ℝ) i)) =
    30 := by
  norm_num [cellMean, Fin.sum_univ_two]

/-- Known answer: with co-localized reactants `(2,0)` and `(2,0)` the mean rate is `2`, twice the
mass-action value `1` of the means. -/
example : cellMean ![1 / 2, 1 / 2]
    (fun i => 1 * ((![2, 0] : Fin 2 → ℝ) i * (![2, 0] : Fin 2 → ℝ) i)) =
    2 := by
  norm_num [cellMean, Fin.sum_univ_two]

/-- Witness for the covariance identity on two equal cells. -/
example : (∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) = 1 := by norm_num [Fin.sum_univ_two]

/-- Known answer: at `x = 10` molecules the relative discrepancy is one tenth. -/
example : ((1 : ℝ) * 10 ^ 2 - 1 * (10 * (10 - 1))) / (1 * 10 ^ 2) = 1 / 10 :=
  pair_propensity_relative_error 1 10 one_ne_zero (by norm_num)

end CoelestisTest.Kinetics
