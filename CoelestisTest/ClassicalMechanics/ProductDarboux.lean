import Coelestis.ClassicalMechanics.ProductDarboux

open Coelestis.ClassicalMechanics


open scoped BigOperators

/-- Two independently weighted planes contribute their canonical sums. -/
example : (∑ _ : Fin 2, (3 : ℝ) * (1 * 1 - 0 * 0)) = 6 := by
  norm_num [Fin.sum_univ_two]
