import Coelestis.Elasticity.KelvinNavierResidual

set_option autoImplicit false

namespace CoelestisTest.Elasticity

open Coelestis.Elasticity Matrix
open scoped BigOperators Matrix

example : (∑ j, kelvinHessianJet 3 1 ![1, 0, 0] ![0, 1, 0] 1 j j) = 2 := by
  have hr : (∑ j : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) j ^ 2) * (1 : ℝ) ^ 2 = 1 := by
    norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h := (kelvin_hessian_contractions 3 1 ![1, 0, 0] ![0, 1, 0] hr 1).1
  simpa [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h

end CoelestisTest.Elasticity
