import Coelestis.Plasma.InductionMaterialStretching

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Coelestis.ContinuumMechanics Matrix
open scoped Matrix

example : (cartesianCurl (inductionCrossGradient 0 ![1, 0, 0] 1 0)) 0 = -2 := by
  rw [induction_curl_cross_identity]
  norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

example : cartesianCurl (inductionCrossGradient 0 0 0 0) = 0 := by
  rw [induction_curl_cross_identity]
  simp

end CoelestisTest.Plasma
