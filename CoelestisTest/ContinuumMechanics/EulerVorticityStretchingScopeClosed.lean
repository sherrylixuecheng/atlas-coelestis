import Coelestis.ContinuumMechanics.EulerVorticityStretchingScopeClosed

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics Matrix
open scoped Matrix

example : cartesianCurl !![0, -1, 0; 1, 0, 0; 0, 0, 0] 2 = 2 := by
  norm_num [cartesianCurl]

example : cartesianCurl (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  funext i
  fin_cases i <;> norm_num [cartesianCurl]

end CoelestisTest.ContinuumMechanics
