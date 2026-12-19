import Coelestis.Elasticity.EllipticTorsionTraction

set_option autoImplicit false

namespace Coelestis.Elasticity

open ContinuumMechanics.Korn ContinuumMechanics.Torsion

example : ellipPhi 1 1 2 1 (![2, 0, 0] : Fin 3 → ℝ) = 0 := by
  norm_num [ellipPhi]

example :
    (((![2, 0, 0] : Fin 3 → ℝ) 0 / 2 ^ 2) * pd (ellipPhi 1 1 2 1) 1 ![2, 0, 0] -
     ((![2, 0, 0] : Fin 3 → ℝ) 1 / 1 ^ 2) * pd (ellipPhi 1 1 2 1) 0 ![2, 0, 0]) = 0 :=
  elliptic_torsion_lateral_traction_zero 1 1 2 1 ![2, 0, 0] (by norm_num) one_pos

end Coelestis.Elasticity
