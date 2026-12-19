import Coelestis.Microstructure.AllenCahnSphericalBarrier

set_option autoImplicit false

open Coelestis.Microstructure

example : |(2 : ℝ) / 2 - 2 / 1| ≤ 2 * 1 / (2 * (2 - 1)) :=
  allenCahn_sphere_distance_error 2 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
