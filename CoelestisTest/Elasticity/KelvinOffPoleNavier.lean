import Coelestis.Elasticity.KelvinOffPoleNavier

/-! EA-21 · Off-pole Navier balance for a unit axial point and transverse load. -/

set_option autoImplicit false

namespace Coelestis.Elasticity

example :
    (1 - 2 * (0 : ℝ)) *
      (∑ j, kelvinPartial (kelvinPartial (fun y => kelvinDisplacement 1 0 ![0, 1, 0] y 1) j) j ![1, 0, 0]) +
      (∑ j, kelvinPartial (kelvinPartial (fun y => kelvinDisplacement 1 0 ![0, 1, 0] y j) j) 1 ![1, 0, 0]) =
      0 := by
  apply kelvin_off_pole_navier
  norm_num [Fin.sum_univ_three]

end Coelestis.Elasticity
