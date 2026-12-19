import Coelestis.GeneralRelativity.SphericalYangMillsEnergyBounds

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

example : CFT.EYM.pr 1 0 0 1 = -1 / 2 := by norm_num [CFT.EYM.pr]

example : |CFT.EYM.pr 1 0 0 1| ≤ CFT.EYM.rho 1 0 0 1 :=
  (spherical_yang_mills_principal_pressure_bounds 1 0 0 1 one_ne_zero one_ne_zero).2.1

end Coelestis.GeneralRelativity
