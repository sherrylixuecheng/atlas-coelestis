import Coelestis.Plasma.IdealMHDLocalConservation

/-! PL-06 · Constant transverse fields give a nonzero magnetic energy flux. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Matrix

example : idealMHDEnergy 2 3 ![1, 0, 0] ![0, 2, 0] = 6 := by
  norm_num [idealMHDEnergy, dotProduct, Fin.sum_univ_three]

example : idealMHDEnergyFlux 2 1 3 ![1, 0, 0] ![0, 2, 0] 0 = 9 := by
  norm_num [idealMHDEnergyFlux, idealMHDEnergy, dotProduct, Fin.sum_univ_three]

example : idealMHDEnergyFlux 2 1 3 ![1, 0, 0] ![2, 0, 0] 0 = 5 := by
  norm_num [idealMHDEnergyFlux, idealMHDEnergy, dotProduct, Fin.sum_univ_three]

end CoelestisTest.Plasma
