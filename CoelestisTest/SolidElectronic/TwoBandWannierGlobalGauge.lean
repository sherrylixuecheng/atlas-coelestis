import Coelestis.SolidElectronic.TwoBandWannierGlobalGauge

/-! BS-10 · The gauge remains normalized when one of the two columns vanishes. -/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidElectronic

example :
    ∑ i, ‖twoBandWannierGauge (!![(0 : ℂ), 0; 0, 1]) i‖ ^ 2 = 1 := by
  simp [Fin.sum_univ_two, twoBandWannierGauge, Complex.norm_I]

end Coelestis.SolidElectronic
