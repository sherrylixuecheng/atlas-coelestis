import Coelestis.AdvancedQuantum.LandauPeriodizedGaussian

/-! Known-answer checks for `LandauPeriodizedGaussian`. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example : landauPeriodizedGaussian 1 2 3 0 1 0 0 3 =
    landauPeriodizedGaussian 1 2 3 0 1 0 0 0 := by
  simpa using landau_periodized_gaussian_vertical 1 2 3 0 1 0 0 0 (by norm_num)

end Coelestis.AdvancedQuantum
