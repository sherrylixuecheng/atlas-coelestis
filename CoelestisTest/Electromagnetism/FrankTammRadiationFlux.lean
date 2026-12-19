import Coelestis.Electromagnetism.FrankTammRadiationFlux

/-! The radiation-zone spectrum vanishes on the forward axis, where the
transverse-current weight is zero. -/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism

example (q κ v T : ℝ) : cherenkovPoyntingSpectrum q 1 1 κ v T 1 = 0 := by
  rw [cherenkov_poynting_spectrum_eq _ _ _ _ _ _ _ one_ne_zero one_ne_zero]
  norm_num

end CoelestisTest.Electromagnetism
