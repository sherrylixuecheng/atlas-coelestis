import Coelestis.ContinuumMechanics.RayleighBenardSolenoidalGeometry

/-! Along one coordinate axis the transverse direction is the other horizontal axis. -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

example : rayleighTransversePolarization 1 0 = (0, 1, 0) := by
  norm_num [rayleighTransversePolarization]

example : rayleighLongitudinalPolarization 1 0 0 = (0, 0, 1) := by
  norm_num [rayleighLongitudinalPolarization]

end Coelestis.ContinuumMechanics
